const { createApp } = Vue;

// Geometry definitions for 1, 2, 3, and 4-set Venn diagrams (viewBox 0 0 360 280)
const VENN_GEOM = {
  1: [
    { type: 'circle', cx: 180, cy: 140, r: 85, lx: 180, ly: 42 }
  ],
  2: [
    { type: 'circle', cx: 135, cy: 142, r: 78, lx: 78, ly: 66 },
    { type: 'circle', cx: 225, cy: 142, r: 78, lx: 282, ly: 66 }
  ],
  3: [
    { type: 'circle', cx: 142, cy: 116, r: 70, lx: 76, ly: 56 },
    { type: 'circle', cx: 218, cy: 116, r: 70, lx: 284, ly: 56 },
    { type: 'circle', cx: 180, cy: 178, r: 70, lx: 180, ly: 264 }
  ],
  // Symmetric 4-ellipse Venn diagram (all 16 regions non-empty!)
  4: [
    { type: 'ellipse', cx: 138, cy: 155, rx: 98, ry: 52, rot: 38, lx: 52, ly: 102 },
    { type: 'ellipse', cx: 168, cy: 130, rx: 98, ry: 52, rot: 38, lx: 106, ly: 54 },
    { type: 'ellipse', cx: 192, cy: 130, rx: 98, ry: 52, rot: -38, lx: 254, ly: 54 },
    { type: 'ellipse', cx: 222, cy: 155, rx: 98, ry: 52, rot: -38, lx: 308, ly: 102 }
  ]
};

function shapeTag(g, attrs = '') {
  if (g.type === 'circle') {
    return `<circle cx="${g.cx}" cy="${g.cy}" r="${g.r}" ${attrs} />`;
  }
  return `<ellipse cx="${g.cx}" cy="${g.cy}" rx="${g.rx}" ry="${g.ry}" transform="rotate(${g.rot}, ${g.cx}, ${g.cy})" ${attrs} />`;
}

function pointInShape(px, py, g) {
  if (g.type === 'circle') {
    const dx = px - g.cx;
    const dy = py - g.cy;
    return dx * dx + dy * dy <= g.r * g.r;
  }
  const rad = (-g.rot * Math.PI) / 180;
  const dx = px - g.cx;
  const dy = py - g.cy;
  const rx = dx * Math.cos(rad) - dy * Math.sin(rad);
  const ry = dx * Math.sin(rad) + dy * Math.cos(rad);
  return (rx * rx) / (g.rx * g.rx) + (ry * ry) / (g.ry * g.ry) <= 1;
}

createApp({
  data() {
    return {
      activeTab: 'sets',
      health: {},
      presets: [],
      reviewTasks: [],
      class4Tasks: [],
      reviewDoneIds: JSON.parse(localStorage.getItem('md_review_done') || '[]'),
      lastSetFormulaForComparison: null,

      // Local OCR / PDF state (100% keyless!)
      ocrFile: null,
      ocrPreviewUrl: null,
      ocrRawText: '',
      ocrProgressText: '',
      isDraggingFile: false,
      loadingOcr: false,
      ocrAutoSolveSingle: true,
      ocrResult: null,

      // Set Theory state
      setInput: 'A ∪ B = B ∪ A',
      loadingSets: false,
      setResult: null,
      setMethodView: 'all',
      showSetSmt: false,
      vennHatchMode: false,
      hoveredMask: null,
      activeLeftVennStep: null,
      activeRightVennStep: null,
      hoveredDirectGroupId: null,
      hoveredDirectLawId: null,

      directProofLawGroups: [
        {
          id: 'df_sets',
          title: '1. Definicje działań na zbiorach',
          laws: [
            { id: 'df_union', formula: 'x ∈ A ∪ B  ⇔  x ∈ A ∨ x ∈ B', name: 'Definicja sumy zbiorów (df. ∪)' },
            { id: 'df_inter', formula: 'x ∈ A ∩ B  ⇔  x ∈ A ∧ x ∈ B', name: 'Definicja iloczynu zbiorów (df. ∩)' },
            { id: 'df_diff', formula: 'x ∈ A \\ B  ⇔  x ∈ A ∧ x ∉ B', name: 'Definicja różnicy zbiorów (df. \\)' },
            { id: 'df_comp', formula: "x ∈ A'  ⇔  x ∉ A", name: "Definicja dopełnienia zbioru (df. ')" },
            { id: 'df_xor', formula: 'x ∈ A ⊕ B  ⇔  (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)', name: 'Definicja XOR / różnicy symetrycznej (df. ⊕)' }
          ]
        },
        {
          id: 'df_rel',
          title: '2. Relacje zbiorów i stałe',
          laws: [
            { id: 'df_eq', formula: 'A = B  ⇔  ∀x: (x ∈ A ⇔ x ∈ B)', name: 'Równość zbiorów (L = P)' },
            { id: 'df_sub', formula: 'A ⊂ B  ⇔  ∀x: (x ∈ A ⇒ x ∈ B)', name: 'Zawieranie zbiorów (podzbiór ⊂)' },
            { id: 'df_const', formula: 'x ∈ ∅ ⇔ 0    oraz    x ∈ U ⇔ 1', name: 'Zbiór pusty ∅ (fałsz) i uniwersum U (prawda)' }
          ]
        },
        {
          id: 'comm_assoc',
          title: '3. Przemienność i łączność (KRZ)',
          laws: [
            { id: 'ppk', formula: 'p ∧ q  ⇔  q ∧ p', name: 'Prawo przemienności koniunkcji (ppk)' },
            { id: 'ppa', formula: 'p ∨ q  ⇔  q ∨ p', name: 'Prawo przemienności alternatywy (ppa)' },
            { id: 'plk', formula: '(p ∧ q) ∧ r  ⇔  p ∧ (q ∧ r)', name: 'Prawo łączności koniunkcji (płk)' },
            { id: 'pla', formula: '(p ∨ q) ∨ r  ⇔  p ∨ (q ∨ r)', name: 'Prawo łączności alternatywy (pła)' }
          ]
        },
        {
          id: 'distrib',
          title: '4. Prawa rozdzielności (KRZ)',
          laws: [
            { id: 'prka', formula: 'p ∧ (q ∨ r)  ⇔  (p ∧ q) ∨ (p ∧ r)', name: 'Rozdzielność koniunkcji względem alternatywy (prka)' },
            { id: 'prak', formula: 'p ∨ (q ∧ r)  ⇔  (p ∨ q) ∧ (p ∨ r)', name: 'Rozdzielność alternatywy względem koniunkcji (prak)' }
          ]
        },
        {
          id: 'demorgan_neg',
          title: '5. Prawa de Morgana i negacji',
          laws: [
            { id: 'demorgan', formula: '¬(p ∧ q) ⇔ ¬p ∨ ¬q   |   ¬(p ∨ q) ⇔ ¬p ∧ ¬q', name: 'I i II prawo de Morgana' },
            { id: 'ppn', formula: '¬(¬p)  ⇔  p', name: 'Prawo podwójnej negacji (ppn)' }
          ]
        },
        {
          id: 'simp_laws',
          title: '6. Wyłączony środek, pochłanianie, neutralny',
          laws: [
            { id: 'excl', formula: 'p ∨ ¬p  ⇔  1    (czyli x ∈ U)', name: 'Prawo wyłączonego środka (wył. śr.)' },
            { id: 'contra', formula: 'p ∧ ¬p  ⇔  0    (czyli x ∈ ∅)', name: 'Prawo sprzeczności (sprzecz.)' },
            { id: 'neutr', formula: 'p ∨ 0 ⇔ p   |   p ∧ 1 ⇔ p', name: 'Prawo elementu neutralnego (neutr.)' },
            { id: 'absorb', formula: 'p ∨ (p ∧ q) ⇔ p   |   p ∧ (p ∨ q) ⇔ p', name: 'Prawo pochłaniania (pochł.)' },
            { id: 'idemp', formula: 'p ∧ p ⇔ p   |   p ∨ p ⇔ p', name: 'Prawo idempotentności (idemp.)' }
          ]
        }
      ],

      // KRZ state
      krzInput: '((p ⇒ q) ∧ p) ⇒ q',
      loadingKrz: false,
      krzResult: null,
      krzMethodView: 'all',
      showKrzSmt: false,
      hoveredNpkaLawGroup: null,

      npkaLawGroups: [
        {
          id: 'iff',
          title: '1. Eliminacja równoważności (⇔) i XOR (⊕)',
          laws: [
            { formula: '(p ⇔ q) ⇔ (p ⇒ q) ∧ (q ⇒ p)', name: 'Definicja równoważności' },
            { formula: '(p ⇔ q) ⇔ (p ∧ q) ∨ (¬p ∧ ¬q)', name: 'Równoważność (postać alternatywna)' },
            { formula: '(p ⊕ q) ⇔ (p ∨ q) ∧ ¬(p ∧ q)', name: 'Eliminacja XOR' }
          ]
        },
        {
          id: 'impl',
          title: '2. Eliminacja implikacji (⇒)',
          laws: [
            { formula: '(p ⇒ q) ⇔ ¬p ∨ q', name: 'Prawo eliminacji implikacji' },
            { formula: '¬(p ⇒ q) ⇔ p ∧ ¬q', name: 'Prawo negacji implikacji' }
          ]
        },
        {
          id: 'nnf',
          title: '3. Prawa de Morgana i podwójnej negacji (NNF)',
          laws: [
            { formula: '¬(p ∧ q) ⇔ ¬p ∨ ¬q', name: 'I prawo de Morgana (negacja koniunkcji)' },
            { formula: '¬(p ∨ q) ⇔ ¬p ∧ ¬q', name: 'II prawo de Morgana (negacja alternatywy)' },
            { formula: '¬(¬p) ⇔ p', name: 'Prawo podwójnej negacji' }
          ]
        },
        {
          id: 'dist_npk',
          title: '4. Rozdzielność (sprowadzenie do NPKA)',
          laws: [
            { formula: 'p ∨ (q ∧ r) ⇔ (p ∨ q) ∧ (p ∨ r)', name: 'Rozdzielność alternatywy (∨) względem koniunkcji (∧)' },
            { formula: '(q ∧ r) ∨ p ⇔ (q ∨ p) ∧ (r ∨ p)', name: 'Rozdzielność prawostronna' }
          ]
        },
        {
          id: 'simplify',
          title: '5. Upraszczanie i sprawdzanie klauzul NPKA',
          laws: [
            { formula: 'p ∨ ¬p ⇔ 1', name: 'Prawo wyłączonego środka (klauzula tautologiczna)' },
            { formula: 'p ∨ p ⇔ p   oraz   p ∧ p ⇔ p', name: 'Prawo idempotentności' },
            { formula: 'p ∧ 1 ⇔ p   oraz   p ∨ 0 ⇔ p', name: 'Prawo elementu neutralnego' },
            { formula: 'p ∧ 0 ⇔ 0   oraz   p ∨ 1 ⇔ 1', name: 'Prawo elementu pochłaniającego' },
            { formula: 'p ∧ (p ∨ q) ⇔ p', name: 'Prawo pochłaniania (usuwanie nadmiarowych klauzul)' }
          ]
        }
      ],

      setSymbols: [
        { label: '∪', val: ' ∪ ', title: 'Suma zbiorów' },
        { label: '∩', val: ' ∩ ', title: 'Iloczyn zbiorów' },
        { label: '\\', val: ' \\ ', title: 'Różnica zbiorów' },
        { label: "'", val: "'", title: 'Dopełnienie zbioru' },
        { label: '⊕', val: ' ⊕ ', title: 'XOR / Różnica symetryczna' },
        { label: '∅', val: '∅', title: 'Zbiór pusty' },
        { label: 'U', val: 'U', title: 'Przestrzeń / Uniwersum' },
        { label: '=', val: ' = ', title: 'Równość' },
        { label: '⊂', val: ' ⊂ ', title: 'Zawieranie (podzbiór)' },
        { label: '∧', val: ' ∧ ', title: 'Koniunkcja założeń' },
        { label: '⇒', val: ' ⇒ ', title: 'Implikacja' },
        { label: '⇔', val: ' ⇔ ', title: 'Równoważność relacji zbiorów' }
      ],
      krzSymbols: [
        { label: '¬', val: '¬', title: 'Negacja' },
        { label: '∧', val: ' ∧ ', title: 'Koniunkcja' },
        { label: '∨', val: ' ∨ ', title: 'Alternatywa' },
        { label: '⇒', val: ' ⇒ ', title: 'Implikacja' },
        { label: '⇔', val: ' ⇔ ', title: 'Równoważność' },
        { label: '⊕', val: ' ⊕ ', title: 'XOR' }
      ]
    };
  },

  computed: {
    groupedPresets() {
      const groups = {};
      for (const p of this.presets) {
        if (!groups[p.category]) groups[p.category] = [];
        groups[p.category].push(p);
      }
      return groups;
    },
    groupedReviewTasks() {
      const groups = {};
      for (const p of this.reviewTasks) {
        if (!groups[p.category]) groups[p.category] = [];
        groups[p.category].push(p);
      }
      return groups;
    },
    groupedClass4Tasks() {
      const groups = {};
      for (const p of this.class4Tasks) {
        if (!groups[p.category]) groups[p.category] = [];
        groups[p.category].push(p);
      }
      return groups;
    },
    reviewDoneCount() {
      return this.reviewTasks.filter(t => this.reviewDoneIds.includes(t.id)).length;
    },
    hoveredRegion() {
      if (this.hoveredMask === null || !this.setResult?.method2Venn?.regions) return null;
      return this.setResult.method2Venn.regions.find(r => r.mask === this.hoveredMask) || null;
    }
  },

  async mounted() {
    try {
      const [hRes, pRes, rRes, c4Res] = await Promise.all([
        fetch('/api/health'),
        fetch('/api/presets'),
        fetch('/api/review'),
        fetch('/api/class4')
      ]);
      this.health = await hRes.json();
      this.presets = await pRes.json();
      this.reviewTasks = await rRes.json();
      this.class4Tasks = await c4Res.json();
    } catch (e) {
      console.error('Init error:', e);
    }
    await this.solveSets();
    window.addEventListener('paste', this.onGlobalPaste);
  },

  beforeUnmount() {
    window.removeEventListener('paste', this.onGlobalPaste);
  },

  methods: {
    async solveSets() {
      if (!this.setInput.trim()) return;
      this.loadingSets = true;
      this.hoveredMask = null;
      this.activeLeftVennStep = null;
      this.activeRightVennStep = null;
      try {
        const res = await fetch('/api/solve/sets', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ input: this.setInput })
        });
        this.setResult = await res.json();
      } catch (e) {
        this.setResult = { success: false, error: 'Błąd połączenia z serwerem: ' + e.message };
      } finally {
        this.loadingSets = false;
      }
    },

    async solveKrz() {
      if (!this.krzInput.trim()) return;
      this.loadingKrz = true;
      try {
        const res = await fetch('/api/solve/krz', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ input: this.krzInput })
        });
        this.krzResult = await res.json();
      } catch (e) {
        this.krzResult = { success: false, error: 'Błąd połączenia z serwerem: ' + e.message };
      } finally {
        this.loadingKrz = false;
      }
    },

    runSetPreset(formula) {
      this.setInput = formula;
      this.activeTab = 'sets';
      this.solveSets();
    },

    runKrzPreset(formula) {
      this.lastSetFormulaForComparison = null;
      this.krzInput = formula;
      this.activeTab = 'krz';
      this.solveKrz();
    },

    convertCurrentSetToKrz() {
      if (!this.setResult?.equivalentKrzFormula) return;
      this.lastSetFormulaForComparison = this.setResult.normalizedFormula;
      this.krzInput = this.setResult.equivalentKrzFormula;
      this.activeTab = 'krz';
      this.solveKrz();
    },

    async openSetPresetAsKrz(p) {
      this.setInput = p.formula;
      await this.solveSets();
      if (this.setResult?.equivalentKrzFormula) {
        this.convertCurrentSetToKrz();
      }
    },

    returnToSetComparison() {
      this.activeTab = 'sets';
    },

    setOcrFile(file) {
      if (!file) return;
      if (this.ocrPreviewUrl) URL.revokeObjectURL(this.ocrPreviewUrl);
      this.ocrFile = file;
      this.ocrResult = null;
      this.ocrProgressText = '';
      this.ocrPreviewUrl = file.type && file.type.startsWith('image/') ? URL.createObjectURL(file) : null;
    },

    clearOcrFile() {
      if (this.ocrPreviewUrl) URL.revokeObjectURL(this.ocrPreviewUrl);
      this.ocrFile = null;
      this.ocrPreviewUrl = null;
      this.ocrResult = null;
      this.ocrProgressText = '';
      if (this.$refs.ocrFileInput) this.$refs.ocrFileInput.value = '';
    },

    onOcrFileChange(e) {
      const f = e.target.files?.[0];
      if (f) this.setOcrFile(f);
    },

    onOcrDrop(e) {
      this.isDraggingFile = false;
      const f = e.dataTransfer?.files?.[0];
      if (f) this.setOcrFile(f);
    },

    onGlobalPaste(e) {
      if (this.activeTab !== 'ocr') return;
      const items = e.clipboardData?.items || [];
      for (const item of items) {
        if (item.kind === 'file') {
          const f = item.getAsFile();
          if (f) {
            this.setOcrFile(f);
            break;
          }
        }
      }
    },

    loadScriptOnce(src) {
      return new Promise((resolve, reject) => {
        if (document.querySelector(`script[src="${src}"]`)) { resolve(); return; }
        const s = document.createElement('script');
        s.src = src;
        s.async = true;
        s.onload = () => resolve();
        s.onerror = () => reject(new Error('Nie udało się załadować biblioteki: ' + src));
        document.head.appendChild(s);
      });
    },

    async extractTextFromPdf(file) {
      if (!window.pdfjsLib) {
        this.ocrProgressText = 'Ładuję silnik PDF.js...';
        await this.loadScriptOnce('https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.min.js');
      }
      if (!window.pdfjsLib) throw new Error('Biblioteka PDF.js nie załadowała się.');
      window.pdfjsLib.GlobalWorkerOptions.workerSrc = 'https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.worker.min.js';
      const buf = await file.arrayBuffer();
      const pdf = await window.pdfjsLib.getDocument({ data: buf }).promise;
      let fullText = '';
      for (let p = 1; p <= pdf.numPages; p++) {
        this.ocrProgressText = `Czytam stronę PDF ${p} z ${pdf.numPages}...`;
        const page = await pdf.getPage(p);
        const content = await page.getTextContent();
        let lastY = null;
        let line = '';
        for (const item of content.items) {
          const y = Math.round(item.transform[5]);
          if (lastY !== null && Math.abs(y - lastY) > 4) {
            fullText += line.trim() + '\n';
            line = '';
          }
          line += (line ? ' ' : '') + item.str;
          lastY = y;
        }
        if (line.trim()) fullText += line.trim() + '\n';
      }
      return fullText;
    },

    async extractTextFromImage(file) {
      if (!window.Tesseract) {
        this.ocrProgressText = 'Ładuję lokalny silnik OCR (Tesseract.js)...';
        await this.loadScriptOnce('https://cdn.jsdelivr.net/npm/tesseract.js@5/dist/tesseract.min.js');
      }
      if (!window.Tesseract) throw new Error('Biblioteka Tesseract.js nie załadowała się.');
      this.ocrProgressText = 'Uruchamiam lokalny OCR (Tesseract.js)...';
      const result = await window.Tesseract.recognize(file, 'eng+pol', {
        logger: m => {
          if (m.status === 'recognizing text') {
            this.ocrProgressText = `Skanowanie tekstu ze zdjęcia: ${Math.round((m.progress || 0) * 100)}%`;
          } else if (m.status) {
            this.ocrProgressText = `Przygotowanie OCR: ${m.status}...`;
          }
        }
      });
      return result.data.text || '';
    },

    async runOcrExtract() {
      if (!this.ocrFile) return;
      this.loadingOcr = true;
      this.ocrResult = null;
      this.ocrProgressText = '';
      try {
        const isPdf = this.ocrFile.type === 'application/pdf' || this.ocrFile.name.toLowerCase().endsWith('.pdf');
        const text = isPdf
          ? await this.extractTextFromPdf(this.ocrFile)
          : await this.extractTextFromImage(this.ocrFile);

        this.ocrRawText = text.trim();
        this.ocrProgressText = 'Analizuję formuły parserem C# + Z3...';
        await this.parseOcrRawText();
      } catch (e) {
        this.ocrResult = { success: false, error: 'Błąd odczytu pliku: ' + e.message, tasks: [] };
      } finally {
        this.loadingOcr = false;
        this.ocrProgressText = '';
      }
    },

    async parseOcrRawText() {
      if (!this.ocrRawText.trim()) return;
      this.loadingOcr = true;
      try {
        const res = await fetch('/api/ocr/parse-text', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ input: this.ocrRawText })
        });
        this.ocrResult = await res.json();

        if (this.ocrResult.success && this.ocrAutoSolveSingle && this.ocrResult.tasks.length === 1 && this.ocrResult.tasks[0].syntaxValid) {
          this.solveOcrTask(this.ocrResult.tasks[0]);
        }
      } catch (e) {
        this.ocrResult = { success: false, error: 'Błąd połączenia z serwerem: ' + e.message, tasks: [] };
      } finally {
        this.loadingOcr = false;
      }
    },

    solveOcrTask(task) {
      if (task.module === 'sets') {
        this.runSetPreset(task.formula);
      } else {
        this.runKrzPreset(task.formula);
      }
    },

    openPreset(p) {
      if (p.module === 'sets') {
        this.runSetPreset(p.formula);
      } else {
        this.runKrzPreset(p.formula);
      }
    },

    isReviewDone(id) {
      return this.reviewDoneIds.includes(id);
    },

    toggleReviewDone(id) {
      if (this.reviewDoneIds.includes(id)) {
        this.reviewDoneIds = this.reviewDoneIds.filter(x => x !== id);
      } else {
        this.reviewDoneIds = [...this.reviewDoneIds, id];
      }
      localStorage.setItem('md_review_done', JSON.stringify(this.reviewDoneIds));
    },

    resetReviewProgress() {
      this.reviewDoneIds = [];
      localStorage.removeItem('md_review_done');
    },

    getDirectStepLawInfo(step) {
      if (!step) return { groupId: null, lawId: null };
      const s = (step.ruleShort || '').toLowerCase();
      const n = (step.ruleName || '').toLowerCase();

      if (s.includes('df. ∪') || n.includes('definicja sumy')) return { groupId: 'df_sets', lawId: 'df_union' };
      if (s.includes('df. ∩') || n.includes('definicja iloczynu')) return { groupId: 'df_sets', lawId: 'df_inter' };
      if (s.includes('df. \\') || n.includes('definicja różnicy zbiorów')) return { groupId: 'df_sets', lawId: 'df_diff' };
      if (s.includes("df. '") || n.includes('dopełnienia')) return { groupId: 'df_sets', lawId: 'df_comp' };
      if (s.includes('⊕') || n.includes('xor') || n.includes('symetrycznej')) return { groupId: 'df_sets', lawId: 'df_xor' };

      if (s === 'l' || s === 'p' || s === 'df. l' || s === 'df. p' || n.includes('lewa strona') || n.includes('prawa strona'))
        return { groupId: 'df_rel', lawId: 'df_eq' };
      if (s.startsWith('z') || s === 'mp' || s === 'zał.' || s.includes('zał.') || n.includes('założenia') || n.includes('zawierania'))
        return { groupId: 'df_rel', lawId: 'df_sub' };

      if (s.includes('ppk') || n.includes('przemienności koniunkcji')) return { groupId: 'comm_assoc', lawId: 'ppk' };
      if (s.includes('ppa') || n.includes('przemienności alternatywy')) return { groupId: 'comm_assoc', lawId: 'ppa' };
      if (s.includes('płk') || n.includes('łączności koniunkcji')) return { groupId: 'comm_assoc', lawId: 'plk' };
      if (s.includes('pła') || n.includes('łączności alternatywy')) return { groupId: 'comm_assoc', lawId: 'pla' };

      if (s.includes('prka') || n.includes('rozdzielności koniunkcji')) return { groupId: 'distrib', lawId: 'prka' };
      if (s.includes('prak') || n.includes('rozdzielności alternatywy')) return { groupId: 'distrib', lawId: 'prak' };

      if (s.includes('morgan') || n.includes('morgana')) return { groupId: 'demorgan_neg', lawId: 'demorgan' };
      if (s.includes('ppn') || n.includes('podwójnej negacji')) return { groupId: 'demorgan_neg', lawId: 'ppn' };

      if (s.includes('wył') || n.includes('wyłączonego środka')) return { groupId: 'simp_laws', lawId: 'excl' };
      if (s.includes('sprzecz') || n.includes('sprzeczności')) return { groupId: 'simp_laws', lawId: 'contra' };
      if (s.includes('neutr') || n.includes('neutralnego')) return { groupId: 'simp_laws', lawId: 'neutr' };
      if (s.includes('pochł') || n.includes('pochłania')) return { groupId: 'simp_laws', lawId: 'absorb' };
      if (s.includes('idemp') || n.includes('idempotentności')) return { groupId: 'simp_laws', lawId: 'idemp' };

      return { groupId: null, lawId: null };
    },

    onDirectStepHover(step) {
      const info = this.getDirectStepLawInfo(step);
      this.hoveredDirectGroupId = info.groupId;
      this.hoveredDirectLawId = info.lawId;
    },

    onDirectStepLeave() {
      this.hoveredDirectGroupId = null;
      this.hoveredDirectLawId = null;
    },

    getStepLawGroup(title) {
      if (!title) return null;
      const t = title.toLowerCase();
      if (t.includes('równoważności') || t.includes('xor')) return 'iff';
      if (t.includes('implikacji')) return 'impl';
      if (t.includes('nnf') || t.includes('negacyj') || t.includes('morgan') || t.includes('negacji')) return 'nnf';
      if (t.includes('uproszczenie')) return 'simplify';
      if (t.includes('rozdzielność') || t.includes('koniunkcyjno') || t.includes('koniunkcyjna') || t.includes('npka') || t.includes('npk')) return 'dist_npk';
      return null;
    },

    insertSymbol(target, sym) {
      const el = target === 'sets' ? this.$refs.setInputEl : this.$refs.krzInputEl;
      if (!el) {
        if (target === 'sets') this.setInput += sym;
        else this.krzInput += sym;
        return;
      }
      const start = el.selectionStart ?? el.value.length;
      const end = el.selectionEnd ?? el.value.length;
      const cur = target === 'sets' ? this.setInput : this.krzInput;
      const updated = cur.slice(0, start) + sym + cur.slice(end);
      if (target === 'sets') this.setInput = updated;
      else this.krzInput = updated;
      this.$nextTick(() => {
        el.focus();
        el.setSelectionRange(start + sym.length, start + sym.length);
      });
    },

    onVennHover(evt, venn) {
      const svg = evt.currentTarget.querySelector('svg');
      if (!svg) return;
      const rect = svg.getBoundingClientRect();
      const x = ((evt.clientX - rect.left) / rect.width) * 360;
      const y = ((evt.clientY - rect.top) / rect.height) * 280;
      if (x < 10 || x > 350 || y < 10 || y > 270) {
        this.hoveredMask = null;
        return;
      }
      const geoms = VENN_GEOM[venn.variableCount];
      if (!geoms) return;
      let mask = 0;
      for (let j = 0; j < geoms.length; j++) {
        if (pointInShape(x, y, geoms[j])) mask |= (1 << j);
      }
      this.hoveredMask = mask;
    },

    toggleVennStep(side, step) {
      if (side === 'left') {
        this.activeLeftVennStep = (this.activeLeftVennStep && this.activeLeftVennStep.stepNumber === step.stepNumber) ? null : step;
      } else {
        this.activeRightVennStep = (this.activeRightVennStep && this.activeRightVennStep.stepNumber === step.stepNumber) ? null : step;
      }
    },

    renderVennSvg(venn, side, hatchMode, hoveredMask, overrideMasks = null) {
      const n = venn.variableCount;
      const geoms = VENN_GEOM[n];
      if (!geoms) return '';

      const uid = `v_${side}_${n}`;
      const isStepPreview = Array.isArray(overrideMasks);
      const activeMasks = new Set(isStepPreview ? overrideMasks : (side === 'left' ? venn.leftActiveMasks : venn.rightActiveMasks));
      const diffMasks = new Set(isStepPreview ? [] : (venn.differenceMasks || []));
      const sub1Masks = new Set(isStepPreview ? [] : (side === 'left' ? (venn.leftSub1Masks || []) : (venn.rightSub1Masks || [])));
      const sub2Masks = new Set(isStepPreview ? [] : (side === 'left' ? (venn.leftSub2Masks || []) : (venn.rightSub2Masks || [])));

      const fillColor = isStepPreview
        ? 'rgba(16, 185, 129, 0.52)'
        : (side === 'left' ? 'rgba(59, 130, 246, 0.52)' : 'rgba(139, 92, 246, 0.52)');
      const diffColor = 'rgba(239, 68, 68, 0.62)';

      // Build SVG <defs> with masks for IN and OUT of each set + hatch patterns
      let defs = `
        <pattern id="${uid}_h1" width="8" height="8" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
          <line x1="0" y1="0" x2="0" y2="8" stroke="#38bdf8" stroke-width="2" stroke-opacity="0.7" />
        </pattern>
        <pattern id="${uid}_h2" width="8" height="8" patternUnits="userSpaceOnUse" patternTransform="rotate(-45)">
          <line x1="0" y1="0" x2="0" y2="8" stroke="#f472b6" stroke-width="2" stroke-opacity="0.7" />
        </pattern>
      `;

      for (let j = 0; j < n; j++) {
        defs += `
          <mask id="${uid}_in_${j}">
            <rect x="0" y="0" width="360" height="280" fill="black" />
            ${shapeTag(geoms[j], 'fill="white"')}
          </mask>
          <mask id="${uid}_out_${j}">
            <rect x="0" y="0" width="360" height="280" fill="white" />
            ${shapeTag(geoms[j], 'fill="black"')}
          </mask>
        `;
      }

      const wrapMinterm = (mask, innerSvg) => {
        let out = innerSvg;
        for (let j = n - 1; j >= 0; j--) {
          const isIn = ((mask >> j) & 1) === 1;
          out = `<g mask="url(#${uid}_${isIn ? 'in' : 'out'}_${j})">${out}</g>`;
        }
        return out;
      };

      // Render each region
      let regionsSvg = '';
      const total = 1 << n;
      for (let m = 0; m < total; m++) {
        const isActive = activeMasks.has(m);
        const isDiff = diffMasks.has(m);
        const isHover = hoveredMask === m;

        if (hatchMode) {
          if (sub1Masks.has(m)) {
            regionsSvg += wrapMinterm(m, `<rect x="10" y="10" width="340" height="260" fill="url(#${uid}_h1)" />`);
          }
          if (sub2Masks.has(m)) {
            regionsSvg += wrapMinterm(m, `<rect x="10" y="10" width="340" height="260" fill="url(#${uid}_h2)" />`);
          }
        }

        if (isActive) {
          const color = isDiff ? diffColor : fillColor;
          regionsSvg += wrapMinterm(m, `<rect x="10" y="10" width="340" height="260" fill="${color}" />`);
        } else if (isDiff) {
          // Subtle red outline hint on missing region
          regionsSvg += wrapMinterm(m, `<rect x="10" y="10" width="340" height="260" fill="rgba(239, 68, 68, 0.16)" />`);
        }

        if (isHover) {
          regionsSvg += wrapMinterm(m, `<rect x="10" y="10" width="340" height="260" fill="rgba(255, 255, 255, 0.22)" />`);
        }
      }

      // Draw crisp outlines & set labels
      const strokeColors = ['#60a5fa', '#c084fc', '#34d399', '#fbbf24'];
      let outlines = '';
      let labels = '';
      for (let j = 0; j < n; j++) {
        outlines += shapeTag(geoms[j], `fill="none" stroke="${strokeColors[j]}" stroke-width="2.2"`);
        labels += `<text x="${geoms[j].lx}" y="${geoms[j].ly}" fill="${strokeColors[j]}" font-size="16" font-weight="800" text-anchor="middle" font-family="Inter, sans-serif">${venn.variables[j]}</text>`;
      }

      return `
        <svg viewBox="0 0 360 280" xmlns="http://www.w3.org/2000/svg">
          <defs>${defs}</defs>
          <rect x="10" y="10" width="340" height="260" rx="12" fill="#0b1120" stroke="#334155" stroke-width="1.8" />
          <text x="24" y="30" fill="#64748b" font-size="13" font-weight="700" font-family="monospace">U</text>
          ${regionsSvg}
          ${outlines}
          ${labels}
        </svg>
      `;
    }
  }
}).mount('#app');
