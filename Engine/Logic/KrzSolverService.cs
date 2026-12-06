using DiscreteMathSolver.Models;

namespace DiscreteMathSolver.Engine.Logic;

public sealed class KrzSolverService
{
    private readonly Z3Verifier _z3;

    public KrzSolverService(Z3Verifier z3)
    {
        _z3 = z3;
    }

    public KrzSolveResponse Solve(string input)
    {
        try
        {
            var expr = LogicParser.Parse(input);
            var vars = expr.GetOrderedVars();
            var (isTaut, isSat, z3Info) = _z3.VerifyFormula(expr);

            string classification = isTaut ? "Tautology" : (!isSat ? "Contradiction" : "Contingent");
            string verdictTitle = classification switch
            {
                "Tautology" => "TAUTOLOGIA (Prawo KRZ)",
                "Contradiction" => "KONTRTAUTOLOGIA (Sprzeczność)",
                _ => "FORMUŁA SPEŁNIALNA (Nie jest tautologią)"
            };
            string verdictExplanation = classification switch
            {
                "Tautology" => "Formuła przyjmuje wartość 1 (prawda) dla każdego możliwego wartościowania zmiennych zdaniowych.",
                "Contradiction" => "Formuła przyjmuje wartość 0 (fałsz) dla każdego możliwego wartościowania zmiennych zdaniowych.",
                _ => "Istnieją wartościowania, dla których formuła jest prawdziwa, oraz takie, dla których jest fałszywa (kontrprzykłady)."
            };

            var m1 = BuildTruthTable(expr, vars);
            var m2 = BuildNpka(expr, vars);
            var m3 = BuildShortMethod(expr, vars);

            return new KrzSolveResponse(
                Success: true,
                Error: null,
                OriginalInput: input,
                NormalizedFormula: expr.Format(),
                Classification: classification,
                IsTautology: isTaut,
                VerdictTitle: verdictTitle,
                VerdictExplanation: verdictExplanation,
                Variables: vars,
                Z3: z3Info,
                Method1TruthTable: m1,
                Method2Npka: m2,
                Method3ShortMethod: m3
            );
        }
        catch (Exception ex)
        {
            return new KrzSolveResponse(
                Success: false,
                Error: ex.Message,
                OriginalInput: input,
                NormalizedFormula: "",
                Classification: "Error",
                IsTautology: false,
                VerdictTitle: "Błąd parsowania",
                VerdictExplanation: ex.Message,
                Variables: new(),
                Z3: new Z3VerificationInfo(false, _z3.Version, "ERROR", ex.Message, "", 0),
                Method1TruthTable: new KrzTruthTableResult(new(), new(), 0, 0, ""),
                Method2Npka: new NpkaResult(new(), "", "", new(), false, "", new(), "", "", new(), false, ""),
                Method3ShortMethod: new ShortMethodResult("", new(), false, null, "")
            );
        }
    }

    // ==================== METHOD 1: TABELA 0-1 ====================

    private static KrzTruthTableResult BuildTruthTable(LogicExpr expr, List<string> vars)
    {
        var subExprs = new List<LogicExpr>();
        var seen = new HashSet<string>();

        void CollectSubs(LogicExpr e)
        {
            if (e is LogicVar or LogicConst) return;
            if (e is LogicNot n) CollectSubs(n.Inner);
            else if (e is LogicBinary b)
            {
                CollectSubs(b.Left);
                CollectSubs(b.Right);
            }
            string fmt = e.Format();
            if (seen.Add(fmt)) subExprs.Add(e);
        }

        CollectSubs(expr);
        if (subExprs.Count == 0) subExprs.Add(expr);

        var columns = new List<KrzTruthTableColumn>();
        foreach (var v in vars)
            columns.Add(new KrzTruthTableColumn(v, "var"));

        for (int i = 0; i < subExprs.Count; i++)
        {
            bool isMain = i == subExprs.Count - 1;
            columns.Add(new KrzTruthTableColumn(subExprs[i].Format(), isMain ? "main" : "sub"));
        }

        var rows = new List<KrzTruthTableRow>();
        int trueCount = 0, falseCount = 0;

        if (vars.Count <= 8)
        {
            int total = 1 << vars.Count;
            var env = new Dictionary<string, bool>();
            for (int mask = 0; mask < total; mask++)
            {
                var rowVals = new List<int>(columns.Count);
                for (int j = 0; j < vars.Count; j++)
                {
                    bool bit = ((mask >> (vars.Count - 1 - j)) & 1) == 1;
                    env[vars[j]] = bit;
                    rowVals.Add(bit ? 1 : 0);
                }

                bool mainVal = false;
                for (int k = 0; k < subExprs.Count; k++)
                {
                    bool val = subExprs[k].Evaluate(env);
                    rowVals.Add(val ? 1 : 0);
                    if (k == subExprs.Count - 1) mainVal = val;
                }

                if (mainVal) trueCount++; else falseCount++;
                rows.Add(new KrzTruthTableRow(rowVals, mainVal));
            }
        }

        string conclusion = vars.Count > 8
            ? $"Formuła zawiera {vars.Count} zmiennych (2^{vars.Count} wierszy — tabela pominięta, wynik zweryfikowany przez Z3)."
            : falseCount == 0
                ? $"Wszystkie {trueCount} z {trueCount} wierszy mają wartość 1 ⇒ Formuła JEST TAUTOLOGIĄ (TTM / Prawo KRZ)."
                : trueCount == 0
                    ? $"Wszystkie {falseCount} wierszy mają wartość 0 ⇒ Formuła jest SPRZECZNOŚCIĄ (kontrtautologią)."
                    : $"Tabela zawiera {trueCount} jedynek i {falseCount} zer ⇒ Formuła NIE jest tautologią (wiersze z 0 to kontrprzykłady).";

        return new KrzTruthTableResult(columns, rows, trueCount, falseCount, conclusion);
    }

    // ==================== METHOD 2: NPK / NPA ====================

    private NpkaResult BuildNpka(LogicExpr expr, List<string> vars)
    {
        var stepsNpk = new List<NpkaStep>();
        var stepsNpa = new List<NpkaStep>();
        int stepNpk = 1;

        stepsNpk.Add(new NpkaStep(stepNpk++, "Formuła wyjściowa", expr.Format(), "Punkt startowy przekształceń równoważnych.", true));

        // 1. Eliminate Iff and Xor — ONE occurrence per step
        var curr = expr;
        int guard = 0;
        while (guard++ < 20 && TryStepEliminateIffXor(curr, out var next1, out var title1, out var exp1))
        {
            bool ok = _z3.AreEquivalent(expr, next1);
            stepsNpk.Add(new NpkaStep(stepNpk++, title1, next1.Format(), exp1, ok));
            curr = next1;
        }

        // 2. Eliminate Implication — ONE implication per step (outermost first)
        guard = 0;
        while (guard++ < 25 && TryStepEliminateImpl(curr, out var next2, out var exp2))
        {
            bool ok = _z3.AreEquivalent(expr, next2);
            stepsNpk.Add(new NpkaStep(stepNpk++, "Eliminacja implikacji (⇒)", next2.Format(), exp2, ok));
            curr = next2;
        }

        // 3. Push negations inward (NNF) — ONE De Morgan / Double Negation rule per step
        guard = 0;
        while (guard++ < 30 && TryStepPushNegation(curr, out var next3, out var title3, out var exp3))
        {
            bool ok = _z3.AreEquivalent(expr, next3);
            stepsNpk.Add(new NpkaStep(stepNpk++, title3, next3.Format(), exp3, ok));
            curr = next3;
        }

        var nnf = ToNnf(curr);
        if (nnf.CanonicalKey() != curr.CanonicalKey())
        {
            bool ok = _z3.AreEquivalent(expr, nnf);
            stepsNpk.Add(new NpkaStep(stepNpk++, "Dokończenie NNF (de Morgan i podwójna negacja)", nnf.Format(),
                "Wprowadzono pozostałe negacje do wnętrza za pomocą praw de Morgana i podwójnej negacji.", ok));
            curr = nnf;
        }

        // Copy common prefix to NPA steps
        int stepNpa = 1;
        foreach (var s in stepsNpk)
            stepsNpa.Add(s with { StepNumber = stepNpa++ });

        // 4A. Smart human-like reduction & distribution to NPKA:
        // Before blind distribution, simplify using absorption (p ∨ (p ∧ q) ⇔ p), contradiction (p ∧ ¬p ⇔ 0),
        // excluded middle (p ∨ ¬p ⇔ 1), and always distribute the simplest conjunction against literals first!
        var cnfCurr = curr;
        guard = 0;
        while (guard++ < 20)
        {
            if (TryStepSmartSimplify(cnfCurr, out var simpNext, out var simpTitle, out var simpExp))
            {
                bool ok = _z3.AreEquivalent(expr, simpNext);
                stepsNpk.Add(new NpkaStep(stepNpk++, simpTitle, simpNext.Format(), simpExp, ok));
                cnfCurr = simpNext;
                continue;
            }
            if (TryStepSmartDistributeOrOverAnd(cnfCurr, out var distNext, out var distExp))
            {
                if (distNext.CanonicalKey().Length > 340) break;
                bool ok = _z3.AreEquivalent(expr, distNext);
                stepsNpk.Add(new NpkaStep(stepNpk++, "Rozdzielność alternatywy (∨) względem koniunkcji (∧)", distNext.Format(), distExp, ok));
                cnfCurr = distNext;
                continue;
            }
            break;
        }

        // Final clean NPKA clause form (derived from the simplified cnfCurr!)
        var rawCnfClauses = ToCnfClauses(cnfCurr);
        var cnfClauses = SimplifyClauses(rawCnfClauses);
        string finalNpkFormatted = FormatCnfClauses(cnfClauses);
        if (stepsNpk[^1].Formula != finalNpkFormatted)
        {
            var finalNpkExpr = BuildCnfExpr(cnfClauses);
            bool npkOk = _z3.AreEquivalent(expr, finalNpkExpr);
            stepsNpk.Add(new NpkaStep(stepNpk++, "Normalna Postać Koniunkcyjno-Alternatywna (NPKA)", finalNpkFormatted,
                "Zapis końcowy jako koniunkcja klauzul alternatywnych (usunięto zbędne nawiasy dzięki łączności ∨ i ∧ oraz powtórzenia).", npkOk));
        }

        // Analyze NPKA clauses
        var npkAnalysis = new List<NpkaClauseAnalysis>();
        bool allCnfTaut = true;
        foreach (var clause in cnfClauses)
        {
            var (isTautClause, detail) = AnalyzeCnfClause(clause);
            if (!isTautClause) allCnfTaut = false;
            npkAnalysis.Add(new NpkaClauseAnalysis(FormatClause(clause, "∨", "0"), isTautClause, detail));
        }

        string npkConclusion = allCnfTaut
            ? "Każda klauzula alternatywna w NPKA zawiera parę komplementarną (p ∨ ¬p) lub stałą 1 ⇒ Formuła JEST TAUTOLOGIĄ!"
            : "Istnieje klauzula w NPKA niezawierająca pary komplementarnej (p ∨ ¬p) ⇒ Formuła NIE jest tautologią (wyzerowanie tej klauzuli daje kontrprzykład).";

        // 4B. Distribute AND over OR -> NPA (DNF)
        var rawDnfClauses = ToDnfClauses(nnf);
        var rawNpaExpr = BuildDnfExpr(rawDnfClauses);
        bool npaOk = _z3.AreEquivalent(expr, rawNpaExpr);
        stepsNpa.Add(new NpkaStep(stepNpa++, "Normalna Postać Alternatywna (NPA / DNF)", FormatDnfClauses(rawDnfClauses),
            "Zastosowano prawo rozdzielności koniunkcji względem alternatywy: p ∧ (q ∨ r) ⇔ (p ∧ q) ∨ (p ∧ r).", npaOk));

        // 4B-bis. Simplify NPA clauses (deduplication + subsumption)
        var dnfClauses = SimplifyClauses(rawDnfClauses);
        if (FormatDnfClauses(dnfClauses) != FormatDnfClauses(rawDnfClauses))
        {
            var simpNpaExpr = BuildDnfExpr(dnfClauses);
            bool simpOk = _z3.AreEquivalent(expr, simpNpaExpr);
            stepsNpa.Add(new NpkaStep(stepNpa++, "Uproszczenie NPA (deduplikacja i pochłanianie klauzul)", FormatDnfClauses(dnfClauses),
                "Usunięto zduplikowane klauzule oraz klauzule pochłonięte: p ∨ (p ∧ q) ⇔ p.", simpOk));
        }

        // Analyze NPA clauses
        var npaAnalysis = new List<NpkaClauseAnalysis>();
        bool allDnfContra = true;
        foreach (var clause in dnfClauses)
        {
            var (isContraClause, detail) = AnalyzeDnfClause(clause);
            if (!isContraClause) allDnfContra = false;
            npaAnalysis.Add(new NpkaClauseAnalysis(FormatClause(clause, "∧", "1"), isContraClause, detail));
        }

        string npaConclusion = allDnfContra
            ? "Każda klauzula koniunkcyjna w NPA zawiera parę sprzeczną (p ∧ ¬p) lub stałą 0 ⇒ Formuła jest SPRZECZNOŚCIĄ (kontrtautologią)."
            : "Istnieje niesprzeczna klauzula w NPA ⇒ Formuła jest SPEŁNIALNA.";

        // Canonical KNPK & KNPA (for up to 5 variables)
        string knpk = BuildCanonicalForm(expr, vars, isCnf: true);
        string knpa = BuildCanonicalForm(expr, vars, isCnf: false);

        return new NpkaResult(
            StepsToNpk: stepsNpk,
            NpkFormula: FormatCnfClauses(cnfClauses),
            CanonicalNpkFormula: knpk,
            NpkClauses: npkAnalysis,
            NpkShowsTautology: allCnfTaut,
            NpkConclusion: npkConclusion,
            StepsToNpa: stepsNpa,
            NpaFormula: FormatDnfClauses(dnfClauses),
            CanonicalNpaFormula: knpa,
            NpaClauses: npaAnalysis,
            NpaShowsContradiction: allDnfContra,
            NpaConclusion: npaConclusion
        );
    }

    private static bool TryStepEliminateIffXor(LogicExpr e, out LogicExpr next, out string title, out string explanation)
    {
        if (e is LogicBinary b)
        {
            if (b.Op == BinaryLogicOp.Iff)
            {
                next = new LogicBinary(BinaryLogicOp.And,
                    new LogicBinary(BinaryLogicOp.Impl, b.Left, b.Right),
                    new LogicBinary(BinaryLogicOp.Impl, b.Right, b.Left));
                title = "Eliminacja równoważności (⇔)";
                explanation = $"Zamieniono ({b.Left.Format()} ⇔ {b.Right.Format()}) na ({b.Left.Format()} ⇒ {b.Right.Format()}) ∧ ({b.Right.Format()} ⇒ {b.Left.Format()}) z prawa: (α ⇔ β) ⇔ (α ⇒ β) ∧ (β ⇒ α).";
                return true;
            }
            if (b.Op == BinaryLogicOp.Xor)
            {
                next = new LogicBinary(BinaryLogicOp.And,
                    new LogicBinary(BinaryLogicOp.Or, b.Left, b.Right),
                    new LogicNot(new LogicBinary(BinaryLogicOp.And, b.Left, b.Right)));
                title = "Eliminacja XOR (⊕)";
                explanation = $"Zamieniono ({b.Left.Format()} ⊕ {b.Right.Format()}) na ({b.Left.Format()} ∨ {b.Right.Format()}) ∧ ¬({b.Left.Format()} ∧ {b.Right.Format()}).";
                return true;
            }
            if (TryStepEliminateIffXor(b.Left, out var nl, out title, out explanation))
            {
                next = new LogicBinary(b.Op, nl, b.Right);
                return true;
            }
            if (TryStepEliminateIffXor(b.Right, out var nr, out title, out explanation))
            {
                next = new LogicBinary(b.Op, b.Left, nr);
                return true;
            }
        }
        else if (e is LogicNot n && TryStepEliminateIffXor(n.Inner, out var ni, out title, out explanation))
        {
            next = new LogicNot(ni);
            return true;
        }
        next = e; title = ""; explanation = "";
        return false;
    }

    private static bool TryStepEliminateImpl(LogicExpr e, out LogicExpr next, out string explanation)
    {
        if (e is LogicBinary b)
        {
            if (b.Op == BinaryLogicOp.Impl)
            {
                next = new LogicBinary(BinaryLogicOp.Or, new LogicNot(b.Left), b.Right);
                explanation = $"Zamieniono implikację ({b.Left.Format()} ⇒ {b.Right.Format()}) na (¬{WrapIfComplex(b.Left)} ∨ {b.Right.Format()}) z prawa eliminacji implikacji: (α ⇒ β) ⇔ ¬α ∨ β.";
                return true;
            }
            if (TryStepEliminateImpl(b.Left, out var nl, out explanation))
            {
                next = new LogicBinary(b.Op, nl, b.Right);
                return true;
            }
            if (TryStepEliminateImpl(b.Right, out var nr, out explanation))
            {
                next = new LogicBinary(b.Op, b.Left, nr);
                return true;
            }
        }
        else if (e is LogicNot n && TryStepEliminateImpl(n.Inner, out var ni, out explanation))
        {
            next = new LogicNot(ni);
            return true;
        }
        next = e; explanation = "";
        return false;
    }

    private static bool TryStepPushNegation(LogicExpr e, out LogicExpr next, out string title, out string explanation)
    {
        if (e is LogicNot n)
        {
            if (n.Inner is LogicNot nn)
            {
                next = nn.Inner;
                title = "Prawo podwójnej negacji";
                explanation = $"Usunięto podwójną negację ¬(¬{WrapIfComplex(nn.Inner)}) ⇔ {nn.Inner.Format()}.";
                return true;
            }
            if (n.Inner is LogicConst c)
            {
                next = new LogicConst(!c.Value);
                title = "Negacja stałej logicznej";
                explanation = $"Zamieniono ¬{(c.Value ? 1 : 0)} na {(!c.Value ? 1 : 0)}.";
                return true;
            }
            if (n.Inner is LogicBinary { Op: BinaryLogicOp.And } ba)
            {
                next = new LogicBinary(BinaryLogicOp.Or, new LogicNot(ba.Left), new LogicNot(ba.Right));
                title = "I prawo de Morgana";
                explanation = $"Zastosowano ¬(α ∧ β) ⇔ ¬α ∨ ¬β do wyrażenia ¬({ba.Format()}).";
                return true;
            }
            if (n.Inner is LogicBinary { Op: BinaryLogicOp.Or } bo)
            {
                next = new LogicBinary(BinaryLogicOp.And, new LogicNot(bo.Left), new LogicNot(bo.Right));
                title = "II prawo de Morgana";
                explanation = $"Zastosowano ¬(α ∨ β) ⇔ ¬α ∧ ¬β do wyrażenia ¬({bo.Format()}).";
                return true;
            }
            if (TryStepPushNegation(n.Inner, out var ni, out title, out explanation))
            {
                next = new LogicNot(ni);
                return true;
            }
        }
        else if (e is LogicBinary b)
        {
            if (TryStepPushNegation(b.Left, out var nl, out title, out explanation))
            {
                next = new LogicBinary(b.Op, nl, b.Right);
                return true;
            }
            if (TryStepPushNegation(b.Right, out var nr, out title, out explanation))
            {
                next = new LogicBinary(b.Op, b.Left, nr);
                return true;
            }
        }
        next = e; title = ""; explanation = "";
        return false;
    }

    private static void FlattenOp(LogicExpr e, BinaryLogicOp op, List<LogicExpr> acc)
    {
        if (e is LogicBinary b && b.Op == op)
        {
            FlattenOp(b.Left, op, acc);
            FlattenOp(b.Right, op, acc);
        }
        else
        {
            acc.Add(e);
        }
    }

    private static LogicExpr RebuildOp(List<LogicExpr> terms, BinaryLogicOp op, bool emptyConst) =>
        terms.Count == 0
            ? new LogicConst(emptyConst)
            : terms.Aggregate((a, b) => new LogicBinary(op, a, b));

    private static bool IsComplementaryPair(LogicExpr a, LogicExpr b) =>
        (a is LogicNot na && na.Inner.CanonicalKey() == b.CanonicalKey()) ||
        (b is LogicNot nb && nb.Inner.CanonicalKey() == a.CanonicalKey());

    private static bool TryStepSmartSimplify(LogicExpr e, out LogicExpr next, out string title, out string explanation)
    {
        if (e is LogicBinary { Op: BinaryLogicOp.Or } orNode)
        {
            var disjuncts = new List<LogicExpr>();
            FlattenOp(orNode, BinaryLogicOp.Or, disjuncts);

            // 1. Constant 1 in OR -> whole OR = 1 (domination)
            if (disjuncts.Any(d => d is LogicConst { Value: true }))
            {
                next = new LogicConst(true);
                title = "Uproszczenie (element pochłaniający ∨)";
                explanation = "Alternatywa zawierająca stałą 1 jest zawsze prawdziwa: α ∨ 1 ⇔ 1.";
                return true;
            }

            // 2. Constant 0 in OR -> remove 0 (neutral element)
            if (disjuncts.Any(d => d is LogicConst { Value: false }) && disjuncts.Count > 1)
            {
                var kept = disjuncts.Where(d => d is not LogicConst { Value: false }).ToList();
                next = RebuildOp(kept, BinaryLogicOp.Or, false);
                title = "Uproszczenie (element neutralny ∨)";
                explanation = "Usunięto stałą 0 z alternatywy z prawa elementu neutralnego: α ∨ 0 ⇔ α.";
                return true;
            }

            // 3. Excluded middle among disjuncts: p ∨ ¬p => 1
            for (int i = 0; i < disjuncts.Count; i++)
            {
                for (int j = i + 1; j < disjuncts.Count; j++)
                {
                    if (IsComplementaryPair(disjuncts[i], disjuncts[j]))
                    {
                        next = new LogicConst(true);
                        title = "Uproszczenie (prawo wyłączonego środka)";
                        explanation = $"Zamieniono kolejność (przemienność/łączność ∨) i połączono {disjuncts[i].Format()} z {disjuncts[j].Format()}: ({disjuncts[i].Format()} ∨ {disjuncts[j].Format()}) ⇔ 1, a α ∨ 1 ⇔ 1.";
                        return true;
                    }
                }
            }

            // 4. Duplicate disjuncts (idempotence: p ∨ p => p)
            for (int i = 0; i < disjuncts.Count; i++)
            {
                for (int j = i + 1; j < disjuncts.Count; j++)
                {
                    if (disjuncts[i].CanonicalKey() == disjuncts[j].CanonicalKey())
                    {
                        var dup = disjuncts[j].Format();
                        disjuncts.RemoveAt(j);
                        next = RebuildOp(disjuncts, BinaryLogicOp.Or, false);
                        title = "Uproszczenie (idempotentność ∨)";
                        explanation = $"Usunięto powtórzony składnik {dup} z prawa idempotentności: α ∨ α ⇔ α.";
                        return true;
                    }
                }
            }

            // 5. Absorption across ANY order in OR: if disjunct A appears as a conjunct inside disjunct (A ∧ B), drop (A ∧ B)!
            // Example: ((p ∧ ¬q) ∨ (q ∧ ¬p)) ∨ p ∨ ¬q -> p absorbs (p ∧ ¬q)!
            for (int i = 0; i < disjuncts.Count; i++)
            {
                if (disjuncts[i] is not LogicBinary { Op: BinaryLogicOp.And }) continue;
                var conjuncts = new List<LogicExpr>();
                FlattenOp(disjuncts[i], BinaryLogicOp.And, conjuncts);

                // First check if this conjunction itself contains a contradiction (q ∧ ¬q => 0)
                for (int a = 0; a < conjuncts.Count; a++)
                {
                    for (int b = a + 1; b < conjuncts.Count; b++)
                    {
                        if (IsComplementaryPair(conjuncts[a], conjuncts[b]))
                        {
                            string dropped = disjuncts[i].Format();
                            disjuncts.RemoveAt(i);
                            next = RebuildOp(disjuncts, BinaryLogicOp.Or, false);
                            title = "Uproszczenie (prawo sprzeczności)";
                            explanation = $"Człon ({dropped}) zawiera parę sprzeczną ({conjuncts[a].Format()} ∧ {conjuncts[b].Format()}) ⇔ 0, więc znika z alternatywy (α ∨ 0 ⇔ α).";
                            return true;
                        }
                    }
                }

                // Check absorption by any other disjunct (reordering via commutativity & associativity!)
                foreach (var other in disjuncts)
                {
                    if (ReferenceEquals(other, disjuncts[i])) continue;
                    string ok = other.CanonicalKey();
                    if (conjuncts.Any(c => c.CanonicalKey() == ok))
                    {
                        string absorbed = disjuncts[i].Format();
                        disjuncts.RemoveAt(i);
                        next = RebuildOp(disjuncts, BinaryLogicOp.Or, false);
                        title = "Uproszczenie (przemienność + prawo pochłaniania)";
                        explanation = $"Połączono {other.Format()} z członem ({absorbed}) dzięki przemienności/łączności ∨ — z prawa pochłaniania α ∨ (α ∧ β) ⇔ α cały człon ({absorbed}) znika!";
                        return true;
                    }
                }
            }

            // Recurse into children
            for (int i = 0; i < disjuncts.Count; i++)
            {
                if (TryStepSmartSimplify(disjuncts[i], out var subNext, out title, out explanation))
                {
                    disjuncts[i] = subNext;
                    next = RebuildOp(disjuncts, BinaryLogicOp.Or, false);
                    return true;
                }
            }
        }
        else if (e is LogicBinary { Op: BinaryLogicOp.And } andNode)
        {
            var conjuncts = new List<LogicExpr>();
            FlattenOp(andNode, BinaryLogicOp.And, conjuncts);

            if (conjuncts.Any(c => c is LogicConst { Value: false }))
            {
                next = new LogicConst(false);
                title = "Uproszczenie (element pochłaniający ∧)";
                explanation = "Koniunkcja zawierająca stałą 0 jest zawsze fałszywa: α ∧ 0 ⇔ 0.";
                return true;
            }
            if (conjuncts.Any(c => c is LogicConst { Value: true }) && conjuncts.Count > 1)
            {
                var kept = conjuncts.Where(c => c is not LogicConst { Value: true }).ToList();
                next = RebuildOp(kept, BinaryLogicOp.And, true);
                title = "Uproszczenie (element neutralny ∧)";
                explanation = "Usunięto stałą 1 (prawdziwą klauzulę) z koniunkcji: α ∧ 1 ⇔ α.";
                return true;
            }

            // Contradiction inside AND: p ∧ ¬p => 0
            for (int i = 0; i < conjuncts.Count; i++)
            {
                for (int j = i + 1; j < conjuncts.Count; j++)
                {
                    if (IsComplementaryPair(conjuncts[i], conjuncts[j]))
                    {
                        next = new LogicConst(false);
                        title = "Uproszczenie (prawo sprzeczności)";
                        explanation = $"Połączono {conjuncts[i].Format()} oraz {conjuncts[j].Format()}: ({conjuncts[i].Format()} ∧ {conjuncts[j].Format()}) ⇔ 0.";
                        return true;
                    }
                }
            }

            // Recurse into children
            for (int i = 0; i < conjuncts.Count; i++)
            {
                if (TryStepSmartSimplify(conjuncts[i], out var subNext, out title, out explanation))
                {
                    conjuncts[i] = subNext;
                    next = RebuildOp(conjuncts, BinaryLogicOp.And, true);
                    return true;
                }
            }
        }

        next = e; title = ""; explanation = "";
        return false;
    }

    private static bool TryStepSmartDistributeOrOverAnd(LogicExpr e, out LogicExpr next, out string explanation)
    {
        if (e is LogicBinary { Op: BinaryLogicOp.And } andNode)
        {
            if (TryStepSmartDistributeOrOverAnd(andNode.Left, out var nl, out explanation))
            {
                next = new LogicBinary(BinaryLogicOp.And, nl, andNode.Right);
                return true;
            }
            if (TryStepSmartDistributeOrOverAnd(andNode.Right, out var nr, out explanation))
            {
                next = new LogicBinary(BinaryLogicOp.And, andNode.Left, nr);
                return true;
            }
            next = e; explanation = "";
            return false;
        }

        if (e is LogicBinary { Op: BinaryLogicOp.Or } orNode)
        {
            // Flatten the OR into all top-level disjuncts so we can pick the SMARTEST order!
            var disjuncts = new List<LogicExpr>();
            FlattenOp(orNode, BinaryLogicOp.Or, disjuncts);

            // Find all disjuncts that are ANDs (need distribution)
            int bestAndIdx = -1;
            int bestScore = int.MaxValue;
            for (int i = 0; i < disjuncts.Count; i++)
            {
                if (disjuncts[i] is LogicBinary { Op: BinaryLogicOp.And })
                {
                    int sz = disjuncts[i].CanonicalKey().Length;
                    if (sz < bestScore) { bestScore = sz; bestAndIdx = i; }
                }
            }

            if (bestAndIdx >= 0)
            {
                var andTerm = (LogicBinary)disjuncts[bestAndIdx];
                // Group all OTHER disjuncts (preferring literals!) into rest
                var restTerms = new List<LogicExpr>();
                for (int i = 0; i < disjuncts.Count; i++)
                    if (i != bestAndIdx) restTerms.Add(disjuncts[i]);

                // Put simple literals first in rest so it reads super cleanly
                var restExpr = RebuildOp(restTerms, BinaryLogicOp.Or, false);

                var leftBranch = new LogicBinary(BinaryLogicOp.Or, andTerm.Left, restExpr);
                var rightBranch = new LogicBinary(BinaryLogicOp.Or, andTerm.Right, restExpr);
                next = new LogicBinary(BinaryLogicOp.And, leftBranch, rightBranch);
                explanation = $"Wybrano człon koniunkcyjny ({andTerm.Format()}) i rozdzielono go względem ({restExpr.Format()}) z prawa: (α ∧ β) ∨ γ ⇔ (α ∨ γ) ∧ (β ∨ γ).";
                return true;
            }
        }

        next = e; explanation = "";
        return false;
    }

    private static string WrapIfComplex(LogicExpr e) =>
        e is LogicVar or LogicConst or LogicNot ? e.Format() : $"({e.Format()})";

    private static LogicExpr EliminateIffXor(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => e,
        LogicNot n => new LogicNot(EliminateIffXor(n.Inner)),
        LogicBinary b when b.Op == BinaryLogicOp.Iff =>
            new LogicBinary(BinaryLogicOp.And,
                new LogicBinary(BinaryLogicOp.Impl, EliminateIffXor(b.Left), EliminateIffXor(b.Right)),
                new LogicBinary(BinaryLogicOp.Impl, EliminateIffXor(b.Right), EliminateIffXor(b.Left))),
        LogicBinary b when b.Op == BinaryLogicOp.Xor =>
            new LogicBinary(BinaryLogicOp.And,
                new LogicBinary(BinaryLogicOp.Or, EliminateIffXor(b.Left), EliminateIffXor(b.Right)),
                new LogicNot(new LogicBinary(BinaryLogicOp.And, EliminateIffXor(b.Left), EliminateIffXor(b.Right)))),
        LogicBinary b => new LogicBinary(b.Op, EliminateIffXor(b.Left), EliminateIffXor(b.Right)),
        _ => e
    };

    private static LogicExpr EliminateImpl(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => e,
        LogicNot n => new LogicNot(EliminateImpl(n.Inner)),
        LogicBinary b when b.Op == BinaryLogicOp.Impl =>
            new LogicBinary(BinaryLogicOp.Or, new LogicNot(EliminateImpl(b.Left)), EliminateImpl(b.Right)),
        LogicBinary b => new LogicBinary(b.Op, EliminateImpl(b.Left), EliminateImpl(b.Right)),
        _ => e
    };

    private static LogicExpr ToNnf(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => e,
        LogicNot n => n.Inner switch
        {
            LogicConst c => new LogicConst(!c.Value),
            LogicVar => n,
            LogicNot innerNot => ToNnf(innerNot.Inner),
            LogicBinary b when b.Op == BinaryLogicOp.And =>
                new LogicBinary(BinaryLogicOp.Or, ToNnf(new LogicNot(b.Left)), ToNnf(new LogicNot(b.Right))),
            LogicBinary b when b.Op == BinaryLogicOp.Or =>
                new LogicBinary(BinaryLogicOp.And, ToNnf(new LogicNot(b.Left)), ToNnf(new LogicNot(b.Right))),
            _ => new LogicNot(ToNnf(n.Inner))
        },
        LogicBinary b => new LogicBinary(b.Op, ToNnf(b.Left), ToNnf(b.Right)),
        _ => e
    };

    private record Literal(string? VarName, bool IsNegated, bool? ConstVal)
    {
        public string Format() => ConstVal.HasValue
            ? (ConstVal.Value ? "1" : "0")
            : (IsNegated ? $"¬{VarName}" : VarName!);

        public LogicExpr ToExpr() => ConstVal.HasValue
            ? new LogicConst(ConstVal.Value)
            : (IsNegated ? new LogicNot(new LogicVar(VarName!)) : new LogicVar(VarName!));
    }

    private static List<List<Literal>> ToCnfClauses(LogicExpr nnf)
    {
        switch (nnf)
        {
            case LogicConst c:
                return new() { new() { new Literal(null, false, c.Value) } };
            case LogicVar v:
                return new() { new() { new Literal(v.Name, false, null) } };
            case LogicNot { Inner: LogicVar v }:
                return new() { new() { new Literal(v.Name, true, null) } };
            case LogicBinary { Op: BinaryLogicOp.And } b:
                var left = ToCnfClauses(b.Left);
                var right = ToCnfClauses(b.Right);
                return left.Concat(right).ToList();
            case LogicBinary { Op: BinaryLogicOp.Or } b:
                var lClauses = ToCnfClauses(b.Left);
                var rClauses = ToCnfClauses(b.Right);
                var result = new List<List<Literal>>();
                foreach (var lc in lClauses)
                {
                    foreach (var rc in rClauses)
                    {
                        var merged = lc.Concat(rc).Distinct().ToList();
                        result.Add(merged);
                        if (result.Count > 256) return result;
                    }
                }
                return result;
            default:
                return new();
        }
    }

    private static List<List<Literal>> ToDnfClauses(LogicExpr nnf)
    {
        switch (nnf)
        {
            case LogicConst c:
                return new() { new() { new Literal(null, false, c.Value) } };
            case LogicVar v:
                return new() { new() { new Literal(v.Name, false, null) } };
            case LogicNot { Inner: LogicVar v }:
                return new() { new() { new Literal(v.Name, true, null) } };
            case LogicBinary { Op: BinaryLogicOp.Or } b:
                var left = ToDnfClauses(b.Left);
                var right = ToDnfClauses(b.Right);
                return left.Concat(right).ToList();
            case LogicBinary { Op: BinaryLogicOp.And } b:
                var lClauses = ToDnfClauses(b.Left);
                var rClauses = ToDnfClauses(b.Right);
                var result = new List<List<Literal>>();
                foreach (var lc in lClauses)
                {
                    foreach (var rc in rClauses)
                    {
                        var merged = lc.Concat(rc).Distinct().ToList();
                        result.Add(merged);
                        if (result.Count > 256) return result;
                    }
                }
                return result;
            default:
                return new();
        }
    }

    private static LogicExpr BuildCnfExpr(List<List<Literal>> clauses)
    {
        if (clauses.Count == 0) return new LogicConst(true);
        var clauseExprs = clauses.Select(c =>
            c.Select(l => l.ToExpr()).Aggregate((a, b) => new LogicBinary(BinaryLogicOp.Or, a, b)));
        return clauseExprs.Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b));
    }

    private static LogicExpr BuildDnfExpr(List<List<Literal>> clauses)
    {
        if (clauses.Count == 0) return new LogicConst(false);
        var clauseExprs = clauses.Select(c =>
            c.Select(l => l.ToExpr()).Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b)));
        return clauseExprs.Aggregate((a, b) => new LogicBinary(BinaryLogicOp.Or, a, b));
    }

    private static string FormatClause(List<Literal> clause, string op, string emptyVal) =>
        clause.Count == 0 ? emptyVal : string.Join($" {op} ", clause.Select(l => l.Format()));

    private static string FormatCnfClauses(List<List<Literal>> clauses) =>
        clauses.Count == 1
            ? FormatClause(clauses[0], "∨", "0")
            : string.Join(" ∧ ", clauses.Select(c => c.Count > 1 ? $"({FormatClause(c, "∨", "0")})" : FormatClause(c, "∨", "0")));

    private static string FormatDnfClauses(List<List<Literal>> clauses) =>
        clauses.Count == 1
            ? FormatClause(clauses[0], "∧", "1")
            : string.Join(" ∨ ", clauses.Select(c => c.Count > 1 ? $"({FormatClause(c, "∧", "1")})" : FormatClause(c, "∧", "1")));

    private static List<List<Literal>> SimplifyClauses(List<List<Literal>> clauses)
    {
        // 1. Deduplicate literals within each clause and remove identical clauses
        var unique = new List<List<Literal>>();
        var seenKeys = new HashSet<string>();
        foreach (var c in clauses)
        {
            var dedup = c.Distinct().ToList();
            var key = string.Join(",", dedup.Select(l => l.Format()).OrderBy(x => x, StringComparer.Ordinal));
            if (seenKeys.Add(key))
                unique.Add(dedup);
        }

        // 2. Subsumption: if clause A is a strict subset of clause B, B is redundant (absorption law)
        var sets = unique.Select(c => c.ToHashSet()).ToList();
        var kept = new List<List<Literal>>();
        for (int i = 0; i < unique.Count; i++)
        {
            bool subsumed = false;
            for (int j = 0; j < unique.Count; j++)
            {
                if (i != j && sets[j].Count < sets[i].Count && sets[j].IsSubsetOf(sets[i]))
                {
                    subsumed = true;
                    break;
                }
            }
            if (!subsumed) kept.Add(unique[i]);
        }

        return kept.Count > 0 ? kept : unique;
    }

    private static (bool IsTaut, string Detail) AnalyzeCnfClause(List<Literal> clause)
    {
        if (clause.Any(l => l.ConstVal == true))
            return (true, "Zawiera stałą 1 (zawsze prawdziwa)");

        var pos = clause.Where(l => l.VarName != null && !l.IsNegated).Select(l => l.VarName!).ToHashSet();
        var neg = clause.Where(l => l.VarName != null && l.IsNegated).Select(l => l.VarName!).ToHashSet();
        var pair = pos.Intersect(neg).FirstOrDefault();
        if (pair != null)
            return (true, $"Zawiera parę komplementarną {pair} ∨ ¬{pair} ≡ 1");

        var falsify = clause
            .Where(l => l.VarName != null)
            .Select(l => $"{l.VarName} = {(l.IsNegated ? 1 : 0)}")
            .Distinct();
        return (false, $"Brak pary komplementarnej — fałszywa dla: {string.Join(", ", falsify)}");
    }

    private static (bool IsContra, string Detail) AnalyzeDnfClause(List<Literal> clause)
    {
        if (clause.Any(l => l.ConstVal == false))
            return (true, "Zawiera stałą 0 (zawsze fałszywa)");

        var pos = clause.Where(l => l.VarName != null && !l.IsNegated).Select(l => l.VarName!).ToHashSet();
        var neg = clause.Where(l => l.VarName != null && l.IsNegated).Select(l => l.VarName!).ToHashSet();
        var pair = pos.Intersect(neg).FirstOrDefault();
        if (pair != null)
            return (true, $"Zawiera parę sprzeczną {pair} ∧ ¬{pair} ≡ 0");

        var sat = clause
            .Where(l => l.VarName != null)
            .Select(l => $"{l.VarName} = {(l.IsNegated ? 0 : 1)}")
            .Distinct();
        return (false, $"Niesprzeczna — prawdziwa dla: {string.Join(", ", sat)}");
    }

    private static string BuildCanonicalForm(LogicExpr expr, List<string> vars, bool isCnf)
    {
        if (vars.Count == 0) return expr.Evaluate(new Dictionary<string, bool>()) ? "1" : "0";
        if (vars.Count > 5) return "(pominięto dla > 5 zmiennych)";

        int total = 1 << vars.Count;
        var terms = new List<string>();
        var env = new Dictionary<string, bool>();

        for (int mask = 0; mask < total; mask++)
        {
            for (int j = 0; j < vars.Count; j++)
                env[vars[j]] = ((mask >> (vars.Count - 1 - j)) & 1) == 1;

            bool val = expr.Evaluate(env);
            if (isCnf && !val)
            {
                // Maxterm: 0 -> p, 1 -> ¬p
                var lits = vars.Select(v => env[v] ? $"¬{v}" : v);
                terms.Add($"({string.Join(" ∨ ", lits)})");
            }
            else if (!isCnf && val)
            {
                // Minterm: 1 -> p, 0 -> ¬p
                var lits = vars.Select(v => env[v] ? v : $"¬{v}");
                terms.Add($"({string.Join(" ∧ ", lits)})");
            }
        }

        if (terms.Count == 0)
            return isCnf ? "1 (brak wierszy zerowych — tautologia)" : "0 (brak wierszy jedynkowych — sprzeczność)";

        return string.Join(isCnf ? " ∧ " : " ∨ ", terms);
    }

    // ==================== METHOD 3: METODA SKRÓCONA (NIE WPROST) ====================

    private record Obligation(LogicExpr Expr, bool Target, string Reason);

    private static ShortMethodResult BuildShortMethod(LogicExpr expr, List<string> vars)
    {
        var branches = new List<ShortMethodBranch>();
        int nextBranchId = 1;

        void Explore(
            string title,
            List<Obligation> queue,
            Dictionary<string, int> assignments,
            List<ShortMethodDeduction> trace)
        {
            if (branches.Count >= 32) return; // safety cap for pathological formulas

            var localQueue = new List<Obligation>(queue);
            var localAssign = new Dictionary<string, int>(assignments);
            var localTrace = new List<ShortMethodDeduction>(trace);

            // Propagate all deterministic rules AND unit-propagation using already-known variables
            while (localQueue.Count > 0)
            {
                // Pick a deterministic obligation if any exists
                int detIdx = localQueue.FindIndex(IsDeterministic);
                if (detIdx >= 0)
                {
                    var ob = localQueue[detIdx];
                    localQueue.RemoveAt(detIdx);

                    int valInt = ob.Target ? 1 : 0;
                    localTrace.Add(new ShortMethodDeduction(ob.Expr.Format(), valInt, ob.Reason));

                    if (ob.Expr is LogicConst c)
                    {
                        if (c.Value != ob.Target)
                        {
                            branches.Add(new ShortMethodBranch(
                                nextBranchId++, title, localTrace, localAssign,
                                HasContradiction: true,
                                ContradictionDetail: $"Stała {(c.Value ? 1 : 0)} musi mieć wartość {valInt} — SPRZECZNOŚĆ!",
                                Outcome: "SPRZECZNOŚĆ ⊥"
                            ));
                            return;
                        }
                    }
                    else if (ob.Expr is LogicVar v)
                    {
                        if (localAssign.TryGetValue(v.Name, out int existing))
                        {
                            if (existing != valInt)
                            {
                                branches.Add(new ShortMethodBranch(
                                    nextBranchId++, title, localTrace, localAssign,
                                    HasContradiction: true,
                                    ContradictionDetail: $"Zmienna {v.Name} musi mieć jednocześnie wartość {existing} oraz {valInt} — SPRZECZNOŚĆ!",
                                    Outcome: "SPRZECZNOŚĆ ⊥"
                                ));
                                return;
                            }
                        }
                        else
                        {
                            localAssign[v.Name] = valInt;
                        }
                    }
                    else if (ob.Expr is LogicNot n)
                    {
                        localQueue.Add(new Obligation(n.Inner, !ob.Target,
                            $"z ¬({n.Inner.Format()}) = {valInt} wynika {n.Inner.Format()} = {(!ob.Target ? 1 : 0)}"));
                    }
                    else if (ob.Expr is LogicBinary b)
                    {
                        if (b.Op == BinaryLogicOp.Impl && !ob.Target)
                        {
                            localQueue.Add(new Obligation(b.Left, true, "implikacja = 0 ⇒ poprzednik = 1"));
                            localQueue.Add(new Obligation(b.Right, false, "implikacja = 0 ⇒ następnik = 0"));
                        }
                        else if (b.Op == BinaryLogicOp.Or && !ob.Target)
                        {
                            localQueue.Add(new Obligation(b.Left, false, "alternatywa = 0 ⇒ lewy składnik = 0"));
                            localQueue.Add(new Obligation(b.Right, false, "alternatywa = 0 ⇒ prawy składnik = 0"));
                        }
                        else if (b.Op == BinaryLogicOp.And && ob.Target)
                        {
                            localQueue.Add(new Obligation(b.Left, true, "koniunkcja = 1 ⇒ lewy składnik = 1"));
                            localQueue.Add(new Obligation(b.Right, true, "koniunkcja = 1 ⇒ prawy składnik = 1"));
                        }
                    }
                    continue;
                }

                // Smart unit propagation: simplify any binary obligation whose left or right side is already known!
                bool madeProgress = false;
                for (int i = 0; i < localQueue.Count; i++)
                {
                    if (localQueue[i].Expr is not LogicBinary binProp) continue;
                    bool? lv = TryEvalPartial(binProp.Left, localAssign);
                    bool? rv = TryEvalPartial(binProp.Right, localAssign);
                    if (lv == null && rv == null) continue;

                    var ob = localQueue[i];
                    localQueue.RemoveAt(i);
                    madeProgress = true;
                    int targetInt = ob.Target ? 1 : 0;

                    if (lv != null && rv != null)
                    {
                        bool actual = EvalOp(binProp.Op, lv.Value, rv.Value);
                        if (actual != ob.Target)
                        {
                            localTrace.Add(new ShortMethodDeduction(binProp.Format(), targetInt,
                                $"podstawienie znanych wartości: {(lv.Value ? 1 : 0)} {binProp.Symbol} {(rv.Value ? 1 : 0)} = {(actual ? 1 : 0)} ≠ {targetInt}"));
                            branches.Add(new ShortMethodBranch(
                                nextBranchId++, title, localTrace, localAssign,
                                HasContradiction: true,
                                ContradictionDetail: $"Podstawienie znanych zmiennych do {binProp.Format()} daje {(actual ? 1 : 0)}, a wymagane jest {targetInt} — SPRZECZNOŚĆ!",
                                Outcome: "SPRZECZNOŚĆ ⊥"
                            ));
                            return;
                        }
                        localTrace.Add(new ShortMethodDeduction(binProp.Format(), targetInt,
                            $"już spełnione przez znane zmienne: {(lv.Value ? 1 : 0)} {binProp.Symbol} {(rv.Value ? 1 : 0)} = {targetInt}"));
                        break;
                    }

                    // Exactly one side is known -> deduce the other or discharge immediately
                    if (binProp.Op == BinaryLogicOp.Impl && ob.Target)
                    {
                        if (lv == false || rv == true)
                            localTrace.Add(new ShortMethodDeduction(binProp.Format(), 1, "implikacja = 1 już spełniona przez znaną wartość"));
                        else if (lv == true)
                            localQueue.Add(new Obligation(binProp.Right, true, $"z ({binProp.Format()}) = 1 oraz {binProp.Left.Format()} = 1 wynika {binProp.Right.Format()} = 1"));
                        else if (rv == false)
                            localQueue.Add(new Obligation(binProp.Left, false, $"z ({binProp.Format()}) = 1 oraz {binProp.Right.Format()} = 0 wynika {binProp.Left.Format()} = 0"));
                    }
                    else if (binProp.Op == BinaryLogicOp.And && !ob.Target)
                    {
                        if (lv == false || rv == false)
                            localTrace.Add(new ShortMethodDeduction(binProp.Format(), 0, "koniunkcja = 0 już spełniona przez znaną wartość"));
                        else if (lv == true)
                            localQueue.Add(new Obligation(binProp.Right, false, $"z ({binProp.Format()}) = 0 oraz {binProp.Left.Format()} = 1 wynika {binProp.Right.Format()} = 0"));
                        else if (rv == true)
                            localQueue.Add(new Obligation(binProp.Left, false, $"z ({binProp.Format()}) = 0 oraz {binProp.Right.Format()} = 1 wynika {binProp.Left.Format()} = 0"));
                    }
                    else if (binProp.Op == BinaryLogicOp.Or && ob.Target)
                    {
                        if (lv == true || rv == true)
                            localTrace.Add(new ShortMethodDeduction(binProp.Format(), 1, "alternatywa = 1 już spełniona przez znaną wartość"));
                        else if (lv == false)
                            localQueue.Add(new Obligation(binProp.Right, true, $"z ({binProp.Format()}) = 1 oraz {binProp.Left.Format()} = 0 wynika {binProp.Right.Format()} = 1"));
                        else if (rv == false)
                            localQueue.Add(new Obligation(binProp.Left, true, $"z ({binProp.Format()}) = 1 oraz {binProp.Right.Format()} = 0 wynika {binProp.Left.Format()} = 1"));
                    }
                    else if (binProp.Op == BinaryLogicOp.Iff)
                    {
                        if (lv != null)
                        {
                            bool req = ob.Target ? lv.Value : !lv.Value;
                            localQueue.Add(new Obligation(binProp.Right, req, $"z ({binProp.Format()}) = {targetInt} oraz {binProp.Left.Format()} = {(lv.Value ? 1 : 0)} wynika {binProp.Right.Format()} = {(req ? 1 : 0)}"));
                        }
                        else if (rv != null)
                        {
                            bool req = ob.Target ? rv.Value : !rv.Value;
                            localQueue.Add(new Obligation(binProp.Left, req, $"z ({binProp.Format()}) = {targetInt} oraz {binProp.Right.Format()} = {(rv.Value ? 1 : 0)} wynika {binProp.Left.Format()} = {(req ? 1 : 0)}"));
                        }
                    }
                    else if (binProp.Op == BinaryLogicOp.Xor)
                    {
                        if (lv != null)
                        {
                            bool req = ob.Target ? !lv.Value : lv.Value;
                            localQueue.Add(new Obligation(binProp.Right, req, $"z ({binProp.Format()}) = {targetInt} oraz {binProp.Left.Format()} = {(lv.Value ? 1 : 0)} wynika {binProp.Right.Format()} = {(req ? 1 : 0)}"));
                        }
                        else if (rv != null)
                        {
                            bool req = ob.Target ? !rv.Value : rv.Value;
                            localQueue.Add(new Obligation(binProp.Left, req, $"z ({binProp.Format()}) = {targetInt} oraz {binProp.Right.Format()} = {(rv.Value ? 1 : 0)} wynika {binProp.Left.Format()} = {(req ? 1 : 0)}"));
                        }
                    }
                    break;
                }

                if (!madeProgress) break;
            }

            // If no more obligations, branch succeeded without contradiction -> counterexample!
            if (localQueue.Count == 0)
            {
                // Fill any unassigned vars with 0 for a complete counterexample
                foreach (var v in vars)
                    if (!localAssign.ContainsKey(v)) localAssign[v] = 0;

                branches.Add(new ShortMethodBranch(
                    nextBranchId++, title, localTrace, localAssign,
                    HasContradiction: false,
                    ContradictionDetail: null,
                    Outcome: "BRAK SPRZECZNOŚCI (Kontrprzykład!)"
                ));
                return;
            }

            // Otherwise, branch on the first remaining binary obligation
            var branchOb = localQueue[0];
            var rest = localQueue.Skip(1).ToList();
            var bin = (LogicBinary)branchOb.Expr;
            int bVal = branchOb.Target ? 1 : 0;
            localTrace.Add(new ShortMethodDeduction(bin.Format(), bVal, $"{branchOb.Reason} → rozbicie na przypadki"));

            var cases = GetBranchCases(bin, branchOb.Target);
            for (int i = 0; i < cases.Count; i++)
            {
                var (caseLabel, newObs) = cases[i];
                var nextQ = new List<Obligation>(newObs);
                nextQ.AddRange(rest);
                string subTitle = title == "Gałąź główna" ? $"Przypadek {i + 1}: {caseLabel}" : $"{title} → {caseLabel}";
                Explore(subTitle, nextQ, localAssign, localTrace);
            }
        }

        Explore(
            "Gałąź główna",
            new List<Obligation> { new Obligation(expr, false, "Założenie nie wprost: cała formuła = 0") },
            new Dictionary<string, int>(),
            new List<ShortMethodDeduction>()
        );

        bool allContradict = branches.Count > 0 && branches.All(b => b.HasContradiction);
        var counterBranch = branches.FirstOrDefault(b => !b.HasContradiction);

        string conclusion = allContradict
            ? $"Wszystkie gałęzie ({branches.Count}) doprowadziły do sprzeczności (⊥). Założenie, że formuła może być fałszywa, jest błędne ⇒ Formuła JEST TAUTOLOGIĄ!"
            : $"Gałąź \"{counterBranch!.Title}\" nie doprowadziła do sprzeczności ⇒ Formuła NIE jest tautologią. Kontrprzykład: {string.Join(", ", counterBranch.VariableAssignments.OrderBy(k => k.Key).Select(k => $"{k.Key}={k.Value}"))}.";

        return new ShortMethodResult(
            InitialAssumption: $"Zakładamy nie wprost, że: {expr.Format()} = 0",
            Branches: branches,
            AllBranchesContradict: allContradict,
            CounterexampleValuation: counterBranch?.VariableAssignments,
            ConclusionText: conclusion
        );
    }

    private static bool? TryEvalPartial(LogicExpr expr, Dictionary<string, int> assign) => expr switch
    {
        LogicConst c => c.Value,
        LogicVar v => assign.TryGetValue(v.Name, out int val) ? val == 1 : null,
        LogicNot n => TryEvalPartial(n.Inner, assign) is bool iv ? !iv : null,
        LogicBinary b => (TryEvalPartial(b.Left, assign), TryEvalPartial(b.Right, assign)) switch
        {
            (bool l, bool r) => EvalOp(b.Op, l, r),
            _ => null
        },
        _ => null
    };

    private static bool EvalOp(BinaryLogicOp op, bool l, bool r) => op switch
    {
        BinaryLogicOp.And => l && r,
        BinaryLogicOp.Or => l || r,
        BinaryLogicOp.Impl => !l || r,
        BinaryLogicOp.Iff => l == r,
        BinaryLogicOp.Xor => l ^ r,
        _ => false
    };

    private static bool IsDeterministic(Obligation ob) => ob.Expr switch
    {
        LogicVar or LogicConst or LogicNot => true,
        LogicBinary { Op: BinaryLogicOp.Impl } => !ob.Target,
        LogicBinary { Op: BinaryLogicOp.Or } => !ob.Target,
        LogicBinary { Op: BinaryLogicOp.And } => ob.Target,
        _ => false
    };

    private static List<(string Label, List<Obligation> Obs)> GetBranchCases(LogicBinary b, bool target)
    {
        string l = b.Left.Format(), r = b.Right.Format();
        return (b.Op, target) switch
        {
            (BinaryLogicOp.And, false) => new()
            {
                ($"{l} = 0", new() { new Obligation(b.Left, false, "koniunkcja = 0 (przypadek lewy = 0)") }),
                ($"{r} = 0", new() { new Obligation(b.Right, false, "koniunkcja = 0 (przypadek prawy = 0)") })
            },
            (BinaryLogicOp.Or, true) => new()
            {
                ($"{l} = 1", new() { new Obligation(b.Left, true, "alternatywa = 1 (przypadek lewy = 1)") }),
                ($"{r} = 1", new() { new Obligation(b.Right, true, "alternatywa = 1 (przypadek prawy = 1)") })
            },
            (BinaryLogicOp.Impl, true) => new()
            {
                ($"{l} = 0", new() { new Obligation(b.Left, false, "implikacja = 1 (przypadek poprzednik = 0)") }),
                ($"{r} = 1", new() { new Obligation(b.Right, true, "implikacja = 1 (przypadek następnik = 1)") })
            },
            (BinaryLogicOp.Iff, true) => new()
            {
                ($"{l} = 1 i {r} = 1", new()
                {
                    new Obligation(b.Left, true, "równoważność = 1 (oba = 1)"),
                    new Obligation(b.Right, true, "równoważność = 1 (oba = 1)")
                }),
                ($"{l} = 0 i {r} = 0", new()
                {
                    new Obligation(b.Left, false, "równoważność = 1 (oba = 0)"),
                    new Obligation(b.Right, false, "równoważność = 1 (oba = 0)")
                })
            },
            (BinaryLogicOp.Iff, false) => new()
            {
                ($"{l} = 1 i {r} = 0", new()
                {
                    new Obligation(b.Left, true, "równoważność = 0 (różne wartości)"),
                    new Obligation(b.Right, false, "równoważność = 0 (różne wartości)")
                }),
                ($"{l} = 0 i {r} = 1", new()
                {
                    new Obligation(b.Left, false, "równoważność = 0 (różne wartości)"),
                    new Obligation(b.Right, true, "równoważność = 0 (różne wartości)")
                })
            },
            (BinaryLogicOp.Xor, true) => new()
            {
                ($"{l} = 1 i {r} = 0", new()
                {
                    new Obligation(b.Left, true, "XOR = 1 (różne wartości)"),
                    new Obligation(b.Right, false, "XOR = 1 (różne wartości)")
                }),
                ($"{l} = 0 i {r} = 1", new()
                {
                    new Obligation(b.Left, false, "XOR = 1 (różne wartości)"),
                    new Obligation(b.Right, true, "XOR = 1 (różne wartości)")
                })
            },
            (BinaryLogicOp.Xor, false) => new()
            {
                ($"{l} = 1 i {r} = 1", new()
                {
                    new Obligation(b.Left, true, "XOR = 0 (równe wartości)"),
                    new Obligation(b.Right, true, "XOR = 0 (równe wartości)")
                }),
                ($"{l} = 0 i {r} = 0", new()
                {
                    new Obligation(b.Left, false, "XOR = 0 (równe wartości)"),
                    new Obligation(b.Right, false, "XOR = 0 (równe wartości)")
                })
            },
            _ => new()
        };
    }
}
