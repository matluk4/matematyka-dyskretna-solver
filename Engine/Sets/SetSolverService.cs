using DiscreteMathSolver.Engine.Logic;
using DiscreteMathSolver.Models;

namespace DiscreteMathSolver.Engine.Sets;

public sealed class SetSolverService
{
    private readonly Z3Verifier _z3;
    private readonly DirectProofEngine _directProof;

    public SetSolverService(Z3Verifier z3, DirectProofEngine directProof)
    {
        _z3 = z3;
        _directProof = directProof;
    }

    public SetSolveResponse Solve(string input)
    {
        try
        {
            var stmt = SetParser.Parse(input);
            var vars = stmt.GetOrderedVars();
            var pointwiseLogic = stmt.ToPointwiseLogic();
            var (isTaut, _, z3Info) = _z3.VerifyFormula(pointwiseLogic);

            SetCounterexample? counterexample = null;
            if (!isTaut && z3Info.CounterexampleAssignment != null)
            {
                counterexample = BuildCounterexample(stmt, vars, z3Info.CounterexampleAssignment);
            }

            string verdictTitle = isTaut
                ? "TAUTOLOGIA TEORII MNOGOŚCI (TTM)"
                : "FAŁSZ — NIE JEST PRAWEM RACHUNKU ZBIORÓW";

            string verdictExplanation = stmt.Kind switch
            {
                "Equality" => isTaut
                    ? "Równość zachodzi dla dowolnych zbiorów (funkcje charakterystyczne stron L i P są identyczne)."
                    : "Równość nie zachodzi dla wszystkich zbiorów — Z3 wyznaczył konkretny kontrprzykład.",
                "Subset" => isTaut
                    ? "Zawieranie zachodzi dla dowolnych zbiorów."
                    : "Zawieranie nie zachodzi dla wszystkich zbiorów — znaleziono kontrprzykład.",
                "Implication" => isTaut
                    ? "Implikacja zachodzi dla dowolnych zbiorów spełniających założenia."
                    : "Implikacja nie zachodzi — istnieją zbiory spełniające założenia, dla których teza jest fałszywa.",
                "Equivalence" => isTaut
                    ? "Równoważność relacji zbiorowych zachodzi w obie strony (⇒ oraz ⇐) dla dowolnych zbiorów."
                    : "Równoważność nie zachodzi — Z3 wyznaczył kontrprzykład, dla którego jedna strona jest prawdziwa, a druga fałszywa.",
                _ => ""
            };

            var m1 = BuildTruthTable(stmt, vars, isTaut);
            var m2 = BuildVennDiagram(stmt, vars, isTaut);
            var m3 = stmt.Kind switch
            {
                "Equality" => _directProof.ProveEquality(stmt.Equality!, isTaut, counterexample),
                "Subset" => _directProof.ProveSubset(stmt.Subset!, isTaut, counterexample),
                "Implication" => _directProof.ProveImplication(stmt.Implication!, isTaut, counterexample),
                "Equivalence" => _directProof.ProveEquivalence(stmt.Equivalence!, isTaut, counterexample),
                _ => throw new InvalidOperationException()
            };

            var krzFormula = LowercaseVars(pointwiseLogic).Format(setMembershipStyle: false);

            return new SetSolveResponse(
                Success: true,
                Error: null,
                OriginalInput: input,
                NormalizedFormula: stmt.Format(),
                StatementKind: stmt.Kind,
                IsTautology: isTaut,
                VerdictTitle: verdictTitle,
                VerdictExplanation: verdictExplanation,
                Variables: vars,
                Z3: z3Info,
                Method1TruthTable: m1,
                Method2Venn: m2,
                Method3DirectProof: m3,
                Counterexample: counterexample,
                EquivalentKrzFormula: krzFormula
            );
        }
        catch (Exception ex)
        {
            return new SetSolveResponse(
                Success: false,
                Error: ex.Message,
                OriginalInput: input,
                NormalizedFormula: "",
                StatementKind: "Error",
                IsTautology: false,
                VerdictTitle: "Błąd parsowania",
                VerdictExplanation: ex.Message,
                Variables: new(),
                Z3: new Z3VerificationInfo(false, _z3.Version, "ERROR", ex.Message, "", 0),
                Method1TruthTable: new SetTruthTableResult(new(), new(), "", ""),
                Method2Venn: new VennDiagramResult(false, ex.Message, 0, new(), "", "", null, null, null, null, new(), new(), new(), new(), new(), new(), new(), new(), "", new(), new()),
                Method3DirectProof: new DirectProofResult(false, "", new(), "", ""),
                Counterexample: null
            );
        }
    }

    // ==================== METHOD 1: TABELA 0-1 (FUNKCJA CHARAKTERYSTYCZNA χ) ====================

    private static SetTruthTableResult BuildTruthTable(ParsedSetStatement stmt, List<string> vars, bool isTaut)
    {
        var columns = new List<SetTruthTableColumn>();
        var rows = new List<SetTruthTableRow>();

        foreach (var v in vars)
            columns.Add(new SetTruthTableColumn($"χ({v})", "var"));

        if (vars.Count > 8)
        {
            return new SetTruthTableResult(
                columns,
                rows,
                isTaut ? "Weryfikacja Z3: TTM (tabela pominięta dla > 8 zbiorów)" : "Weryfikacja Z3: FAŁSZ (tabela pominięta dla > 8 zbiorów)",
                $"Wyrażenie zawiera {vars.Count} zbiorów (2^{vars.Count} wierszy). Aby uniknąć przeciążenia przeglądarki, tabelę 0–1 generujemy do 8 zbiorów — wynik został w pełni zweryfikowany przez solver Z3."
            );
        }

        if (stmt.Kind is "Equality" or "Subset")
        {
            SetExpr left = stmt.Kind == "Equality" ? stmt.Equality!.Left : stmt.Subset!.Left;
            SetExpr right = stmt.Kind == "Equality" ? stmt.Equality!.Right : stmt.Subset!.Right;

            var lhsSubs = CollectSubSetExprs(left);
            var rhsSubs = CollectSubSetExprs(right);

            for (int i = 0; i < lhsSubs.Count; i++)
                columns.Add(new SetTruthTableColumn($"χ({lhsSubs[i].Format()})", i == lhsSubs.Count - 1 ? "lhs" : "lhs_sub"));

            for (int i = 0; i < rhsSubs.Count; i++)
                columns.Add(new SetTruthTableColumn($"χ({rhsSubs[i].Format()})", i == rhsSubs.Count - 1 ? "rhs" : "rhs_sub"));

            var lhsLogics = lhsSubs.Select(e => e.ToMembershipLogic()).ToList();
            var rhsLogics = rhsSubs.Select(e => e.ToMembershipLogic()).ToList();

            int total = 1 << vars.Count;
            var env = new Dictionary<string, bool>();
            for (int mask = 0; mask < total; mask++)
            {
                var vals = new List<int>(columns.Count);
                for (int j = 0; j < vars.Count; j++)
                {
                    bool bit = ((mask >> (vars.Count - 1 - j)) & 1) == 1;
                    env[vars[j]] = bit;
                    vals.Add(bit ? 1 : 0);
                }

                bool lVal = false, rVal = false;
                for (int k = 0; k < lhsLogics.Count; k++)
                {
                    bool v = lhsLogics[k].Evaluate(env);
                    vals.Add(v ? 1 : 0);
                    if (k == lhsLogics.Count - 1) lVal = v;
                }
                for (int k = 0; k < rhsLogics.Count; k++)
                {
                    bool v = rhsLogics[k].Evaluate(env);
                    vals.Add(v ? 1 : 0);
                    if (k == rhsLogics.Count - 1) rVal = v;
                }

                bool match = stmt.Kind == "Equality" ? (lVal == rVal) : (!lVal || rVal);
                rows.Add(new SetTruthTableRow(vals, match, !match));
            }

            string concFormula = stmt.Kind == "Equality"
                ? (isTaut ? $"χ_L = χ({left.Format()}) = χ({right.Format()}) = χ_P  ⇒  TTM" : $"χ_L ≠ χ_P  (istnieją wiersze z różnymi wartościami)")
                : (isTaut ? $"χ_L ≤ χ_P w każdym wierszu  ⇒  TTM" : $"Istnieje wiersz z χ_L = 1 oraz χ_P = 0");

            string concText = isTaut
                ? "Kolumny funkcji charakterystycznej strony lewej (L) i prawej (P) spełniają warunek w każdym z 2^n wierszy — równość/zawieranie jest prawem teorii mnogości (TTM)."
                : "W zaznaczonych na czerwono wierszach funkcja charakterystyczna wykazuje niezgodność — każdy taki wiersz generuje kontrprzykład.";

            return new SetTruthTableResult(columns, rows, concFormula, concText);
        }
        else if (stmt.Kind == "Equivalence")
        {
            var equiv = stmt.Equivalence!;
            var lLogic = equiv.Left.ToPointwiseLogic();
            var rLogic = equiv.Right.ToPointwiseLogic();
            var fullLogic = equiv.ToPointwiseLogic();

            columns.Add(new SetTruthTableColumn(equiv.Left.Format(), "lhs"));
            columns.Add(new SetTruthTableColumn(equiv.Right.Format(), "rhs"));
            columns.Add(new SetTruthTableColumn("Równoważność (⇔)", "result"));

            int total = 1 << vars.Count;
            var env = new Dictionary<string, bool>();
            for (int mask = 0; mask < total; mask++)
            {
                var vals = new List<int>(columns.Count);
                for (int j = 0; j < vars.Count; j++)
                {
                    bool bit = ((mask >> (vars.Count - 1 - j)) & 1) == 1;
                    env[vars[j]] = bit;
                    vals.Add(bit ? 1 : 0);
                }
                vals.Add(lLogic.Evaluate(env) ? 1 : 0);
                vals.Add(rLogic.Evaluate(env) ? 1 : 0);
                bool ok = fullLogic.Evaluate(env);
                vals.Add(ok ? 1 : 0);
                rows.Add(new SetTruthTableRow(vals, ok, !ok));
            }

            return new SetTruthTableResult(
                columns,
                rows,
                isTaut ? "Obie relacje mają identyczną tabelę 0–1  ⇒  Równoważność jest TTM" : "Istnieje wiersz z różnymi wartościami relacji  ⇒  Kontrprzykład",
                isTaut
                    ? "Dla każdego możliwego położenia elementu x warunek z lewej strony jest równoważny warunkowi z prawej strony."
                    : "Zaznaczone wiersze pokazują układ, dla którego jedna z relacji zachodzi, a druga nie."
            );
        }
        else // Implication (Zadanie 30)
        {
            var impl = stmt.Implication!;
            var premLogics = impl.Premises.Select(p => p.ToPointwiseLogic()).ToList();
            var concLogic = impl.Conclusion.ToPointwiseLogic();
            var fullLogic = impl.ToPointwiseLogic();

            for (int i = 0; i < impl.Premises.Count; i++)
                columns.Add(new SetTruthTableColumn(impl.Premises[i].Format(), "premise"));
            columns.Add(new SetTruthTableColumn(impl.Conclusion.Format(), "conclusion"));
            columns.Add(new SetTruthTableColumn("Cała implikacja", "result"));

            int total = 1 << vars.Count;
            var env = new Dictionary<string, bool>();
            for (int mask = 0; mask < total; mask++)
            {
                var vals = new List<int>(columns.Count);
                for (int j = 0; j < vars.Count; j++)
                {
                    bool bit = ((mask >> (vars.Count - 1 - j)) & 1) == 1;
                    env[vars[j]] = bit;
                    vals.Add(bit ? 1 : 0);
                }
                foreach (var pl in premLogics) vals.Add(pl.Evaluate(env) ? 1 : 0);
                vals.Add(concLogic.Evaluate(env) ? 1 : 0);
                bool ok = fullLogic.Evaluate(env);
                vals.Add(ok ? 1 : 0);
                rows.Add(new SetTruthTableRow(vals, ok, !ok));
            }

            return new SetTruthTableResult(
                columns,
                rows,
                isTaut ? "Wszystkie wiersze = 1  ⇒  Implikacja jest TTM" : "Istnieje wiersz z wartością 0  ⇒  Kontrprzykład",
                isTaut
                    ? "Dla każdego możliwego położenia elementu x względem zbiorów, jeśli zachodzą założenia, to zachodzi również teza."
                    : "Zaznaczone wiersze spełniają wszystkie założenia, ale obalają tezę."
            );
        }
    }

    private static List<SetExpr> CollectSubSetExprs(SetExpr root)
    {
        var list = new List<SetExpr>();
        var seen = new HashSet<string>();

        void Walk(SetExpr e)
        {
            if (e is SetVar or SetEmpty or SetUniverse) return;
            if (e is SetComplement c) Walk(c.Inner);
            else if (e is SetBinary b)
            {
                Walk(b.Left);
                Walk(b.Right);
            }
            string fmt = e.Format();
            if (seen.Add(fmt)) list.Add(e);
        }

        Walk(root);
        if (list.Count == 0) list.Add(root);
        return list;
    }

    // ==================== METHOD 2: DIAGRAMY VENNA (1, 2, 3, 4 ZBIORY) ====================

    private static VennDiagramResult BuildVennDiagram(ParsedSetStatement stmt, List<string> vars, bool isTaut)
    {
        if (vars.Count == 0 || vars.Count > 4)
        {
            return new VennDiagramResult(
                Supported: false,
                UnsupportedReason: vars.Count == 0
                    ? "Wyrażenie nie zawiera zmiennych zbiorowych (np. A, B, C)."
                    : $"Diagramy Venna obsługują do 4 zbiorów (wykryto {vars.Count}: {string.Join(", ", vars)}).",
                VariableCount: vars.Count,
                Variables: vars,
                LeftLabel: "", RightLabel: "",
                null, null, null, null,
                new(), new(), new(), new(), new(), new(), new(), new(),
                "", new(), new()
            );
        }

        SetExpr leftExpr, rightExpr;
        if (stmt.Kind == "Equality")
        {
            leftExpr = stmt.Equality!.Left;
            rightExpr = stmt.Equality!.Right;
        }
        else if (stmt.Kind == "Subset")
        {
            leftExpr = stmt.Subset!.Left;
            rightExpr = stmt.Subset!.Right;
        }
        else if (stmt.Kind == "Equivalence")
        {
            // Visualize the right-hand relation under the left-hand relation constraint (e.g. A ∩ B = A assuming A ⊂ B)
            var rel = stmt.Equivalence!.Right;
            if (rel is SetEquality eq) { leftExpr = eq.Left; rightExpr = eq.Right; }
            else { var ss = (SetSubset)rel; leftExpr = ss.Left; rightExpr = ss.Right; }
        }
        else // Implication: visualize conclusion's L vs P under the premise constraint!
        {
            if (stmt.Implication!.Conclusion is SetSubset cs)
            {
                leftExpr = cs.Left;
                rightExpr = cs.Right;
            }
            else
            {
                var ce = (SetEquality)stmt.Implication!.Conclusion;
                leftExpr = ce.Left;
                rightExpr = ce.Right;
            }
        }

        var leftLogic = leftExpr.ToMembershipLogic();
        var rightLogic = rightExpr.ToMembershipLogic();

        // Optional sub-expression overlays (for whiteboard hatching mode, e.g. photo 3!)
        SetExpr? lSub1 = leftExpr is SetBinary lb ? lb.Left : null;
        SetExpr? lSub2 = leftExpr is SetBinary lb2 ? lb2.Right : null;
        SetExpr? rSub1 = rightExpr is SetBinary rb ? rb.Left : null;
        SetExpr? rSub2 = rightExpr is SetBinary rb2 ? rb2.Right : null;

        var lSub1Logic = lSub1?.ToMembershipLogic();
        var lSub2Logic = lSub2?.ToMembershipLogic();
        var rSub1Logic = rSub1?.ToMembershipLogic();
        var rSub2Logic = rSub2?.ToMembershipLogic();

        // For implications / equivalences, filter out regions forbidden by premises (e.g. A ⊂ B forbids A \ B!)
        LogicExpr? premiseConstraint = stmt.Kind switch
        {
            "Implication" => stmt.Implication!.Premises.Select(p => p.ToPointwiseLogic()).Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b)),
            "Equivalence" => stmt.Equivalence!.Left.ToPointwiseLogic(),
            _ => null
        };

        var regions = new List<VennRegionData>();
        var leftActive = new List<int>();
        var rightActive = new List<int>();
        var lSub1Masks = new List<int>();
        var lSub2Masks = new List<int>();
        var rSub1Masks = new List<int>();
        var rSub2Masks = new List<int>();
        var diffMasks = new List<int>();

        int total = 1 << vars.Count;
        var env = new Dictionary<string, bool>();

        for (int mask = 0; mask < total; mask++)
        {
            var membership = new Dictionary<string, bool>();
            var labelParts = new List<string>();
            for (int j = 0; j < vars.Count; j++)
            {
                // Bit j corresponds to vars[j] (LSB = A, bit 1 = B, bit 2 = C, bit 3 = D)
                bool inside = ((mask >> j) & 1) == 1;
                env[vars[j]] = inside;
                membership[vars[j]] = inside;
                labelParts.Add(inside ? vars[j] : $"{vars[j]}'");
            }

            bool allowedByPremises = premiseConstraint == null || premiseConstraint.Evaluate(env);
            bool inL = allowedByPremises && leftLogic.Evaluate(env);
            bool inR = allowedByPremises && rightLogic.Evaluate(env);
            bool isDiff = stmt.Kind == "Equality" ? (inL != inR) : (inL && !inR);

            bool inLS1 = allowedByPremises && (lSub1Logic?.Evaluate(env) ?? false);
            bool inLS2 = allowedByPremises && (lSub2Logic?.Evaluate(env) ?? false);
            bool inRS1 = allowedByPremises && (rSub1Logic?.Evaluate(env) ?? false);
            bool inRS2 = allowedByPremises && (rSub2Logic?.Evaluate(env) ?? false);

            if (inL) leftActive.Add(mask);
            if (inR) rightActive.Add(mask);
            if (inLS1) lSub1Masks.Add(mask);
            if (inLS2) lSub2Masks.Add(mask);
            if (inRS1) rSub1Masks.Add(mask);
            if (inRS2) rSub2Masks.Add(mask);
            if (isDiff) diffMasks.Add(mask);

            regions.Add(new VennRegionData(
                Mask: mask,
                Label: string.Join(" ∩ ", labelParts),
                Membership: membership,
                InLeft: inL,
                InRight: inR,
                IsDifference: isDiff,
                InSub1: inLS1,
                InSub2: inLS2
            ));
        }

        string conclusion = stmt.Kind == "Equality"
            ? (isTaut ? "Obszary zakreskowane dla L i P są identyczne ⇒ L = P (TTM)." : $"Obszary L i P różnią się w {diffMasks.Count} regionach (zaznaczonych na czerwono) ⇒ L ≠ P.")
            : (isTaut ? $"Obszar L ({leftExpr.Format()}) w całości zawiera się w obszarze P ({rightExpr.Format()}) ⇒ L ⊂ P (TTM)." : $"Obszar L wystaje poza obszar P w {diffMasks.Count} regionach ⇒ L ⊄ P.");

        var regionLabels = regions.ToDictionary(r => r.Mask, r => r.Label);
        var leftSteps = BuildVennDrawingSteps(leftExpr, vars, premiseConstraint, regionLabels);
        var rightSteps = BuildVennDrawingSteps(rightExpr, vars, premiseConstraint, regionLabels);

        return new VennDiagramResult(
            Supported: true,
            UnsupportedReason: null,
            VariableCount: vars.Count,
            Variables: vars,
            LeftLabel: leftExpr.Format(),
            RightLabel: rightExpr.Format(),
            LeftSub1Label: lSub1?.Format(),
            LeftSub2Label: lSub2?.Format(),
            RightSub1Label: rSub1?.Format(),
            RightSub2Label: rSub2?.Format(),
            Regions: regions,
            LeftActiveMasks: leftActive,
            RightActiveMasks: rightActive,
            LeftSub1Masks: lSub1Masks,
            LeftSub2Masks: lSub2Masks,
            RightSub1Masks: rSub1Masks,
            RightSub2Masks: rSub2Masks,
            DifferenceMasks: diffMasks,
            ConclusionText: conclusion,
            LeftSteps: leftSteps,
            RightSteps: rightSteps
        );
    }

    private static List<VennDrawingStep> BuildVennDrawingSteps(
        SetExpr root,
        List<string> vars,
        LogicExpr? premiseConstraint,
        Dictionary<int, string> regionLabels)
    {
        var nodes = new List<SetExpr>();
        var seen = new HashSet<string>();

        void Collect(SetExpr e)
        {
            if (e is SetComplement c)
            {
                if (c.Inner is not (SetVar or SetEmpty or SetUniverse))
                    Collect(c.Inner);
            }
            else if (e is SetBinary b)
            {
                if (b.Left is not (SetVar or SetEmpty or SetUniverse))
                    Collect(b.Left);
                if (b.Right is not (SetVar or SetEmpty or SetUniverse))
                    Collect(b.Right);
            }

            string fmt = e.Format();
            if (seen.Add(fmt)) nodes.Add(e);
        }

        Collect(root);

        var steps = new List<VennDrawingStep>();
        int total = 1 << vars.Count;
        var env = new Dictionary<string, bool>();

        for (int idx = 0; idx < nodes.Count; idx++)
        {
            var node = nodes[idx];
            var logic = node.ToMembershipLogic();
            var masks = new List<int>();
            var names = new List<string>();

            for (int mask = 0; mask < total; mask++)
            {
                for (int j = 0; j < vars.Count; j++)
                    env[vars[j]] = ((mask >> j) & 1) == 1;

                bool allowed = premiseConstraint == null || premiseConstraint.Evaluate(env);
                if (allowed && logic.Evaluate(env))
                {
                    masks.Add(mask);
                    names.Add(mask == 0 ? $"tło ({regionLabels[mask]})" : regionLabels[mask]);
                }
            }

            var (title, explanation) = DescribeVennStep(node, masks.Count, total);
            steps.Add(new VennDrawingStep(
                StepNumber: idx + 1,
                Expression: node.Format(),
                ActionTitle: title,
                Explanation: explanation,
                ActiveMasks: masks,
                RegionNames: names
            ));
        }

        return steps;
    }

    private static (string Title, string Explanation) DescribeVennStep(SetExpr expr, int activeCount, int totalCount)
    {
        return expr switch
        {
            SetVar v => (
                $"Zaznaczamy zbiór {v.Name}",
                $"Zamaluj całe wnętrze figury {v.Name} (wszystkie {activeCount} z {totalCount} regionów leżących wewnątrz {v.Name})."
            ),
            SetEmpty => (
                "Zbiór pusty ∅",
                "Zbiór pusty nie zawiera żadnych elementów — nic nie zamalowujemy (0 regionów)."
            ),
            SetUniverse => (
                "Cała przestrzeń (uniwersum U)",
                $"Zbiór U obejmuje cały prostokąt wraz ze wszystkimi zbiorami (wszystkie {activeCount} regionów)."
            ),
            SetComplement c => (
                $"Dopełnienie {c.Format()} — odwracamy obszar {c.Inner.Format()}",
                $"Zamaluj WSZYSTKO, co leży POZA obszarem {c.Inner.Format()} (łącznie z tłem prostokąta U). Zaznaczone zostaje {activeCount} z {totalCount} regionów."
            ),
            SetBinary { Op: SetBinaryOp.Union } b => (
                $"Suma ({b.Left.Format()} ∪ {b.Right.Format()}) — łączymy oba obszary",
                $"Zaznacz wszystko, co należy do {b.Left.Format()} LUB do {b.Right.Format()} (lub do obu naraz). Na kartce: zostawiasz wszystko, co zostało zakreskowane przynajmniej raz ({activeCount} z {totalCount} regionów)."
            ),
            SetBinary { Op: SetBinaryOp.Intersection } b => (
                $"Iloczyn ({b.Left.Format()} ∩ {b.Right.Format()}) — bierzemy część wspólną",
                $"Zostaw WYŁĄCZNIE te kawałki, które należą JEDNOCZEŚNIE do {b.Left.Format()} oraz do {b.Right.Format()}. Na kartce: zostawiasz tylko miejsca, gdzie kreski się krzyżują ({activeCount} z {totalCount} regionów)."
            ),
            SetBinary { Op: SetBinaryOp.Difference } b => (
                $"Różnica ({b.Left.Format()} \\ {b.Right.Format()}) — odejmujemy {b.Right.Format()}",
                $"Zacznij od całego obszaru {b.Left.Format()}, a następnie WYMAŻ (odrzuć) każdą jego część, która wchodzi w {b.Right.Format()}. Zostaje {activeCount} z {totalCount} regionów."
            ),
            SetBinary { Op: SetBinaryOp.SymDifference } b => (
                $"XOR ({b.Left.Format()} ⊕ {b.Right.Format()}) — suma bez części wspólnej",
                $"Połącz obszary {b.Left.Format()} i {b.Right.Format()}, a potem WYMAŻ ich część wspólną (zostają tylko części należące do dokładnie jednego z nich — {activeCount} z {totalCount} regionów)."
            ),
            _ => ($"Zaznaczamy {expr.Format()}", $"Aktywnych regionów: {activeCount} z {totalCount}.")
        };
    }

    private static LogicExpr LowercaseVars(LogicExpr e) => e switch
    {
        LogicVar v => new LogicVar(v.Name.ToLowerInvariant()),
        LogicConst => e,
        LogicNot n => new LogicNot(LowercaseVars(n.Inner)),
        LogicBinary b => new LogicBinary(b.Op, LowercaseVars(b.Left), LowercaseVars(b.Right)),
        _ => e
    };

    // ==================== CONCRETE COUNTEREXAMPLE BUILDER ====================

    private static SetCounterexample BuildCounterexample(ParsedSetStatement stmt, List<string> vars, Dictionary<string, bool> assignment)
    {
        // Construct concrete finite sets on universe U = {1}
        var sets = new Dictionary<string, string>();
        var inDesc = new List<string>();
        foreach (var v in vars)
        {
            bool member = assignment.TryGetValue(v, out var b) && b;
            sets[v] = member ? "{1}" : "∅";
            inDesc.Add(member ? $"1 ∈ {v}" : $"1 ∉ {v}");
        }

        string lEval = "", rEval = "";
        if (stmt.Kind == "Equality")
        {
            lEval = stmt.Equality!.Left.ToMembershipLogic().Evaluate(assignment) ? "{1}" : "∅";
            rEval = stmt.Equality!.Right.ToMembershipLogic().Evaluate(assignment) ? "{1}" : "∅";
        }
        else if (stmt.Kind == "Subset")
        {
            lEval = stmt.Subset!.Left.ToMembershipLogic().Evaluate(assignment) ? "{1}" : "∅";
            rEval = stmt.Subset!.Right.ToMembershipLogic().Evaluate(assignment) ? "{1}" : "∅";
        }
        else
        {
            lEval = "Założenia = PRAWDA";
            rEval = "Teza = FAŁSZ";
        }

        return new SetCounterexample(
            UniverseDescription: "U = {1}",
            ConcreteSets: sets,
            LeftEvaluated: lEval,
            RightEvaluated: rEval,
            ElementExplanation: $"Dla x = 1 przy założeniu ({string.Join(", ", inDesc)}): L = {lEval}, natomiast P = {rEval}."
        );
    }
}
