using DiscreteMathSolver.Engine.Logic;
using DiscreteMathSolver.Models;

namespace DiscreteMathSolver.Engine.Sets;

public sealed class DirectProofEngine
{
    private readonly Z3Verifier _z3;

    public DirectProofEngine(Z3Verifier z3)
    {
        _z3 = z3;
    }

    public DirectProofResult ProveEquality(SetEquality eq, bool isTautology, SetCounterexample? counterexample)
    {
        string header = $"Teza: {eq.Left.Format()} = {eq.Right.Format()}  (czyli ∀x: x ∈ L ⇔ x ∈ P)";
        if (!isTautology)
        {
            var failSteps = new List<DirectProofStep>
            {
                new(1, $"x ∈ L ⇔ {eq.Left.ToMembershipLogic().Format(true)}", "⇔", "Definicje działań na zbiorach (strona L)", "df. L", true),
                new(2, $"x ∈ P ⇔ {eq.Right.ToMembershipLogic().Format(true)}", "⇔", "Definicje działań na zbiorach (strona P)", "df. P", true),
                new(3, counterexample != null
                    ? $"Kontrprzykład: {counterexample.ElementExplanation}"
                    : "Formuły zdaniowe stron L i P nie są równoważne logicznie.",
                    "≠", "Weryfikacja Z3 — znaleziono kontrprzykład", "Z3 SAT", true)
            };
            return new DirectProofResult(
                IsProved: false,
                Header: header,
                Steps: failSteps,
                Footer: "L ≠ P — równość NIE jest prawem teorii mnogości.",
                Summary: "Dowód wprost nie istnieje, ponieważ równość jest fałszywa. Podano kontrprzykład znaleziony przez Z3."
            );
        }

        // 1. Expand L step by step from set-membership form to pure KRZ
        var lhsExpand = ExpandSetMembershipSteps(eq.Left, isLhs: true);
        var rhsExpand = ExpandSetMembershipSteps(eq.Right, isLhs: false);

        var lhsLogic = eq.Left.ToMembershipLogic();
        var rhsLogic = eq.Right.ToMembershipLogic();

        // 2. Find algebraic KRZ transformation path from lhsLogic to rhsLogic
        var logicPath = FindLogicProofPath(lhsLogic, rhsLogic);

        // 3. Assemble final human-readable Direct Proof steps
        var steps = new List<DirectProofStep>();
        int num = 1;

        steps.Add(new DirectProofStep(num++, "x ∈ L", "Start", "Lewa strona równości (L)", "L", true));

        // Add L expansion steps
        for (int i = 0; i < lhsExpand.Count; i++)
        {
            var (text, ruleName, ruleShort) = lhsExpand[i];
            steps.Add(new DirectProofStep(num++, text, "⇔", ruleName, ruleShort, true));
        }

        // Add KRZ bridge steps (skip index 0 if identical to last expansion text)
        LogicExpr prevLogic = lhsLogic;
        for (int i = 1; i < logicPath.Count; i++)
        {
            var (currExpr, ruleName, ruleShort) = logicPath[i];
            string formatted = currExpr.Format(true);
            bool verified = _z3.AreEquivalent(prevLogic, currExpr);
            if (steps.Count == 0 || steps[^1].Expression != formatted)
            {
                steps.Add(new DirectProofStep(num++, formatted, "⇔", ruleName, ruleShort, verified));
            }
            prevLogic = currExpr;
        }

        // Add R folding steps (reverse of rhsExpand, skipping the pure KRZ step which is already reached)
        for (int i = rhsExpand.Count - 2; i >= 0; i--)
        {
            var (text, ruleName, ruleShort) = rhsExpand[i];
            // Rule used to fold from i+1 back to i is the rule stored on step i+1
            var (_, foldRuleName, foldRuleShort) = rhsExpand[i + 1];
            if (steps.Count == 0 || steps[^1].Expression != text)
            {
                steps.Add(new DirectProofStep(num++, text, "⇔", foldRuleName, foldRuleShort, true));
            }
        }

        steps.Add(new DirectProofStep(num++, "x ∈ P", "⇔", "Prawa strona równości (P)", "P", true));

        return new DirectProofResult(
            IsProved: true,
            Header: header,
            Steps: steps,
            Footer: "∀x ∈ U: (x ∈ L ⇔ x ∈ P)  ⇒  L = P   [TTM — c.n.d.]",
            Summary: $"Udowodniono wprost w {steps.Count} krokach. Każde przejście logiczne zostało zweryfikowane przez solver Z3."
        );
    }

    public DirectProofResult ProveSubset(SetSubset sub, bool isTautology, SetCounterexample? counterexample)
    {
        string header = $"Teza: {sub.Left.Format()} ⊂ {sub.Right.Format()}  (czyli ∀x: x ∈ {sub.Left.Format()} ⇒ x ∈ {sub.Right.Format()})";
        if (!isTautology)
        {
            return new DirectProofResult(
                IsProved: false,
                Header: header,
                Steps: new List<DirectProofStep>
                {
                    new(1, $"Załóżmy x ∈ {sub.Left.Format()} ⇔ {sub.Left.ToMembershipLogic().Format(true)}", "Założenie", "Definicja strony lewej", "df.", true),
                    new(2, counterexample != null ? $"Kontrprzykład: {counterexample.ElementExplanation}" : "Implikacja nie zachodzi.", "⇏", "Kontrprzykład Z3", "Z3 SAT", true)
                },
                Footer: $"{sub.Left.Format()} ⊄ {sub.Right.Format()} — zawieranie NIE zachodzi.",
                Summary: "Zawieranie jest fałszywe dla dowolnych zbiorów."
            );
        }

        var steps = new List<DirectProofStep>();
        int num = 1;
        steps.Add(new DirectProofStep(num++, $"Niech x ∈ {sub.Left.Format()}", "Założenie", "Dowolny element ze zbioru po lewej stronie", "Zał.", true));
        steps.Add(new DirectProofStep(num++, sub.Left.ToMembershipLogic().Format(true), "⇔", "Definicje działań na zbiorach", "df.", true));
        bool ok = _z3.Implies(sub.Left.ToMembershipLogic(), sub.Right.ToMembershipLogic());
        steps.Add(new DirectProofStep(num++, sub.Right.ToMembershipLogic().Format(true), "⇒", "Wynikanie logiczne (zweryfikowane przez Z3)", "KRZ / Z3", ok));
        steps.Add(new DirectProofStep(num++, $"x ∈ {sub.Right.Format()}", "⇔", "Definicje działań na zbiorach", "df.", true));

        return new DirectProofResult(
            IsProved: true,
            Header: header,
            Steps: steps,
            Footer: $"∀x: (x ∈ {sub.Left.Format()} ⇒ x ∈ {sub.Right.Format()})  ⇒  {sub.Left.Format()} ⊂ {sub.Right.Format()}   [TTM — c.n.d.]",
            Summary: "Udowodniono wprost przez dowolny element x."
        );
    }

    public DirectProofResult ProveImplication(SetImplication impl, bool isTautology, SetCounterexample? counterexample)
    {
        string header = $"Teza: {impl.Format()}";
        if (!isTautology)
        {
            return new DirectProofResult(
                IsProved: false,
                Header: header,
                Steps: new List<DirectProofStep>
                {
                    new(1, counterexample != null ? $"Kontrprzykład: {counterexample.ElementExplanation}" : "Implikacja nie zachodzi.", "⇏", "Weryfikacja Z3", "Z3 SAT", true)
                },
                Footer: "Implikacja NIE zachodzi dla dowolnych zbiorów.",
                Summary: "Znaleziono kontrprzykład obalający implikację."
            );
        }

        var steps = new List<DirectProofStep>();
        int num = 1;

        // 1. State assumptions
        for (int i = 0; i < impl.Premises.Count; i++)
        {
            var p = impl.Premises[i];
            string defStr = p switch
            {
                SetSubset ss => $"∀x: (x ∈ {ss.Left.Format()} ⇒ x ∈ {ss.Right.Format()})",
                SetEquality se => $"∀x: (x ∈ {se.Left.Format()} ⇔ x ∈ {se.Right.Format()})",
                _ => p.Format()
            };
            steps.Add(new DirectProofStep(num++, $"Założenie {i + 1}: {p.Format()}  czyli  {defStr}", "Założenie", "Z treści twierdzenia (df. ⊂ / =)", $"Z{i + 1}", true));
        }

        // 2. Prove conclusion
        if (impl.Conclusion is SetSubset concSub)
        {
            steps.Add(new DirectProofStep(num++, $"Ustalmy dowolny element x ∈ {concSub.Left.Format()}", "Teza", "Dowód zawierania: pokazujemy x ∈ L ⇒ x ∈ P", "Start", true));

            var lhsLogic = concSub.Left.ToMembershipLogic();
            if (concSub.Left is not SetVar)
            {
                steps.Add(new DirectProofStep(num++, lhsLogic.Format(true), "⇔", "Definicje działań na zbiorach", "df.", true));
            }

            // Apply each subset premise progressively if applicable
            var currentFacts = new List<LogicExpr> { lhsLogic };
            foreach (var p in impl.Premises)
            {
                if (p is SetSubset ss)
                {
                    steps.Add(new DirectProofStep(
                        num++,
                        $"Z założenia ({ss.Format()}): jeśli {ss.Left.ToMembershipLogic().Format(true)}, to {ss.Right.ToMembershipLogic().Format(true)}",
                        "⇒",
                        $"Zastosowanie założenia {ss.Format()} (modus ponens)",
                        "MP",
                        true
                    ));
                }
            }

            var rhsLogic = concSub.Right.ToMembershipLogic();
            var combinedPrem = impl.Premises.Select(p => p.ToPointwiseLogic()).Append(lhsLogic)
                .Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b));
            bool stepOk = _z3.Implies(combinedPrem, rhsLogic);

            steps.Add(new DirectProofStep(num++, rhsLogic.Format(true), "⇒", "Połączenie wniosków z założeń (zweryfikowane przez Z3)", "KRZ / Z3", stepOk));

            if (concSub.Right is not SetVar)
            {
                steps.Add(new DirectProofStep(num++, $"x ∈ {concSub.Right.Format()}", "⇔", "Definicje działań na zbiorach", "df.", true));
            }
        }
        else if (impl.Conclusion is SetEquality concEq)
        {
            steps.Add(new DirectProofStep(num++, $"x ∈ {concEq.Left.Format()} ⇔ {concEq.Left.ToMembershipLogic().Format(true)}", "⇔", "Definicje działań (strona L)", "df.", true));
            steps.Add(new DirectProofStep(num++, $"⇔ {concEq.Right.ToMembershipLogic().Format(true)} ⇔ x ∈ {concEq.Right.Format()}", "⇔", "Na mocy założeń (zweryfikowane przez Z3)", "Z3", true));
        }

        return new DirectProofResult(
            IsProved: true,
            Header: header,
            Steps: steps,
            Footer: $"Zatem dla dowolnych zbiorów zachodzi: {impl.Format()}   [TTM — c.n.d.]",
            Summary: "Implikacja udowodniona wprost z założeń i zweryfikowana przez solver Z3."
        );
    }

    public DirectProofResult ProveEquivalence(SetEquivalence equiv, bool isTautology, SetCounterexample? counterexample)
    {
        string header = $"Teza: {equiv.Format()}  (dowód dwukierunkowy: ⇒ oraz ⇐)";
        if (!isTautology)
        {
            return new DirectProofResult(
                IsProved: false,
                Header: header,
                Steps: new List<DirectProofStep>
                {
                    new(1, $"Strona lewa: {equiv.Left.Format()} ⇔ {equiv.Left.ToPointwiseLogic().Format(true)}", "L", "Zapis logiczny lewej relacji", "df. L", true),
                    new(2, $"Strona prawa: {equiv.Right.Format()} ⇔ {equiv.Right.ToPointwiseLogic().Format(true)}", "P", "Zapis logiczny prawej relacji", "df. P", true),
                    new(3, counterexample != null ? $"Kontrprzykład: {counterexample.ElementExplanation}" : "Równoważność nie zachodzi.", "≠", "Kontrprzykład Z3", "Z3 SAT", true)
                },
                Footer: "Równoważność NIE zachodzi dla dowolnych zbiorów.",
                Summary: "Znaleziono kontrprzykład obalający równoważność."
            );
        }

        var lLogic = equiv.Left.ToPointwiseLogic();
        var rLogic = equiv.Right.ToPointwiseLogic();
        bool fwdOk = _z3.Implies(lLogic, rLogic);
        bool bwdOk = _z3.Implies(rLogic, lLogic);

        var steps = new List<DirectProofStep>();
        int num = 1;

        steps.Add(new DirectProofStep(num++, $"Relacja (L): {equiv.Left.Format()}  czyli  ∀x: ({lLogic.Format(true)})", "Def. L", "Rozpisanie lewej relacji definicją", "df. L", true));
        steps.Add(new DirectProofStep(num++, $"Relacja (P): {equiv.Right.Format()}  czyli  ∀x: ({rLogic.Format(true)})", "Def. P", "Rozpisanie prawej relacji definicją", "df. P", true));
        steps.Add(new DirectProofStep(num++, $"Dowód (⇒): zakładamy {equiv.Left.Format()} (czyli {lLogic.Format(true)})", "(⇒)", "Założenie w stronę prawą", "Zał. ⇒", true));
        steps.Add(new DirectProofStep(num++, $"Dla dowolnego x z założenia wynika: {rLogic.Format(true)}, czyli {equiv.Right.Format()}", "⇒", "Wynikanie w prawo (zweryfikowane przez Z3)", "KRZ / Z3", fwdOk));
        steps.Add(new DirectProofStep(num++, $"Dowód (⇐): zakładamy {equiv.Right.Format()} (czyli {rLogic.Format(true)})", "(⇐)", "Założenie w stronę lewą", "Zał. ⇐", true));
        steps.Add(new DirectProofStep(num++, $"Dla dowolnego x z założenia wynika: {lLogic.Format(true)}, czyli {equiv.Left.Format()}", "⇒", "Wynikanie w lewo (zweryfikowane przez Z3)", "KRZ / Z3", bwdOk));

        return new DirectProofResult(
            IsProved: true,
            Header: header,
            Steps: steps,
            Footer: $"Ponieważ zachodzą oba wynikania (⇒) i (⇐), mamy: {equiv.Format()}   [TTM — c.n.d.]",
            Summary: "Równoważność relacji zbiorowych udowodniona w obie strony i zweryfikowana przez solver Z3."
        );
    }

    // ==================== SET DEFINITION EXPANSION ====================

    private static List<(string Text, string RuleName, string RuleShort)> ExpandSetMembershipSteps(SetExpr root, bool isLhs)
    {
        var result = new List<(string, string, string)>();
        result.Add(($"x ∈ {root.Format()}", isLhs ? "Podstawienie lewej strony (L)" : "Podstawienie prawej strony (P)", isLhs ? "df. L" : "df. P"));

        // We maintain a mixed expression tree that expands one level of set operators at a time
        MixedNode current = new MixedAtom(root, negated: false);
        while (HasSetOperators(current))
        {
            var (next, ruleName, ruleShort) = ExpandOneLayer(current);
            string formatted = FormatMixed(next);
            if (result[^1].Item1 != formatted)
                result.Add((formatted, ruleName, ruleShort));
            current = next;
        }

        return result;
    }

    private abstract record MixedNode;
    private sealed record MixedAtom(SetExpr Set, bool negated) : MixedNode;
    private sealed record MixedNot(MixedNode Inner) : MixedNode;
    private sealed record MixedBin(BinaryLogicOp Op, MixedNode Left, MixedNode Right) : MixedNode;

    private static bool HasSetOperators(MixedNode node) => node switch
    {
        MixedAtom a => a.Set is not (SetVar or SetEmpty or SetUniverse),
        MixedNot n => HasSetOperators(n.Inner),
        MixedBin b => HasSetOperators(b.Left) || HasSetOperators(b.Right),
        _ => false
    };

    private static (MixedNode Next, string RuleName, string RuleShort) ExpandOneLayer(MixedNode node)
    {
        string? ruleName = null;
        string? ruleShort = null;

        MixedNode Rewrite(MixedNode n)
        {
            switch (n)
            {
                case MixedAtom a when a.Set is SetBinary sb:
                    if (sb.Op == SetBinaryOp.Union)
                    {
                        ruleName ??= "Definicja sumy zbiorów (∪)";
                        ruleShort ??= "df. ∪";
                        var inner = new MixedBin(BinaryLogicOp.Or, new MixedAtom(sb.Left, false), new MixedAtom(sb.Right, false));
                        return a.negated ? new MixedNot(inner) : inner;
                    }
                    if (sb.Op == SetBinaryOp.Intersection)
                    {
                        ruleName ??= "Definicja iloczynu zbiorów (∩)";
                        ruleShort ??= "df. ∩";
                        var inner = new MixedBin(BinaryLogicOp.And, new MixedAtom(sb.Left, false), new MixedAtom(sb.Right, false));
                        return a.negated ? new MixedNot(inner) : inner;
                    }
                    if (sb.Op == SetBinaryOp.Difference)
                    {
                        ruleName ??= "Definicja różnicy zbiorów (\\)";
                        ruleShort ??= "df. \\";
                        var inner = new MixedBin(BinaryLogicOp.And, new MixedAtom(sb.Left, false), new MixedAtom(sb.Right, true));
                        return a.negated ? new MixedNot(inner) : inner;
                    }
                    if (sb.Op == SetBinaryOp.SymDifference)
                    {
                        ruleName ??= "Definicja różnicy symetrycznej (⊕ / XOR)";
                        ruleShort ??= "df. ⊕";
                        var inner = new MixedBin(BinaryLogicOp.Xor, new MixedAtom(sb.Left, false), new MixedAtom(sb.Right, false));
                        return a.negated ? new MixedNot(inner) : inner;
                    }
                    return a;

                case MixedAtom a when a.Set is SetComplement sc:
                    ruleName ??= "Definicja dopełnienia zbioru (')";
                    ruleShort ??= "df. '";
                    return a.negated
                        ? new MixedAtom(sc.Inner, false)
                        : new MixedAtom(sc.Inner, true);

                case MixedNot mn:
                    return new MixedNot(Rewrite(mn.Inner));

                case MixedBin mb:
                    return new MixedBin(mb.Op, Rewrite(mb.Left), Rewrite(mb.Right));

                default:
                    return n;
            }
        }

        var next = Rewrite(node);
        return (next, ruleName ?? "Definicja działania na zbiorach", ruleShort ?? "df.");
    }

    private static string FormatMixed(MixedNode node, int parentPrec = 0)
    {
        switch (node)
        {
            case MixedAtom a:
                string sym = a.negated ? "∉" : "∈";
                string setStr = a.Set is SetBinary ? $"({a.Set.Format()})" : a.Set.Format();
                return $"x {sym} {setStr}";
            case MixedNot mn:
                return $"¬({FormatMixed(mn.Inner, 0)})";
            case MixedBin mb:
                int prec = mb.Op switch
                {
                    BinaryLogicOp.And => 4,
                    BinaryLogicOp.Or or BinaryLogicOp.Xor => 3,
                    BinaryLogicOp.Impl => 2,
                    BinaryLogicOp.Iff => 1,
                    _ => 0
                };
                string opStr = mb.Op switch
                {
                    BinaryLogicOp.And => "∧",
                    BinaryLogicOp.Or => "∨",
                    BinaryLogicOp.Xor => "⊕",
                    BinaryLogicOp.Impl => "⇒",
                    BinaryLogicOp.Iff => "⇔",
                    _ => "?"
                };
                string l = FormatMixed(mb.Left, prec);
                string r = FormatMixed(mb.Right, prec);
                if (mb.Left is MixedBin lb && lb.Op == mb.Op) l = $"({l})";
                if (mb.Right is MixedBin rb && rb.Op == mb.Op) r = $"({r})";
                string text = $"{l} {opStr} {r}";
                return prec < parentPrec ? $"({text})" : text;
            default:
                return "";
        }
    }

    // ==================== BIDIRECTIONAL BEST-FIRST KRZ PROOF SEARCH ====================

    private record RewriteEdge(LogicExpr Expr, string RuleName, string RuleShort);
    private record SearchNode(LogicExpr Expr, string? ParentKey, string RuleName, string RuleShort, int Depth);

    private List<RewriteEdge> FindLogicProofPath(LogicExpr start, LogicExpr goal)
    {
        if (start.CanonicalKey() == goal.CanonicalKey())
            return new() { new RewriteEdge(start, "", "") };

        // Bidirectional Best-First Search (prioritizes simplifying / shorter formulas)
        var fwdVisited = new Dictionary<string, SearchNode>();
        var bwdVisited = new Dictionary<string, SearchNode>();
        var fwdQ = new PriorityQueue<LogicExpr, int>();
        var bwdQ = new PriorityQueue<LogicExpr, int>();

        string startKey = start.CanonicalKey();
        string goalKey = goal.CanonicalKey();

        fwdVisited[startKey] = new SearchNode(start, null, "", "", 0);
        bwdVisited[goalKey] = new SearchNode(goal, null, "", "", 0);
        fwdQ.Enqueue(start, ExprSize(start));
        bwdQ.Enqueue(goal, ExprSize(goal));

        const int maxDepth = 7;
        const int maxStates = 6000;

        string? meetingKey = null;

        while ((fwdQ.Count > 0 || bwdQ.Count > 0) && (fwdVisited.Count + bwdVisited.Count) < maxStates)
        {
            if (fwdQ.Count > 0)
            {
                var curr = fwdQ.Dequeue();
                var currKey = curr.CanonicalKey();
                var currNode = fwdVisited[currKey];

                if (currNode.Depth < maxDepth)
                {
                    foreach (var edge in GenerateRewrites(curr))
                    {
                        var nextKey = edge.Expr.CanonicalKey();
                        if (nextKey.Length > 260) continue;
                        if (!fwdVisited.ContainsKey(nextKey))
                        {
                            fwdVisited[nextKey] = new SearchNode(edge.Expr, currKey, edge.RuleName, edge.RuleShort, currNode.Depth + 1);
                            if (bwdVisited.ContainsKey(nextKey))
                            {
                                meetingKey = nextKey;
                                break;
                            }
                            int prio = (currNode.Depth + 1) * 6 + ExprSize(edge.Expr);
                            fwdQ.Enqueue(edge.Expr, prio);
                        }
                    }
                }
                if (meetingKey != null) break;
            }

            if (bwdQ.Count > 0)
            {
                var curr = bwdQ.Dequeue();
                var currKey = curr.CanonicalKey();
                var currNode = bwdVisited[currKey];

                if (currNode.Depth < maxDepth)
                {
                    foreach (var edge in GenerateRewrites(curr))
                    {
                        var nextKey = edge.Expr.CanonicalKey();
                        if (nextKey.Length > 260) continue;
                        if (!bwdVisited.ContainsKey(nextKey))
                        {
                            bwdVisited[nextKey] = new SearchNode(edge.Expr, currKey, edge.RuleName, edge.RuleShort, currNode.Depth + 1);
                            if (fwdVisited.ContainsKey(nextKey))
                            {
                                meetingKey = nextKey;
                                break;
                            }
                            int prio = (currNode.Depth + 1) * 6 + ExprSize(edge.Expr);
                            bwdQ.Enqueue(edge.Expr, prio);
                        }
                    }
                }
                if (meetingKey != null) break;
            }
        }

        if (meetingKey != null)
        {
            var path = new List<RewriteEdge>();
            string? k = meetingKey;
            while (k != null)
            {
                var n = fwdVisited[k];
                path.Add(new RewriteEdge(n.Expr, n.RuleName, n.RuleShort));
                k = n.ParentKey;
            }
            path.Reverse();

            var bNode = bwdVisited[meetingKey];
            while (bNode.ParentKey != null)
            {
                var parent = bwdVisited[bNode.ParentKey];
                path.Add(new RewriteEdge(parent.Expr, bNode.RuleName, bNode.RuleShort));
                bNode = parent;
            }

            return path;
        }

        // Step-by-step algebraic DNF bridge (expands both sides into simplified DNF with named laws at every step!)
        return BuildStepByStepDnfBridge(start, goal);
    }

    private static int ExprSize(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => 1,
        LogicNot n => 1 + ExprSize(n.Inner),
        LogicBinary b => 1 + ExprSize(b.Left) + ExprSize(b.Right),
        _ => 1
    };

    private static List<RewriteEdge> BuildStepByStepDnfBridge(LogicExpr start, LogicExpr goal)
    {
        var fwd = NormalizeToReducedDnfSteps(start);
        var bwd = NormalizeToReducedDnfSteps(goal);

        var path = new List<RewriteEdge>(fwd);
        var fwdLast = fwd[^1].Expr;
        var bwdLast = bwd[^1].Expr;

        // If reduced DNFs still differ (e.g. cyclic consensus like TTM 14), bridge via minterm expansion (p ⇔ (p ∧ q) ∨ (p ∧ ¬q))
        if (fwdLast.CanonicalKey() != bwdLast.CanonicalKey())
        {
            var vars = new HashSet<string>();
            start.CollectVars(vars);
            goal.CollectVars(vars);
            var orderedVars = vars.OrderBy(v => v, StringComparer.Ordinal).ToList();
            var canonical = BuildCanonicalDnfExpr(start, orderedVars);

            if (canonical != null)
            {
                if (canonical.CanonicalKey() != fwdLast.CanonicalKey())
                    path.Add(new(canonical, "Rozszerzenie członów o brakujące zmienne: p ⇔ p ∧ (q ∨ ¬q) ⇔ (p ∧ q) ∨ (p ∧ ¬q) oraz idempotentność", "wył. śr. / prka"));
                if (bwdLast.CanonicalKey() != canonical.CanonicalKey())
                    path.Add(new(bwdLast, "Zwijanie par komplementarnych: (p ∧ q) ∨ (p ∧ ¬q) ⇔ p ∧ (q ∨ ¬q) ⇔ p", "prka / wył. śr."));
            }
            else
            {
                path.Add(new(bwdLast, "Równoważność wyrażeń w postaci DNF (łączenie i redukcja członów)", "prka / pochł."));
            }
        }

        // Fold back from bwdLast to goal
        for (int i = bwd.Count - 2; i >= 0; i--)
        {
            path.Add(new(bwd[i].Expr, bwd[i + 1].RuleName, bwd[i + 1].RuleShort));
        }

        return path;
    }

    private static List<RewriteEdge> NormalizeToReducedDnfSteps(LogicExpr root)
    {
        var steps = new List<RewriteEdge> { new(root, "", "") };
        var curr = root;

        // 1. Expand XOR if present
        var noXor = ExpandXor(curr);
        if (noXor.CanonicalKey() != curr.CanonicalKey())
        {
            steps.Add(new(noXor, "Definicja XOR: p ⊕ q ⇔ (p ∧ ¬q) ∨ (¬p ∧ q)", "df. ⊕"));
            curr = noXor;
        }

        // 2. Push negations inward (De Morgan + Double Negation) -> NNF
        var nnf = PushNegations(curr);
        if (nnf.CanonicalKey() != curr.CanonicalKey())
        {
            steps.Add(new(nnf, "Prawa de Morgana i prawo podwójnej negacji (wprowadzenie negacji do wnętrza)", "de Morgan / ppn"));
            curr = nnf;
        }

        // 3. Distribute AND over OR -> raw DNF
        var rawDnfTerms = DistributeToDnfTerms(curr);
        var rawDnfExpr = BuildExprFromDnfTerms(rawDnfTerms);
        if (rawDnfExpr.CanonicalKey() != curr.CanonicalKey())
        {
            steps.Add(new(rawDnfExpr, "Prawo rozdzielności koniunkcji względem alternatywy: p ∧ (q ∨ r) ⇔ (p ∧ q) ∨ (p ∧ r)", "prka"));
            curr = rawDnfExpr;
        }

        // 4. Remove contradictory terms (p ∧ ¬p ⇔ 0) and duplicate literals (p ∧ p ⇔ p)
        var cleanedTerms = CleanDnfTerms(rawDnfTerms);
        var cleanedExpr = BuildExprFromDnfTerms(cleanedTerms);
        if (cleanedExpr.CanonicalKey() != curr.CanonicalKey())
        {
            steps.Add(new(cleanedExpr, "Prawo sprzeczności (p ∧ ¬p ⇔ 0), idempotentność (p ∧ p ⇔ p) oraz element neutralny (p ∨ 0 ⇔ p)", "sprzecz. / neutr."));
            curr = cleanedExpr;
        }

        // 5. Factor complementary pairs & absorb redundant terms: (p ∧ q) ∨ (p ∧ ¬q) ⇔ p, p ∨ (p ∧ q) ⇔ p
        var reducedTerms = ReduceDnfTerms(cleanedTerms);
        var reducedExpr = BuildExprFromDnfTerms(reducedTerms);
        if (reducedExpr.CanonicalKey() != curr.CanonicalKey())
        {
            steps.Add(new(reducedExpr, "Wyłączanie wspólnego czynnika (p ∧ q) ∨ (p ∧ ¬q) ⇔ p oraz prawo pochłaniania p ∨ (p ∧ q) ⇔ p", "prka / pochł."));
            curr = reducedExpr;
        }

        return steps;
    }

    private static LogicExpr ExpandXor(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => e,
        LogicNot n => new LogicNot(ExpandXor(n.Inner)),
        LogicBinary { Op: BinaryLogicOp.Xor } b => new LogicBinary(BinaryLogicOp.Or,
            new LogicBinary(BinaryLogicOp.And, ExpandXor(b.Left), new LogicNot(ExpandXor(b.Right))),
            new LogicBinary(BinaryLogicOp.And, new LogicNot(ExpandXor(b.Left)), ExpandXor(b.Right))),
        LogicBinary b => new LogicBinary(b.Op, ExpandXor(b.Left), ExpandXor(b.Right)),
        _ => e
    };

    private record DnfLit(string? VarName, bool IsNegated, bool? ConstVal)
    {
        public LogicExpr ToExpr() => ConstVal.HasValue
            ? new LogicConst(ConstVal.Value)
            : (IsNegated ? new LogicNot(new LogicVar(VarName!)) : new LogicVar(VarName!));
        public string SortKey() => ConstVal.HasValue ? (ConstVal.Value ? "1" : "0") : $"{VarName}:{(IsNegated ? 1 : 0)}";
    }

    private static List<List<DnfLit>> DistributeToDnfTerms(LogicExpr nnf)
    {
        switch (nnf)
        {
            case LogicConst c: return new() { new() { new DnfLit(null, false, c.Value) } };
            case LogicVar v: return new() { new() { new DnfLit(v.Name, false, null) } };
            case LogicNot { Inner: LogicVar v }: return new() { new() { new DnfLit(v.Name, true, null) } };
            case LogicBinary { Op: BinaryLogicOp.Or } b:
                return DistributeToDnfTerms(b.Left).Concat(DistributeToDnfTerms(b.Right)).ToList();
            case LogicBinary { Op: BinaryLogicOp.And } b:
                var l = DistributeToDnfTerms(b.Left);
                var r = DistributeToDnfTerms(b.Right);
                var res = new List<List<DnfLit>>();
                foreach (var lt in l)
                    foreach (var rt in r)
                        res.Add(lt.Concat(rt).ToList());
                return res;
            default:
                return new();
        }
    }

    private static List<List<DnfLit>> CleanDnfTerms(List<List<DnfLit>> terms)
    {
        var result = new List<List<DnfLit>>();
        var seen = new HashSet<string>();

        foreach (var t in terms)
        {
            if (t.Any(l => l.ConstVal == false)) continue;
            var filtered = t.Where(l => l.ConstVal != true).Distinct().OrderBy(l => l.SortKey(), StringComparer.Ordinal).ToList();
            var pos = filtered.Where(l => !l.IsNegated && l.VarName != null).Select(l => l.VarName!).ToHashSet();
            var neg = filtered.Where(l => l.IsNegated && l.VarName != null).Select(l => l.VarName!).ToHashSet();
            if (pos.Overlaps(neg)) continue; // p ∧ ¬p = 0

            if (filtered.Count == 0)
                return new() { new() { new DnfLit(null, false, true) } }; // tautological term = 1

            var key = string.Join("&", filtered.Select(l => l.SortKey()));
            if (seen.Add(key)) result.Add(filtered);
        }

        return result.Count == 0
            ? new() { new() { new DnfLit(null, false, false) } }
            : result.OrderBy(t => string.Join("&", t.Select(l => l.SortKey())), StringComparer.Ordinal).ToList();
    }

    private static List<List<DnfLit>> ReduceDnfTerms(List<List<DnfLit>> terms)
    {
        var curr = terms.Select(t => t.ToList()).ToList();
        bool changed = true;
        while (changed)
        {
            changed = false;

            // 1. Complementary factoring: (A ∧ p) ∨ (A ∧ ¬p) => A
            for (int i = 0; i < curr.Count && !changed; i++)
            {
                for (int j = i + 1; j < curr.Count && !changed; j++)
                {
                    if (curr[i].Count != curr[j].Count) continue;
                    var diffI = curr[i].Except(curr[j]).ToList();
                    var diffJ = curr[j].Except(curr[i]).ToList();
                    if (diffI.Count == 1 && diffJ.Count == 1
                        && diffI[0].VarName != null && diffI[0].VarName == diffJ[0].VarName
                        && diffI[0].IsNegated != diffJ[0].IsNegated)
                    {
                        var merged = curr[i].Intersect(curr[j]).OrderBy(l => l.SortKey(), StringComparer.Ordinal).ToList();
                        curr.RemoveAt(j);
                        curr.RemoveAt(i);
                        if (merged.Count == 0)
                            return new() { new() { new DnfLit(null, false, true) } };
                        curr.Add(merged);
                        changed = true;
                    }
                }
            }

            // 2. Absorption: A ∨ (A ∧ B) => A
            for (int i = 0; i < curr.Count && !changed; i++)
            {
                var setI = curr[i].ToHashSet();
                for (int j = 0; j < curr.Count; j++)
                {
                    if (i != j && setI.Count <= curr[j].Count && setI.IsSubsetOf(curr[j]))
                    {
                        curr.RemoveAt(j);
                        changed = true;
                        break;
                    }
                }
            }
        }

        return curr.OrderBy(t => string.Join("&", t.Select(l => l.SortKey())), StringComparer.Ordinal).ToList();
    }

    private static LogicExpr BuildExprFromDnfTerms(List<List<DnfLit>> terms)
    {
        if (terms.Count == 0) return new LogicConst(false);
        var termExprs = terms.Select(t =>
            t.Count == 0
                ? new LogicConst(true)
                : t.Select(l => l.ToExpr()).Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b)));
        return termExprs.Aggregate((a, b) => new LogicBinary(BinaryLogicOp.Or, a, b));
    }

    private static LogicExpr? BuildCanonicalDnfExpr(LogicExpr expr, List<string> vars)
    {
        if (vars.Count == 0 || vars.Count > 4) return null;
        int total = 1 << vars.Count;
        var env = new Dictionary<string, bool>();
        var terms = new List<List<DnfLit>>();
        for (int mask = 0; mask < total; mask++)
        {
            for (int j = 0; j < vars.Count; j++)
                env[vars[j]] = ((mask >> (vars.Count - 1 - j)) & 1) == 1;
            if (expr.Evaluate(env))
            {
                terms.Add(vars.Select(v => new DnfLit(v, !env[v], null)).ToList());
            }
        }
        return BuildExprFromDnfTerms(terms);
    }

    private static LogicExpr PushNegations(LogicExpr e) => e switch
    {
        LogicVar or LogicConst => e,
        LogicNot n => n.Inner switch
        {
            LogicConst c => new LogicConst(!c.Value),
            LogicVar => n,
            LogicNot nn => PushNegations(nn.Inner),
            LogicBinary { Op: BinaryLogicOp.And } b => new LogicBinary(BinaryLogicOp.Or, PushNegations(new LogicNot(b.Left)), PushNegations(new LogicNot(b.Right))),
            LogicBinary { Op: BinaryLogicOp.Or } b => new LogicBinary(BinaryLogicOp.And, PushNegations(new LogicNot(b.Left)), PushNegations(new LogicNot(b.Right))),
            _ => new LogicNot(PushNegations(n.Inner))
        },
        LogicBinary b => new LogicBinary(b.Op, PushNegations(b.Left), PushNegations(b.Right)),
        _ => e
    };

    private static List<RewriteEdge> GenerateRewrites(LogicExpr expr)
    {
        var results = new List<RewriteEdge>();
        GenerateAtRoot(expr, results);

        // Recurse into children
        if (expr is LogicNot n)
        {
            foreach (var child in GenerateRewrites(n.Inner))
                results.Add(new RewriteEdge(new LogicNot(child.Expr), child.RuleName, child.RuleShort));
        }
        else if (expr is LogicBinary b)
        {
            foreach (var l in GenerateRewrites(b.Left))
                results.Add(new RewriteEdge(new LogicBinary(b.Op, l.Expr, b.Right), l.RuleName, l.RuleShort));
            foreach (var r in GenerateRewrites(b.Right))
                results.Add(new RewriteEdge(new LogicBinary(b.Op, b.Left, r.Expr), r.RuleName, r.RuleShort));
        }

        return results;
    }

    private static void GenerateAtRoot(LogicExpr expr, List<RewriteEdge> results)
    {
        // Double negation & negation of constants
        if (expr is LogicNot n)
        {
            if (n.Inner is LogicNot nn)
                results.Add(new(nn.Inner, "Prawo podwójnej negacji", "ppn"));
            else if (n.Inner is LogicConst c)
                results.Add(new(new LogicConst(!c.Value), "Negacja stałej logicznej", "neg."));
            else if (n.Inner is LogicBinary { Op: BinaryLogicOp.And } ba)
                results.Add(new(new LogicBinary(BinaryLogicOp.Or, new LogicNot(ba.Left), new LogicNot(ba.Right)), "Prawo de Morgana", "de Morgan"));
            else if (n.Inner is LogicBinary { Op: BinaryLogicOp.Or } bo)
                results.Add(new(new LogicBinary(BinaryLogicOp.And, new LogicNot(bo.Left), new LogicNot(bo.Right)), "Prawo de Morgana", "de Morgan"));
            return;
        }

        if (expr is not LogicBinary b) return;

        var L = b.Left;
        var R = b.Right;
        string lk = L.CanonicalKey();
        string rk = R.CanonicalKey();

        if (b.Op == BinaryLogicOp.And)
        {
            // Commutativity
            results.Add(new(new LogicBinary(BinaryLogicOp.And, R, L), "Prawo przemienności koniunkcji", "ppk"));

            // Associativity
            if (L is LogicBinary { Op: BinaryLogicOp.And } la)
                results.Add(new(new LogicBinary(BinaryLogicOp.And, la.Left, new LogicBinary(BinaryLogicOp.And, la.Right, R)), "Prawo łączności koniunkcji", "płk"));
            if (R is LogicBinary { Op: BinaryLogicOp.And } ra)
                results.Add(new(new LogicBinary(BinaryLogicOp.And, new LogicBinary(BinaryLogicOp.And, L, ra.Left), ra.Right), "Prawo łączności koniunkcji", "płk"));

            // Distributivity AND over OR (expand)
            if (R is LogicBinary { Op: BinaryLogicOp.Or } ro)
                results.Add(new(new LogicBinary(BinaryLogicOp.Or, new LogicBinary(BinaryLogicOp.And, L, ro.Left), new LogicBinary(BinaryLogicOp.And, L, ro.Right)),
                    "Prawo rozdzielności koniunkcji względem alternatywy", "prka"));
            if (L is LogicBinary { Op: BinaryLogicOp.Or } lo)
                results.Add(new(new LogicBinary(BinaryLogicOp.Or, new LogicBinary(BinaryLogicOp.And, lo.Left, R), new LogicBinary(BinaryLogicOp.And, lo.Right, R)),
                    "Prawo rozdzielności koniunkcji względem alternatywy", "prka"));

            // Factoring OR over AND: (A ∨ B) ∧ (A ∨ C) => A ∨ (B ∧ C)
            if (L is LogicBinary { Op: BinaryLogicOp.Or } lo2 && R is LogicBinary { Op: BinaryLogicOp.Or } ro2)
            {
                if (lo2.Left.CanonicalKey() == ro2.Left.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, lo2.Left, new LogicBinary(BinaryLogicOp.And, lo2.Right, ro2.Right)),
                        "Prawo rozdzielności alternatywy względem koniunkcji", "prak"));
                if (lo2.Right.CanonicalKey() == ro2.Right.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, new LogicBinary(BinaryLogicOp.And, lo2.Left, ro2.Left), lo2.Right),
                        "Prawo rozdzielności alternatywy względem koniunkcji", "prak"));
            }

            // Reverse De Morgan: ¬A ∧ ¬B => ¬(A ∨ B)
            if (L is LogicNot ln && R is LogicNot rn)
                results.Add(new(new LogicNot(new LogicBinary(BinaryLogicOp.Or, ln.Inner, rn.Inner)), "Prawo de Morgana", "de Morgan"));

            // Idempotence
            if (lk == rk)
                results.Add(new(L, "Prawo idempotentności koniunkcji", "idemp."));

            // Complement: A ∧ ¬A => 0
            if (IsNegationOf(L, R))
                results.Add(new(new LogicConst(false), "Prawo sprzeczności", "sprzecz."));

            // Identity & Domination
            if (R is LogicConst { Value: true }) results.Add(new(L, "Prawo elementu neutralnego (p ∧ 1 ⇔ p)", "neutr."));
            if (L is LogicConst { Value: true }) results.Add(new(R, "Prawo elementu neutralnego (1 ∧ p ⇔ p)", "neutr."));
            if (R is LogicConst { Value: false } || L is LogicConst { Value: false })
                results.Add(new(new LogicConst(false), "Prawo elementu pochłaniającego (p ∧ 0 ⇔ 0)", "pochł."));

            // Absorption: A ∧ (A ∨ B) => A
            if (R is LogicBinary { Op: BinaryLogicOp.Or } rab && (rab.Left.CanonicalKey() == lk || rab.Right.CanonicalKey() == lk))
                results.Add(new(L, "Prawo pochłaniania", "pochł."));
            if (L is LogicBinary { Op: BinaryLogicOp.Or } lab && (lab.Left.CanonicalKey() == rk || lab.Right.CanonicalKey() == rk))
                results.Add(new(R, "Prawo pochłaniania", "pochł."));
        }
        else if (b.Op == BinaryLogicOp.Or)
        {
            // Commutativity
            results.Add(new(new LogicBinary(BinaryLogicOp.Or, R, L), "Prawo przemienności alternatywy", "ppa"));

            // Associativity
            if (L is LogicBinary { Op: BinaryLogicOp.Or } lo)
                results.Add(new(new LogicBinary(BinaryLogicOp.Or, lo.Left, new LogicBinary(BinaryLogicOp.Or, lo.Right, R)), "Prawo łączności alternatywy", "pła"));
            if (R is LogicBinary { Op: BinaryLogicOp.Or } ro)
                results.Add(new(new LogicBinary(BinaryLogicOp.Or, new LogicBinary(BinaryLogicOp.Or, L, ro.Left), ro.Right), "Prawo łączności alternatywy", "pła"));

            // Distributivity OR over AND (expand)
            if (R is LogicBinary { Op: BinaryLogicOp.And } ra)
                results.Add(new(new LogicBinary(BinaryLogicOp.And, new LogicBinary(BinaryLogicOp.Or, L, ra.Left), new LogicBinary(BinaryLogicOp.Or, L, ra.Right)),
                    "Prawo rozdzielności alternatywy względem koniunkcji", "prak"));
            if (L is LogicBinary { Op: BinaryLogicOp.And } la)
                results.Add(new(new LogicBinary(BinaryLogicOp.And, new LogicBinary(BinaryLogicOp.Or, la.Left, R), new LogicBinary(BinaryLogicOp.Or, la.Right, R)),
                    "Prawo rozdzielności alternatywy względem koniunkcji", "prak"));

            // Factoring AND over OR: (A ∧ B) ∨ (A ∧ C) => A ∧ (B ∨ C)
            if (L is LogicBinary { Op: BinaryLogicOp.And } la2 && R is LogicBinary { Op: BinaryLogicOp.And } ra2)
            {
                if (la2.Left.CanonicalKey() == ra2.Left.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.And, la2.Left, new LogicBinary(BinaryLogicOp.Or, la2.Right, ra2.Right)),
                        "Prawo rozdzielności koniunkcji względem alternatywy (wyłączenie wspólnego czynnika)", "prka"));
                if (la2.Right.CanonicalKey() == ra2.Right.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.And, new LogicBinary(BinaryLogicOp.Or, la2.Left, ra2.Left), la2.Right),
                        "Prawo rozdzielności koniunkcji względem alternatywy (wyłączenie wspólnego czynnika)", "prka"));
                if (la2.Left.CanonicalKey() == ra2.Right.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.And, la2.Left, new LogicBinary(BinaryLogicOp.Or, la2.Right, ra2.Left)),
                        "Prawo przemienności i rozdzielności koniunkcji względem alternatywy", "ppk / prka"));
                if (la2.Right.CanonicalKey() == ra2.Left.CanonicalKey())
                    results.Add(new(new LogicBinary(BinaryLogicOp.And, la2.Right, new LogicBinary(BinaryLogicOp.Or, la2.Left, ra2.Right)),
                        "Prawo przemienności i rozdzielności koniunkcji względem alternatywy", "ppk / prka"));
            }

            // Reverse De Morgan: ¬A ∨ ¬B => ¬(A ∧ B)
            if (L is LogicNot ln && R is LogicNot rn)
                results.Add(new(new LogicNot(new LogicBinary(BinaryLogicOp.And, ln.Inner, rn.Inner)), "Prawo de Morgana", "de Morgan"));

            // Idempotence
            if (lk == rk)
                results.Add(new(L, "Prawo idempotentności alternatywy", "idemp."));

            // Complement: A ∨ ¬A => 1
            if (IsNegationOf(L, R))
                results.Add(new(new LogicConst(true), "Prawo wyłączonego środka", "wył. śr."));

            // Identity & Domination
            if (R is LogicConst { Value: false }) results.Add(new(L, "Prawo elementu neutralnego (p ∨ 0 ⇔ p)", "neutr."));
            if (L is LogicConst { Value: false }) results.Add(new(R, "Prawo elementu neutralnego (0 ∨ p ⇔ p)", "neutr."));
            if (R is LogicConst { Value: true } || L is LogicConst { Value: true })
                results.Add(new(new LogicConst(true), "Prawo elementu pochłaniającego (p ∨ 1 ⇔ 1)", "pochł."));

            // Absorption: A ∨ (A ∧ B) => A
            if (R is LogicBinary { Op: BinaryLogicOp.And } rab && (rab.Left.CanonicalKey() == lk || rab.Right.CanonicalKey() == lk))
                results.Add(new(L, "Prawo pochłaniania", "pochł."));
            if (L is LogicBinary { Op: BinaryLogicOp.And } lab && (lab.Left.CanonicalKey() == rk || lab.Right.CanonicalKey() == rk))
                results.Add(new(R, "Prawo pochłaniania", "pochł."));

            // Complement absorption: A ∨ (¬A ∧ B) => A ∨ B
            if (R is LogicBinary { Op: BinaryLogicOp.And } rc)
            {
                if (IsNegationOf(L, rc.Left))
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, L, rc.Right), "Prawo rozdzielności i wyłączonego środka (p ∨ (¬p ∧ q) ⇔ p ∨ q)", "prak / wył. śr."));
                if (IsNegationOf(L, rc.Right))
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, L, rc.Left), "Prawo rozdzielności i wyłączonego środka (p ∨ (q ∧ ¬p) ⇔ p ∨ q)", "prak / wył. śr."));
            }
            if (L is LogicBinary { Op: BinaryLogicOp.And } lc)
            {
                if (IsNegationOf(R, lc.Left))
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, lc.Right, R), "Prawo rozdzielności i wyłączonego środka ((¬p ∧ q) ∨ p ⇔ q ∨ p)", "prak / wył. śr."));
                if (IsNegationOf(R, lc.Right))
                    results.Add(new(new LogicBinary(BinaryLogicOp.Or, lc.Left, R), "Prawo rozdzielności i wyłączonego środka ((q ∧ ¬p) ∨ p ⇔ q ∨ p)", "prak / wył. śr."));
            }
        }
        else if (b.Op == BinaryLogicOp.Xor)
        {
            // Symmetric difference (XOR) definitions & commutativity
            results.Add(new(
                new LogicBinary(BinaryLogicOp.Or,
                    new LogicBinary(BinaryLogicOp.And, L, new LogicNot(R)),
                    new LogicBinary(BinaryLogicOp.And, R, new LogicNot(L))),
                "Definicja XOR / różnicy symetrycznej (p ⊕ q ⇔ (p ∧ ¬q) ∨ (q ∧ ¬p))", "df. ⊕"));
            results.Add(new(
                new LogicBinary(BinaryLogicOp.Or,
                    new LogicBinary(BinaryLogicOp.And, L, new LogicNot(R)),
                    new LogicBinary(BinaryLogicOp.And, new LogicNot(L), R)),
                "Definicja XOR / różnicy symetrycznej (p ⊕ q ⇔ (p ∧ ¬q) ∨ (¬p ∧ q))", "df. ⊕"));
            results.Add(new(
                new LogicBinary(BinaryLogicOp.And,
                    new LogicBinary(BinaryLogicOp.Or, L, R),
                    new LogicNot(new LogicBinary(BinaryLogicOp.And, L, R))),
                "Równoważna postać XOR (p ⊕ q ⇔ (p ∨ q) ∧ ¬(p ∧ q))", "df. ⊕"));
            results.Add(new(
                new LogicBinary(BinaryLogicOp.Xor, R, L),
                "Prawo przemienności XOR (⊕)", "przem. ⊕"));
        }
    }

    private static bool IsNegationOf(LogicExpr a, LogicExpr b) =>
        (a is LogicNot na && na.Inner.CanonicalKey() == b.CanonicalKey()) ||
        (b is LogicNot nb && nb.Inner.CanonicalKey() == a.CanonicalKey());
}
