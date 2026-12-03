using System.Diagnostics;
using DiscreteMathSolver.Models;
using Microsoft.Z3;

namespace DiscreteMathSolver.Engine.Logic;

public sealed class Z3Verifier
{
    public string Version => Microsoft.Z3.Version.ToString();

    public BoolExpr ToZ3(Context ctx, LogicExpr expr, Dictionary<string, BoolExpr> vars)
    {
        return expr switch
        {
            LogicConst c => ctx.MkBool(c.Value),
            LogicVar v => GetOrCreateVar(ctx, v.Name, vars),
            LogicNot n => ctx.MkNot(ToZ3(ctx, n.Inner, vars)),
            LogicBinary b => b.Op switch
            {
                BinaryLogicOp.And => ctx.MkAnd(ToZ3(ctx, b.Left, vars), ToZ3(ctx, b.Right, vars)),
                BinaryLogicOp.Or => ctx.MkOr(ToZ3(ctx, b.Left, vars), ToZ3(ctx, b.Right, vars)),
                BinaryLogicOp.Xor => ctx.MkXor(ToZ3(ctx, b.Left, vars), ToZ3(ctx, b.Right, vars)),
                BinaryLogicOp.Impl => ctx.MkImplies(ToZ3(ctx, b.Left, vars), ToZ3(ctx, b.Right, vars)),
                BinaryLogicOp.Iff => ctx.MkIff(ToZ3(ctx, b.Left, vars), ToZ3(ctx, b.Right, vars)),
                _ => throw new InvalidOperationException()
            },
            _ => throw new InvalidOperationException()
        };
    }

    private static BoolExpr GetOrCreateVar(Context ctx, string name, Dictionary<string, BoolExpr> vars)
    {
        if (!vars.TryGetValue(name, out var sym))
        {
            sym = ctx.MkBoolConst(name);
            vars[name] = sym;
        }
        return sym;
    }

    public (bool IsTautology, bool IsSatisfiable, Z3VerificationInfo Info) VerifyFormula(LogicExpr expr)
    {
        var sw = Stopwatch.StartNew();
        using var ctx = new Context();
        var vars = new Dictionary<string, BoolExpr>();
        var z3Expr = ToZ3(ctx, expr, vars);

        // 1. Check tautology: ¬F must be UNSAT
        using var solverTaut = ctx.MkSolver();
        solverTaut.Assert(ctx.MkNot(z3Expr));
        var tautStatus = solverTaut.Check();
        string smtLib = solverTaut.ToString();

        bool isTautology = tautStatus == Status.UNSATISFIABLE;
        Dictionary<string, bool>? counterexample = null;

        if (tautStatus == Status.SATISFIABLE)
        {
            var model = solverTaut.Model;
            counterexample = new Dictionary<string, bool>();
            foreach (var kv in vars.OrderBy(k => k.Key, StringComparer.Ordinal))
            {
                var evaluated = model.Evaluate(kv.Value, true);
                counterexample[kv.Key] = evaluated.IsTrue;
            }
        }

        // 2. Check satisfiability: F is SAT?
        bool isSat = true;
        if (!isTautology)
        {
            using var solverSat = ctx.MkSolver();
            solverSat.Assert(z3Expr);
            isSat = solverSat.Check() == Status.SATISFIABLE;
        }

        sw.Stop();

        string verdict = isTautology
            ? "UNSAT dla ¬F ⇒ Formuła JEST TAUTOLOGIĄ (udowodnione przez Z3)"
            : (!isSat
                ? "UNSAT dla F ⇒ Formuła jest SPRZECZNOŚCIĄ (kontrtautologią)"
                : "SAT dla ¬F ⇒ Formuła NIE jest tautologią (Z3 znalazł kontrprzykład)");

        var info = new Z3VerificationInfo(
            UsedZ3: true,
            Z3Version: Version,
            Status: tautStatus.ToString(),
            Verdict: verdict,
            SmtLib2: smtLib,
            ElapsedMs: Math.Round(sw.Elapsed.TotalMilliseconds, 3),
            CounterexampleAssignment: counterexample
        );

        return (isTautology, isSat, info);
    }

    public bool AreEquivalent(LogicExpr a, LogicExpr b)
    {
        using var ctx = new Context();
        var vars = new Dictionary<string, BoolExpr>();
        var za = ToZ3(ctx, a, vars);
        var zb = ToZ3(ctx, b, vars);
        using var solver = ctx.MkSolver();
        solver.Assert(ctx.MkNot(ctx.MkIff(za, zb)));
        return solver.Check() == Status.UNSATISFIABLE;
    }

    public bool Implies(LogicExpr premise, LogicExpr conclusion)
    {
        using var ctx = new Context();
        var vars = new Dictionary<string, BoolExpr>();
        var zp = ToZ3(ctx, premise, vars);
        var zc = ToZ3(ctx, conclusion, vars);
        using var solver = ctx.MkSolver();
        solver.Assert(ctx.MkAnd(zp, ctx.MkNot(zc)));
        return solver.Check() == Status.UNSATISFIABLE;
    }
}