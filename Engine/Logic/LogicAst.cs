namespace DiscreteMathSolver.Engine.Logic;

public abstract record LogicExpr
{
    public abstract bool Evaluate(IReadOnlyDictionary<string, bool> env);
    public abstract void CollectVars(HashSet<string> vars);
    public abstract string Format(bool setMembershipStyle = false, int parentPrec = 0);
    public abstract string CanonicalKey();

    public List<string> GetOrderedVars()
    {
        var set = new HashSet<string>();
        CollectVars(set);
        return set.OrderBy(v => v, StringComparer.Ordinal).ToList();
    }
}

public sealed record LogicConst(bool Value) : LogicExpr
{
    public override bool Evaluate(IReadOnlyDictionary<string, bool> env) => Value;
    public override void CollectVars(HashSet<string> vars) { }

    public override string Format(bool setMembershipStyle = false, int parentPrec = 0)
    {
        if (setMembershipStyle)
            return Value ? "x ∈ U" : "x ∈ ∅";
        return Value ? "1" : "0";
    }

    public override string CanonicalKey() => Value ? "1" : "0";
}

public sealed record LogicVar(string Name) : LogicExpr
{
    public override bool Evaluate(IReadOnlyDictionary<string, bool> env) =>
        env.TryGetValue(Name, out var v) && v;

    public override void CollectVars(HashSet<string> vars) => vars.Add(Name);

    public override string Format(bool setMembershipStyle = false, int parentPrec = 0) =>
        setMembershipStyle ? $"x ∈ {Name}" : Name;

    public override string CanonicalKey() => $"V({Name})";
}

public sealed record LogicNot(LogicExpr Inner) : LogicExpr
{
    public override bool Evaluate(IReadOnlyDictionary<string, bool> env) => !Inner.Evaluate(env);
    public override void CollectVars(HashSet<string> vars) => Inner.CollectVars(vars);

    public override string Format(bool setMembershipStyle = false, int parentPrec = 0)
    {
        if (setMembershipStyle)
        {
            if (Inner is LogicVar v)
                return $"x ∉ {v.Name}";
            if (Inner is LogicConst c)
                return c.Value ? "x ∉ U" : "x ∉ ∅";
            return $"¬({Inner.Format(true, 0)})";
        }

        if (Inner is LogicVar or LogicConst or LogicNot)
            return $"¬{Inner.Format(false, 5)}";
        return $"¬({Inner.Format(false, 0)})";
    }

    public override string CanonicalKey() => $"!({Inner.CanonicalKey()})";
}

public enum BinaryLogicOp
{
    And,
    Or,
    Impl,
    Iff,
    Xor
}

public sealed record LogicBinary(BinaryLogicOp Op, LogicExpr Left, LogicExpr Right) : LogicExpr
{
    public int Precedence => Op switch
    {
        BinaryLogicOp.And => 4,
        BinaryLogicOp.Or => 3,
        BinaryLogicOp.Xor => 3,
        BinaryLogicOp.Impl => 2,
        BinaryLogicOp.Iff => 1,
        _ => 0
    };

    public string Symbol => Op switch
    {
        BinaryLogicOp.And => "∧",
        BinaryLogicOp.Or => "∨",
        BinaryLogicOp.Xor => "⊕",
        BinaryLogicOp.Impl => "⇒",
        BinaryLogicOp.Iff => "⇔",
        _ => "?"
    };

    public override bool Evaluate(IReadOnlyDictionary<string, bool> env)
    {
        bool l = Left.Evaluate(env);
        bool r = Right.Evaluate(env);
        return Op switch
        {
            BinaryLogicOp.And => l && r,
            BinaryLogicOp.Or => l || r,
            BinaryLogicOp.Xor => l ^ r,
            BinaryLogicOp.Impl => !l || r,
            BinaryLogicOp.Iff => l == r,
            _ => throw new InvalidOperationException()
        };
    }

    public override void CollectVars(HashSet<string> vars)
    {
        Left.CollectVars(vars);
        Right.CollectVars(vars);
    }

    public override string Format(bool setMembershipStyle = false, int parentPrec = 0)
    {
        int myPrec = Precedence;
        // For associative ops, don't force parens on same-op child unless needed for clarity
        int leftReq = Op == BinaryLogicOp.Impl ? myPrec + 1 : myPrec;
        int rightReq = Op == BinaryLogicOp.Impl ? myPrec : myPrec + 1;

        // If same associative op, keep explicit parens only when structure matters
        if (Op is BinaryLogicOp.And or BinaryLogicOp.Or)
        {
            leftReq = myPrec;
            rightReq = myPrec;
        }

        string l = Left.Format(setMembershipStyle, leftReq);
        string r = Right.Format(setMembershipStyle, rightReq);

        // Preserve explicit parens if associative child has the exact same op on the non-default side
        if (Op is BinaryLogicOp.And or BinaryLogicOp.Or)
        {
            if (Left is LogicBinary lb && lb.Op == Op)
                l = $"({l})";
            if (Right is LogicBinary rb && rb.Op == Op)
                r = $"({r})";
        }

        string text = $"{l} {Symbol} {r}";
        return myPrec < parentPrec ? $"({text})" : text;
    }

    public override string CanonicalKey() => $"({Left.CanonicalKey()}{Symbol}{Right.CanonicalKey()})";
}
