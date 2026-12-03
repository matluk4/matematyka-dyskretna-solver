using DiscreteMathSolver.Engine.Logic;

namespace DiscreteMathSolver.Engine.Sets;

public abstract record SetExpr
{
    public abstract LogicExpr ToMembershipLogic();
    public abstract void CollectVars(HashSet<string> vars);
    public abstract string Format(int parentPrec = 0);

    public List<string> GetOrderedVars()
    {
        var set = new HashSet<string>();
        CollectVars(set);
        return set.OrderBy(v => v, StringComparer.Ordinal).ToList();
    }
}

public sealed record SetVar(string Name) : SetExpr
{
    public override LogicExpr ToMembershipLogic() => new LogicVar(Name);
    public override void CollectVars(HashSet<string> vars) => vars.Add(Name);
    public override string Format(int parentPrec = 0) => Name;
}

public sealed record SetEmpty() : SetExpr
{
    public override LogicExpr ToMembershipLogic() => new LogicConst(false);
    public override void CollectVars(HashSet<string> vars) { }
    public override string Format(int parentPrec = 0) => "∅";
}

public sealed record SetUniverse() : SetExpr
{
    public override LogicExpr ToMembershipLogic() => new LogicConst(true);
    public override void CollectVars(HashSet<string> vars) { }
    public override string Format(int parentPrec = 0) => "U";
}

public sealed record SetComplement(SetExpr Inner) : SetExpr
{
    public override LogicExpr ToMembershipLogic() => new LogicNot(Inner.ToMembershipLogic());
    public override void CollectVars(HashSet<string> vars) => Inner.CollectVars(vars);

    public override string Format(int parentPrec = 0) =>
        Inner is SetVar or SetEmpty or SetUniverse ? $"{Inner.Format(4)}'" : $"({Inner.Format(0)})'";
}

public enum SetBinaryOp
{
    Union,
    Intersection,
    Difference,
    SymDifference
}

public sealed record SetBinary(SetBinaryOp Op, SetExpr Left, SetExpr Right) : SetExpr
{
    public int Precedence => Op switch
    {
        SetBinaryOp.Intersection => 3,
        SetBinaryOp.Difference => 2,
        SetBinaryOp.Union => 1,
        SetBinaryOp.SymDifference => 1,
        _ => 0
    };

    public string Symbol => Op switch
    {
        SetBinaryOp.Union => "∪",
        SetBinaryOp.Intersection => "∩",
        SetBinaryOp.Difference => "\\",
        SetBinaryOp.SymDifference => "⊕",
        _ => "?"
    };

    public override LogicExpr ToMembershipLogic()
    {
        var l = Left.ToMembershipLogic();
        var r = Right.ToMembershipLogic();
        return Op switch
        {
            SetBinaryOp.Union => new LogicBinary(BinaryLogicOp.Or, l, r),
            SetBinaryOp.Intersection => new LogicBinary(BinaryLogicOp.And, l, r),
            SetBinaryOp.Difference => new LogicBinary(BinaryLogicOp.And, l, new LogicNot(r)),
            SetBinaryOp.SymDifference => new LogicBinary(BinaryLogicOp.Xor, l, r),
            _ => throw new InvalidOperationException()
        };
    }

    public override void CollectVars(HashSet<string> vars)
    {
        Left.CollectVars(vars);
        Right.CollectVars(vars);
    }

    public override string Format(int parentPrec = 0)
    {
        int myPrec = Precedence;
        int rightReq = Op == SetBinaryOp.Difference ? myPrec + 1 : myPrec;
        string l = Left.Format(myPrec);
        string r = Right.Format(rightReq);

        // Make precedence unambiguous for mixed Union/Intersection/Diff
        if (Left is SetBinary lb && lb.Op != Op && lb.Precedence == myPrec)
            l = $"({l})";
        if (Right is SetBinary rb && rb.Op == Op && Op is SetBinaryOp.Intersection or SetBinaryOp.Union)
            r = $"({r})";

        string text = Op == SetBinaryOp.Difference ? $"{l} \\ {r}" : $"{l} {Symbol} {r}";
        return myPrec < parentPrec ? $"({text})" : text;
    }
}

// ==================== SET STATEMENTS ====================

public abstract record SetRelation
{
    public abstract LogicExpr ToPointwiseLogic();
    public abstract void CollectVars(HashSet<string> vars);
    public abstract string Format();
}

public sealed record SetEquality(SetExpr Left, SetExpr Right) : SetRelation
{
    public override LogicExpr ToPointwiseLogic() =>
        new LogicBinary(BinaryLogicOp.Iff, Left.ToMembershipLogic(), Right.ToMembershipLogic());

    public override void CollectVars(HashSet<string> vars)
    {
        Left.CollectVars(vars);
        Right.CollectVars(vars);
    }

    public override string Format() => $"{Left.Format()} = {Right.Format()}";
}

public sealed record SetSubset(SetExpr Left, SetExpr Right) : SetRelation
{
    public override LogicExpr ToPointwiseLogic() =>
        new LogicBinary(BinaryLogicOp.Impl, Left.ToMembershipLogic(), Right.ToMembershipLogic());

    public override void CollectVars(HashSet<string> vars)
    {
        Left.CollectVars(vars);
        Right.CollectVars(vars);
    }

    public override string Format() => $"{Left.Format()} ⊂ {Right.Format()}";
}

public sealed record SetImplication(List<SetRelation> Premises, SetRelation Conclusion)
{
    public LogicExpr ToPointwiseLogic()
    {
        var premLogic = Premises
            .Select(p => p.ToPointwiseLogic())
            .Aggregate((a, b) => new LogicBinary(BinaryLogicOp.And, a, b));
        return new LogicBinary(BinaryLogicOp.Impl, premLogic, Conclusion.ToPointwiseLogic());
    }

    public List<string> GetOrderedVars()
    {
        var vars = new HashSet<string>();
        foreach (var p in Premises) p.CollectVars(vars);
        Conclusion.CollectVars(vars);
        return vars.OrderBy(v => v, StringComparer.Ordinal).ToList();
    }

    public string Format()
    {
        string prem = Premises.Count == 1
            ? Premises[0].Format()
            : string.Join(" ∧ ", Premises.Select(p => $"({p.Format()})"));
        return $"{prem} ⇒ {Conclusion.Format()}";
    }
}

public sealed record SetEquivalence(SetRelation Left, SetRelation Right)
{
    public LogicExpr ToPointwiseLogic() =>
        new LogicBinary(BinaryLogicOp.Iff, Left.ToPointwiseLogic(), Right.ToPointwiseLogic());

    public List<string> GetOrderedVars()
    {
        var vars = new HashSet<string>();
        Left.CollectVars(vars);
        Right.CollectVars(vars);
        return vars.OrderBy(v => v, StringComparer.Ordinal).ToList();
    }

    public string Format() => $"({Left.Format()}) ⇔ ({Right.Format()})";
}

public sealed record ParsedSetStatement(
    string Kind, // "Equality", "Subset", "Implication", "Equivalence"
    SetEquality? Equality = null,
    SetSubset? Subset = null,
    SetImplication? Implication = null,
    SetEquivalence? Equivalence = null
)
{
    public LogicExpr ToPointwiseLogic() => Kind switch
    {
        "Equality" => Equality!.ToPointwiseLogic(),
        "Subset" => Subset!.ToPointwiseLogic(),
        "Implication" => Implication!.ToPointwiseLogic(),
        "Equivalence" => Equivalence!.ToPointwiseLogic(),
        _ => throw new InvalidOperationException()
    };

    public List<string> GetOrderedVars()
    {
        var vars = new HashSet<string>();
        if (Equality != null) Equality.CollectVars(vars);
        else if (Subset != null) Subset.CollectVars(vars);
        else if (Implication != null) return Implication.GetOrderedVars();
        else if (Equivalence != null) return Equivalence.GetOrderedVars();
        return vars.OrderBy(v => v, StringComparer.Ordinal).ToList();
    }

    public string Format() => Kind switch
    {
        "Equality" => Equality!.Format(),
        "Subset" => Subset!.Format(),
        "Implication" => Implication!.Format(),
        "Equivalence" => Equivalence!.Format(),
        _ => ""
    };
}
