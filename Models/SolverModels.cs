namespace DiscreteMathSolver.Models;

public record SolveRequest(string Input);

public record Z3VerificationInfo(
    bool UsedZ3,
    string Z3Version,
    string Status,
    string Verdict,
    string SmtLib2,
    double ElapsedMs,
    Dictionary<string, bool>? CounterexampleAssignment = null
);

// ===================== SET THEORY DTOs =====================

public record SetSolveResponse(
    bool Success,
    string? Error,
    string OriginalInput,
    string NormalizedFormula,
    string StatementKind, // "Equality", "Subset", "Implication"
    bool IsTautology,
    string VerdictTitle,
    string VerdictExplanation,
    List<string> Variables,
    Z3VerificationInfo Z3,
    SetTruthTableResult Method1TruthTable,
    VennDiagramResult Method2Venn,
    DirectProofResult Method3DirectProof,
    SetCounterexample? Counterexample,
    string? EquivalentKrzFormula = null
);

public record SetTruthTableColumn(
    string Header,
    string Role // "var", "lhs_sub", "lhs", "rhs_sub", "rhs", "premise", "conclusion", "result"
);

public record SetTruthTableRow(
    List<int> Values,
    bool IsMatch,
    bool IsCounterexample
);

public record SetTruthTableResult(
    List<SetTruthTableColumn> Columns,
    List<SetTruthTableRow> Rows,
    string ConclusionFormula,
    string ConclusionText
);

public record VennRegionData(
    int Mask,
    string Label,
    Dictionary<string, bool> Membership,
    bool InLeft,
    bool InRight,
    bool IsDifference,
    bool InSub1,
    bool InSub2
);

public record VennDrawingStep(
    int StepNumber,
    string Expression,
    string ActionTitle,
    string Explanation,
    List<int> ActiveMasks,
    List<string> RegionNames
);

public record VennDiagramResult(
    bool Supported,
    string? UnsupportedReason,
    int VariableCount,
    List<string> Variables,
    string LeftLabel,
    string RightLabel,
    string? LeftSub1Label,
    string? LeftSub2Label,
    string? RightSub1Label,
    string? RightSub2Label,
    List<VennRegionData> Regions,
    List<int> LeftActiveMasks,
    List<int> RightActiveMasks,
    List<int> LeftSub1Masks,
    List<int> LeftSub2Masks,
    List<int> RightSub1Masks,
    List<int> RightSub2Masks,
    List<int> DifferenceMasks,
    string ConclusionText,
    List<VennDrawingStep> LeftSteps,
    List<VennDrawingStep> RightSteps
);

public record DirectProofStep(
    int StepNumber,
    string Expression,
    string Connector, // "⇔", "⇒", "Założenie", "Wniosek"
    string RuleName,
    string RuleShort,
    bool Z3Verified
);

public record DirectProofResult(
    bool IsProved,
    string Header,
    List<DirectProofStep> Steps,
    string Footer,
    string Summary
);

public record SetCounterexample(
    string UniverseDescription,
    Dictionary<string, string> ConcreteSets,
    string LeftEvaluated,
    string RightEvaluated,
    string ElementExplanation
);

// ===================== KRZ DTOs =====================

public record KrzSolveResponse(
    bool Success,
    string? Error,
    string OriginalInput,
    string NormalizedFormula,
    string Classification, // "Tautology", "Contradiction", "Contingent"
    bool IsTautology,
    string VerdictTitle,
    string VerdictExplanation,
    List<string> Variables,
    Z3VerificationInfo Z3,
    KrzTruthTableResult Method1TruthTable,
    NpkaResult Method2Npka,
    ShortMethodResult Method3ShortMethod
);

public record KrzTruthTableColumn(
    string Header,
    string Role // "var", "sub", "main"
);

public record KrzTruthTableRow(
    List<int> Values,
    bool FormulaValue
);

public record KrzTruthTableResult(
    List<KrzTruthTableColumn> Columns,
    List<KrzTruthTableRow> Rows,
    int TrueCount,
    int FalseCount,
    string ConclusionText
);

public record NpkaStep(
    int StepNumber,
    string Title,
    string Formula,
    string Explanation,
    bool Z3Verified
);

public record NpkaClauseAnalysis(
    string ClauseText,
    bool IsTautologicalOrContradictory,
    string Detail
);

public record NpkaResult(
    List<NpkaStep> StepsToNpk,
    string NpkFormula,
    string CanonicalNpkFormula,
    List<NpkaClauseAnalysis> NpkClauses,
    bool NpkShowsTautology,
    string NpkConclusion,
    List<NpkaStep> StepsToNpa,
    string NpaFormula,
    string CanonicalNpaFormula,
    List<NpkaClauseAnalysis> NpaClauses,
    bool NpaShowsContradiction,
    string NpaConclusion
);

public record ShortMethodDeduction(
    string Formula,
    int AssumedValue,
    string Reason
);

public record ShortMethodBranch(
    int BranchId,
    string Title,
    List<ShortMethodDeduction> Steps,
    Dictionary<string, int> VariableAssignments,
    bool HasContradiction,
    string? ContradictionDetail,
    string Outcome
);

public record ShortMethodResult(
    string InitialAssumption,
    List<ShortMethodBranch> Branches,
    bool AllBranchesContradict,
    Dictionary<string, int>? CounterexampleValuation,
    string ConclusionText
);

// ===================== PRESETS =====================

public record PresetTask(
    string Id,
    string Category,
    string Module, // "sets" | "krz"
    string Title,
    string Formula,
    string? Note
);

// ===================== LOCAL OCR / PDF DTOs =====================

public record OcrExtractedTask(
    int Id,
    string Module, // "sets" | "krz"
    string Title,
    string Formula,
    string? Note,
    bool SyntaxValid,
    string? ParseError
);

public record OcrExtractResponse(
    bool Success,
    string? Error,
    string Summary,
    List<OcrExtractedTask> Tasks
);
