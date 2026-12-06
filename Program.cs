using DiscreteMathSolver.Engine.Logic;
using DiscreteMathSolver.Engine.Ocr;
using DiscreteMathSolver.Engine.Sets;
using DiscreteMathSolver.Models;

var builder = WebApplication.CreateBuilder(args);

// Automatyczne wsparcie dla zmiennej PORT (Render.com / Railway / Fly.io)
var portEnv = Environment.GetEnvironmentVariable("PORT");
if (!string.IsNullOrWhiteSpace(portEnv) && string.IsNullOrWhiteSpace(Environment.GetEnvironmentVariable("ASPNETCORE_URLS")))
{
    builder.WebHost.UseUrls($"http://0.0.0.0:{portEnv}");
}

builder.Services.AddSingleton<Z3Verifier>();
builder.Services.AddSingleton<KrzSolverService>();
builder.Services.AddSingleton<DirectProofEngine>();
builder.Services.AddSingleton<SetSolverService>();
builder.Services.AddSingleton<FormulaExtractorService>();

var app = builder.Build();

app.UseDefaultFiles();
app.UseStaticFiles(new StaticFileOptions
{
    OnPrepareResponse = ctx =>
    {
        ctx.Context.Response.Headers["Cache-Control"] = "no-cache, no-store, must-revalidate";
    }
});

app.MapGet("/api/health", (Z3Verifier z3) => Results.Ok(new
{
    status = "ok",
    z3Version = z3.Version,
    runtime = System.Runtime.InteropServices.RuntimeInformation.FrameworkDescription,
    os = System.Runtime.InteropServices.RuntimeInformation.OSDescription,
    arch = System.Runtime.InteropServices.RuntimeInformation.ProcessArchitecture.ToString()
}));

app.MapPost("/api/solve/sets", (SolveRequest req, SetSolverService solver) =>
{
    var res = solver.Solve(req.Input ?? "");
    return Results.Ok(res);
});

app.MapPost("/api/solve/krz", (SolveRequest req, KrzSolverService solver) =>
{
    var res = solver.Solve(req.Input ?? "");
    return Results.Ok(res);
});

app.MapPost("/api/ocr/parse-text", (SolveRequest req, FormulaExtractorService extractor) =>
{
    var res = extractor.ExtractFromText(req.Input ?? "");
    return Results.Ok(res);
});

app.MapGet("/api/presets", () => Results.Ok(BuildPresets()));
app.MapGet("/api/review", () => Results.Ok(BuildReviewTasks()));
app.MapGet("/api/class4", () => Results.Ok(BuildClass4Tasks()));

if (args.Contains("--self-test"))
{
    var z3 = app.Services.GetRequiredService<Z3Verifier>();
    var setSolver = app.Services.GetRequiredService<SetSolverService>();
    var krzSolver = app.Services.GetRequiredService<KrzSolverService>();
    Console.WriteLine($"Z3 Version: {z3.Version}");

    var expectedFalseSets = new HashSet<string> { "28.6", "29.3", "29.4" };
    var expectedFalseKrz = new HashSet<string> { "krz.8", "krz.9", "krz.10" };
    int failed = 0;

    foreach (var p in BuildPresets())
    {
        if (p.Module == "sets")
        {
            var res = setSolver.Solve(p.Formula);
            bool expTaut = !expectedFalseSets.Contains(p.Id);
            bool ok = res.Success && res.IsTautology == expTaut && res.Z3.UsedZ3
                && res.Method1TruthTable.Rows.Count == (1 << res.Variables.Count)
                && res.Method2Venn.Supported
                && res.Method3DirectProof.Steps.Count >= 3
                && res.Method3DirectProof.Steps.All(s => s.Z3Verified)
                && (expTaut || res.Counterexample != null);
            bool hasFallback = res.Method3DirectProof.Steps.Any(s => s.RuleShort == "KRZ / Z3" && res.StatementKind == "Equality");
            Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] {p.Id,-5} | taut={res.IsTautology,-5} | vars={res.Variables.Count} | steps={res.Method3DirectProof.Steps.Count,2}{(hasFallback ? " | !!FALLBACK!!" : "")} | {p.Formula}");
            if (!ok) { failed++; Console.WriteLine($"   ERROR: {res.Error} | {res.Method3DirectProof.Summary}"); }
        }
        else
        {
            var res = krzSolver.Solve(p.Formula);
            bool expTaut = !expectedFalseKrz.Contains(p.Id);
            bool m1 = res.Method1TruthTable.FalseCount == 0;
            bool m2 = res.Method2Npka.NpkShowsTautology;
            bool m3 = res.Method3ShortMethod.AllBranchesContradict;
            bool ok = res.Success && res.IsTautology == expTaut && res.Z3.UsedZ3 && m1 == expTaut && m2 == expTaut && m3 == expTaut;
            Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] {p.Id,-6} | taut={res.IsTautology,-5} | npka_steps={res.Method2Npka.StepsToNpk.Count,2} | branches={res.Method3ShortMethod.Branches.Count} | {p.Formula}");
            if (!ok) { failed++; Console.WriteLine($"   ERROR: {res.Error}"); }
        }
    }

    foreach (var nl in new[] { "A suma B = B suma A", "A iloczyn B = B iloczyn A", "(A suma B) roznica C = (A roznica C) suma (B roznica C)" })
    {
        var res = setSolver.Solve(nl);
        bool ok = res.Success && res.IsTautology;
        Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] NL    | {nl} => {res.NormalizedFormula} ({res.Method3DirectProof.Steps.Count} steps)");
        if (!ok) failed++;
    }

    // Test 9-set truth table safety guard
    var bigSet = setSolver.Solve("A ∪ B ∪ C ∪ D ∪ E ∪ F ∪ G ∪ H ∪ I = I ∪ H ∪ G ∪ F ∪ E ∪ D ∪ C ∪ B ∪ A");
    bool bigOk = bigSet.Success && bigSet.IsTautology && bigSet.Method1TruthTable.Rows.Count == 0 && !bigSet.Method2Venn.Supported;
    Console.WriteLine($"[{(bigOk ? "PASS" : "FAIL")}] 9VARS | taut={bigSet.IsTautology} | rows={bigSet.Method1TruthTable.Rows.Count} (guarded > 8) | Z3={bigSet.Z3.Status}");
    if (!bigOk) failed++;

    // Test all 24 Powtórka (Kolokwium) tasks!
    Console.WriteLine("--- POWTÓRKA (24 zadania ze zdjęcia) ---");
    foreach (var r in BuildReviewTasks())
    {
        if (r.Module == "sets")
        {
            var res = setSolver.Solve(r.Formula);
            bool ok = res.Success && res.Z3.UsedZ3
                && res.Method1TruthTable.Rows.Count == (1 << res.Variables.Count)
                && res.Method2Venn.Supported
                && res.Method3DirectProof.Steps.Count >= 3
                && res.Method3DirectProof.Steps.All(s => s.Z3Verified);
            bool hasFallback = res.Method3DirectProof.Steps.Any(s => s.RuleShort == "KRZ / Z3" && res.StatementKind == "Equality");
            Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] {r.Id,-7} | taut={res.IsTautology,-5} | steps={res.Method3DirectProof.Steps.Count,2}{(hasFallback ? " | !!FALLBACK!!" : "")} | {r.Formula}");
            if (!ok) { failed++; Console.WriteLine($"   ERROR: {res.Error}"); }
        }
        else
        {
            var res = krzSolver.Solve(r.Formula);
            bool m1 = res.Method1TruthTable.FalseCount == 0;
            bool m2 = res.Method2Npka.NpkShowsTautology;
            bool m3 = res.Method3ShortMethod.AllBranchesContradict;
            bool ok = res.Success && res.Z3.UsedZ3 && m1 == res.IsTautology && m2 == res.IsTautology && m3 == res.IsTautology;
            Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] {r.Id,-7} | taut={res.IsTautology,-5} | npka_steps={res.Method2Npka.StepsToNpk.Count,2} | branches={res.Method3ShortMethod.Branches.Count} | {r.Formula}");
            if (!ok) { failed++; Console.WriteLine($"   ERROR: {res.Error}"); }
        }
    }

    // Test all Class 4 (Zadania 18–26) tasks!
    Console.WriteLine("--- ZAJĘCIA 4 (Zadania 18–26 z PDF) ---");
    foreach (var c in BuildClass4Tasks())
    {
        var res = krzSolver.Solve(c.Formula);
        bool m1 = res.Method1TruthTable.FalseCount == 0;
        bool m2 = res.Method2Npka.NpkShowsTautology;
        bool m3 = res.Method3ShortMethod.AllBranchesContradict;
        bool ok = res.Success && res.Z3.UsedZ3 && m1 == res.IsTautology && m2 == res.IsTautology && m3 == res.IsTautology;
        Console.WriteLine($"[{(ok ? "PASS" : "FAIL")}] {c.Id,-7} | {res.Classification,-13} | npka_steps={res.Method2Npka.StepsToNpk.Count,2} | branches={res.Method3ShortMethod.Branches.Count} | {c.Formula}");
        if (!ok) { failed++; Console.WriteLine($"   ERROR: {res.Error}"); }
    }

    Console.WriteLine($"SELF-TEST DONE. Failures: {failed}");
    Environment.Exit(failed == 0 ? 0 : 1);
}

app.Run();

static List<PresetTask> BuildPresets() => new()
{
    // Zadanie 27 (PDF)
    new("27.1", "Zadanie 27 — Podstawowe prawa", "sets", "27.1 Prawo przemienności mnożenia", "A ∩ B = B ∩ A", "TTM"),
    new("27.2", "Zadanie 27 — Podstawowe prawa", "sets", "27.2 Prawo przemienności dodawania", "A ∪ B = B ∪ A", "TTM"),
    new("27.3", "Zadanie 27 — Podstawowe prawa", "sets", "27.3 Prawo łączności mnożenia", "(A ∩ B) ∩ C = A ∩ (B ∩ C)", "TTM"),
    new("27.4", "Zadanie 27 — Podstawowe prawa", "sets", "27.4 Prawo łączności dodawania", "(A ∪ B) ∪ C = A ∪ (B ∪ C)", "TTM"),
    new("27.5", "Zadanie 27 — Podstawowe prawa", "sets", "27.5 Rozdzielność ∩ względem ∪", "A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)", "TTM"),
    new("27.6", "Zadanie 27 — Podstawowe prawa", "sets", "27.6 Rozdzielność ∪ względem ∩", "A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)", "TTM"),
    new("27.7", "Zadanie 27 — Podstawowe prawa", "sets", "27.7 Element neutralny sumy", "A ∪ ∅ = A", "TTM"),
    new("27.8", "Zadanie 27 — Podstawowe prawa", "sets", "27.8 Element neutralny iloczynu", "A ∩ U = A", "TTM"),
    new("27.9", "Zadanie 27 — Podstawowe prawa", "sets", "27.9 Iloczyn z dopełnieniem", "A ∩ A' = ∅", "TTM"),
    new("27.10", "Zadanie 27 — Podstawowe prawa", "sets", "27.10 Suma z dopełnieniem", "A ∪ A' = U", "TTM"),
    new("27.11", "Zadanie 27 — Podstawowe prawa", "sets", "27.11 I prawo de Morgana", "(A ∩ B)' = A' ∪ B'", "TTM"),
    new("27.12", "Zadanie 27 — Podstawowe prawa", "sets", "27.12 II prawo de Morgana", "(A ∪ B)' = A' ∩ B'", "TTM"),

    // Zadanie 28 (PDF)
    new("28.1", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.1 (A ∪ B) \\ C = (A \\ C) ∪ (B \\ C)", "(A ∪ B) \\ C = (A \\ C) ∪ (B \\ C)", "TTM"),
    new("28.2", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.2 A \\ (B \\ C) = (A \\ B) ∪ (A ∩ C)", "A \\ (B \\ C) = (A \\ B) ∪ (A ∩ C)", "TTM"),
    new("28.3", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.3 (A \\ B) ∪ C = [(A ∪ C) \\ B] ∪ (B ∩ C)", "(A \\ B) ∪ C = [(A ∪ C) \\ B] ∪ (B ∩ C)", "TTM"),
    new("28.4", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.4 A ∪ (B \\ C) = [(A ∪ B) \\ C] ∪ (A ∩ C)", "A ∪ (B \\ C) = [(A ∪ B) \\ C] ∪ (A ∩ C)", "TTM"),
    new("28.5", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.5 A \\ (B ∪ C) = A \\ B \\ C", "A \\ (B ∪ C) = A \\ B \\ C", "TTM"),
    new("28.6", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.6 (A \\ B) ∪ (C \\ D) = (A ∩ C) \\ (B ∪ D)", "(A \\ B) ∪ (C \\ D) = (A ∩ C) \\ (B ∪ D)", "Fałsz (4 zbiory)"),
    new("28.7", "Zadanie 28 — Różnice i 4 zbiory", "sets", "28.7 A \\ [B \\ (C \\ D)] = (A \\ B) ∪ [(A ∩ C) \\ D]", "A \\ [B \\ (C \\ D)] = (A \\ B) ∪ [(A ∩ C) \\ D]", "TTM (4 zbiory)"),

    // Zadanie 29 (PDF)
    new("29.1", "Zadanie 29 — Prawa i kontrprzykłady", "sets", "29.1 A \\ (B ∪ C) = (A \\ B) ∩ (A \\ C)", "A \\ (B ∪ C) = (A \\ B) ∩ (A \\ C)", "TTM"),
    new("29.2", "Zadanie 29 — Prawa i kontrprzykłady", "sets", "29.2 Prawo pochłaniania: A ∪ (B ∩ A) = A", "A ∪ (B ∩ A) = A", "TTM"),
    new("29.3", "Zadanie 29 — Prawa i kontrprzykłady", "sets", "29.3 A ∩ (B ∪ A) = B", "A ∩ (B ∪ A) = B", "Kontrprzykład"),
    new("29.4", "Zadanie 29 — Prawa i kontrprzykłady", "sets", "29.4 (A ∪ B ∪ C) \\ (A ∪ B) = C", "(A ∪ B ∪ C) \\ (A ∪ B) = C", "Kontrprzykład"),

    // Zadanie 30 (PDF)
    new("30.1", "Zadanie 30 — Implikacje zbiorów", "sets", "30.1 (A ⊂ B) ∧ (C ⊂ D) ⇒ A ∩ C ⊂ B ∩ D", "(A ⊂ B) ∧ (C ⊂ D) ⇒ A ∩ C ⊂ B ∩ D", "TTM"),
    new("30.2", "Zadanie 30 — Implikacje zbiorów", "sets", "30.2 Przechodniość: A ⊂ B ⊂ C ⇒ A ⊂ C", "A ⊂ B ⊂ C ⇒ A ⊂ C", "TTM"),

    // Dodatkowe — Równoważności relacji & XOR / różnica symetryczna (⊕)
    new("eq.1", "Dodatkowe — Równoważności i XOR (⊕)", "sets", "Charakteryzacja ⊂ przez ∩", "A ⊂ B ⇔ A ∩ B = A", "TTM (⇔)"),
    new("eq.2", "Dodatkowe — Równoważności i XOR (⊕)", "sets", "Charakteryzacja ⊂ przez ∪", "A ⊂ B ⇔ A ∪ B = B", "TTM (⇔)"),
    new("eq.3", "Dodatkowe — Równoważności i XOR (⊕)", "sets", "Charakteryzacja ⊂ przez \\", "A ⊂ B ⇔ A \\ B = ∅", "TTM (⇔)"),
    new("sym.1", "Dodatkowe — Równoważności i XOR (⊕)", "sets", "Definicja XOR (różnicy symetrycznej)", "A ⊕ B = (A \\ B) ∪ (B \\ A)", "TTM (⊕)"),
    new("sym.2", "Dodatkowe — Równoważności i XOR (⊕)", "sets", "XOR (suma bez iloczynu)", "A ⊕ B = (A ∪ B) \\ (A ∩ B)", "TTM (⊕)"),

    // KRZ Presets
    new("krz.1", "KRZ — Klasyczne prawa logiki", "krz", "Modus Ponens", "((p ⇒ q) ∧ p) ⇒ q", "Tautologia"),
    new("krz.2", "KRZ — Klasyczne prawa logiki", "krz", "Modus Tollens", "((p ⇒ q) ∧ ¬q) ⇒ ¬p", "Tautologia"),
    new("krz.3", "KRZ — Klasyczne prawa logiki", "krz", "Prawo kontrapozycji", "(p ⇒ q) ⇔ (¬q ⇒ ¬p)", "Tautologia"),
    new("krz.4", "KRZ — Klasyczne prawa logiki", "krz", "Sylogizm hipotetyczny", "((p ⇒ q) ∧ (q ⇒ r)) ⇒ (p ⇒ r)", "Tautologia"),
    new("krz.5", "KRZ — Klasyczne prawa logiki", "krz", "I prawo de Morgana", "¬(p ∧ q) ⇔ (¬p ∨ ¬q)", "Tautologia"),
    new("krz.6", "KRZ — Klasyczne prawa logiki", "krz", "Prawo Peirce'a", "((p ⇒ q) ⇒ p) ⇒ p", "Tautologia"),
    new("krz.7", "KRZ — Klasyczne prawa logiki", "krz", "Prawo wyłączonego środka", "p ∨ ¬p", "Tautologia"),
    new("krz.8", "KRZ — Przykłady nietautologii", "krz", "Błąd potwierdzania następnika", "((p ⇒ q) ∧ q) ⇒ p", "Nie-tautologia"),
    new("krz.9", "KRZ — Przykłady nietautologii", "krz", "Brak rozdzielności implikacji", "(p ⇒ (q ∨ r)) ⇒ (p ⇒ q)", "Nie-tautologia"),
    new("krz.10", "KRZ — Przykłady nietautologii", "krz", "Sprzeczność", "(p ∧ ¬p) ∧ (q ∨ ¬q)", "Kontrtautologia")
};

static List<PresetTask> BuildReviewTasks() => new()
{
    // Zadania KRZ (1–8)
    new("KRZ 1", "Zadania KRZ (1–8)", "krz", "Równoważność implikacji a alternatywa", "[(p ⇒ q) ∧ (q ⇒ p)] ⇒ (p ∨ ¬q)", "3 metody KRZ"),
    new("KRZ 2", "Zadania KRZ (1–8)", "krz", "Negacja implikacji", "¬(p ⇒ q) ⇒ (p ∧ ¬q)", "3 metody KRZ"),
    new("KRZ 3", "Zadania KRZ (1–8)", "krz", "Alternatywa implikacji odwrotnych", "(p ⇒ q) ∨ (q ⇒ p)", "3 metody KRZ"),
    new("KRZ 4", "Zadania KRZ (1–8)", "krz", "Prawo redukcji do absurdu (dowód nie wprost)", "[¬p ⇒ (q ∧ ¬q)] ⇒ p", "3 metody KRZ"),
    new("KRZ 5", "Zadania KRZ (1–8)", "krz", "Implikacja do prawa tożsamości (p ⇒ p)", "[(p ⇒ q) ∧ (q ⇒ p)] ⇒ (p ⇒ p)", "3 metody KRZ"),
    new("KRZ 6", "Zadania KRZ (1–8)", "krz", "Osłabienie poprzednika implikacji", "[(p ∨ q) ⇒ r] ⇒ (p ⇒ r)", "3 metody KRZ"),
    new("KRZ 7", "Zadania KRZ (1–8)", "krz", "Prawo łączenia przypadków (dylemat)", "[(p ⇒ r) ∧ (q ⇒ r)] ⇒ [(p ∨ q) ⇒ r]", "3 metody KRZ"),
    new("KRZ 8", "Zadania KRZ (1–8)", "krz", "Alternatywa implikacji a koniunkcja następników", "[(p ⇒ q) ∨ (p ⇒ r)] ⇒ [p ⇒ (q ∧ r)]", "Sprawdź kontrprzykład!"),

    // Zadania TTM (1–16)
    new("TTM 1",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Różnica dwóch różnic", "(A \\ B) \\ (A \\ C) = (A ∩ C) \\ B", "3 zbiory"),
    new("TTM 2",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Uproszczenie różnicy sum", "(A ∪ B) \\ (B ∪ C) = A \\ (B ∪ C)", "3 zbiory"),
    new("TTM 3",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Różnica dwóch iloczynów", "(A ∩ B) \\ (B ∩ C) = (A ∩ B) \\ C", "3 zbiory"),
    new("TTM 4",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Dopełnienie różnicy dopełnień", "(A' \\ B')' = A' ∪ B", "Sprawdź (de Morgan)!"),
    new("TTM 5",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Suma różnic z dopełnieniami", "(A \\ B') ∪ (B \\ A') = A ∩ B", "2 zbiory"),
    new("TTM 6",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Iloczyn dopełnień różnic (równoważność zbiorów)", "(A \\ B)' ∩ (B \\ A)' = (A ∩ B) ∪ (A' ∩ B')", "2 zbiory"),
    new("TTM 7",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Podwójna różnica zagnieżdżona", "A \\ [(A \\ B) \\ C] = (A ∩ B) ∪ (A ∩ C)", "3 zbiory"),
    new("TTM 8",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Różnica sum z dopełnieniami", "(A ∪ B') \\ (A' ∪ B) = A \\ B", "2 zbiory"),
    new("TTM 9",  "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Wyciąganie różnicy za nawias", "[(A \\ B) ∪ C] \\ B = (A ∪ C) \\ B", "3 zbiory"),
    new("TTM 10", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Zagnieżdżona różnica z C", "[A \\ (B \\ C)] \\ C = A \\ B", "Sprawdź kontrprzykład!"),
    new("TTM 11", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Równoważne postacie różnicy symetrycznej (XOR)", "(A ∩ B') ∪ (A' ∩ B) = (A ∪ B) \\ (A ∩ B)", "2 zbiory"),
    new("TTM 12", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Prawo de Morgana dla 3 zbiorów z różnicą", "(A' ∩ B') \\ C = (A ∪ B ∪ C)'", "3 zbiory"),
    new("TTM 13", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Dopełnienie różnicy sumy", "[(A ∪ B) \\ C]' = (A' ∩ B') ∪ C", "3 zbiory"),
    new("TTM 14", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Cykliczna suma różnic dla 3 zbiorów", "(A \\ B) ∪ (B \\ C) ∪ (C \\ A) = (A ∪ B ∪ C) \\ (A ∩ B ∩ C)", "3 zbiory — klasyk!"),
    new("TTM 15", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Różnica z dopełnieniem C'", "A \\ (B \\ C') = (A \\ B) ∪ (A \\ C)", "3 zbiory"),
    new("TTM 16", "Zadania TTM — Teoria Mnogości (1–16)", "sets", "Podwójnie zagnieżdżone dopełnienia", "[(A' \\ B)' \\ C]' = A' ∪ B ∪ C", "3 zbiory")
};

static List<PresetTask> BuildClass4Tasks() => new()
{
    // Zadanie 18 (tautologia / spełnialna / sprzeczna)
    new("18a", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18a) Prawo kontrapozycji", "(p ⇒ q) ⇒ (¬q ⇒ ¬p)", "Sprawdź: a/b/c"),
    new("18b", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18b) Alternatywa 3 zmiennych i implikacja", "(p ∨ q ∨ r) ⇒ (¬p ⇒ ((q ∨ r) ∧ ¬p))", "Sprawdź: a/b/c"),
    new("18c", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18c) Kontrapozycja z koniunkcją", "((p ∧ q) ⇒ r) ⇒ ((p ∧ ¬r) ⇒ ¬q)", "Sprawdź: a/b/c"),
    new("18d", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18d) Koniunkcja a alternatywy", "(p ∧ (q ∧ r)) ⇒ ((p ∨ q) ∧ (p ∨ r))", "Sprawdź: a/b/c"),
    new("18e", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18e) Charakteryzacja implikacji przez koniunkcję", "(p ⇒ q) ⇔ ((p ∧ q) ⇔ p)", "Sprawdź: a/b/c"),
    new("18f", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18f) Rozbicie poprzednika alternatywy", "((p ∨ q) ⇒ r) ⇒ ((p ⇒ r) ∨ (q ⇒ r))", "Sprawdź: a/b/c"),
    new("18g", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18g) Modus Ponens", "((p ⇒ q) ∧ p) ⇒ q", "Sprawdź: a/b/c"),
    new("18h", "Zadanie 18 — Tautologie, spełnialne i sprzeczne", "krz", "18h) Dwie implikacje (4 zmienne: p, q, r, s)", "((p ⇒ q) ∧ (r ⇒ s)) ⇒ ((p ∧ s) ⇒ (q ∨ r))", "Sprawdź: a/b/c"),

    // Zadanie 20 (metoda skrócona)
    new("20a", "Zadanie 20 — Metoda skrócona", "krz", "20a) Alternatywa ⇒ koniunkcja", "(p ∨ q) ⇒ (p ∧ q)", "Metoda skrócona"),
    new("20b", "Zadanie 20 — Metoda skrócona", "krz", "20b) Prawo dołączania alternatywy", "p ⇒ (p ∨ q)", "Metoda skrócona"),
    new("20c", "Zadanie 20 — Metoda skrócona", "krz", "20c) Sylogizm hipotetyczny (postać implikacyjna)", "(p ⇒ q) ⇒ [(q ⇒ r) ⇒ (p ⇒ r)]", "Metoda skrócona"),

    // Zadanie 21 (postać NPKA)
    new("21a", "Zadanie 21 — Postać NPKA (koniunkcja alternatyw)", "krz", "21a) Czy NPKA i tautologia?", "(p ∨ ¬p) ∧ (q ∨ r ∨ ¬q)", "Już w NPKA"),
    new("21b", "Zadanie 21 — Postać NPKA (koniunkcja alternatyw)", "krz", "21b) Czy NPKA i tautologia?", "(p ∨ q ∨ ¬p) ∧ (q ∨ ¬r)", "Już w NPKA"),
    new("21c", "Zadanie 21 — Postać NPKA (koniunkcja alternatyw)", "krz", "21c) Pojedyncza klauzula NPKA", "p ∨ ¬q ∨ r ∨ ¬p", "Już w NPKA"),
    new("21d", "Zadanie 21 — Postać NPKA (koniunkcja alternatyw)", "krz", "21d) Koniunkcja dwóch klauzul", "(p ∨ ¬q) ∧ (¬p ∨ q)", "Już w NPKA"),

    // Zadanie 22 (sprawdzić metodą NPKA)
    new("22a", "Zadanie 22 — Sprawdzić metodą NPKA", "krz", "22a) Prawo Claviusa (redukcja do absurdu)", "(p ⇒ ¬p) ⇒ ¬p", "Metoda NPKA"),
    new("22b", "Zadanie 22 — Sprawdzić metodą NPKA", "krz", "22b) Z fałszu wynika wszystko (Duns Szkot)", "(p ∧ ¬p) ⇒ q", "Metoda NPKA"),
    new("22c", "Zadanie 22 — Sprawdzić metodą NPKA", "krz", "22c) Monotoniczność koniunkcji", "(p ⇒ q) ⇒ ((p ∧ r) ⇒ (q ∧ r))", "Metoda NPKA"),

    // Zadanie 23 (wnioskowanie: niebo/wieczór/burza)
    new("23", "Zadanie 23 — Poprawność wnioskowania (niebo i burza)", "krz", "p=ciemne niebo, q=wieczór, r=burza ⇒ wniosek: r", "((p ⇒ (q ∨ r)) ∧ (p ∧ ¬q)) ⇒ r", "Wnioskowanie"),

    // Zadanie 24 (wnioskowanie: Jan sprawny p, młody q; przesłanka ¬(p ∧ ¬q))
    new("24a", "Zadanie 24 — Wnioskowanie (Jan: p=sprawny, q=młody)", "krz", "24a) Wniosek: Jeżeli Jan jest młody, to jest sprawny (q ⇒ p)", "¬(p ∧ ¬q) ⇒ (q ⇒ p)", "Przesłanka: ¬(p ∧ ¬q)"),
    new("24b", "Zadanie 24 — Wnioskowanie (Jan: p=sprawny, q=młody)", "krz", "24b) Wniosek: Jeżeli Jan nie jest młody, to jest sprawny (¬q ⇒ p)", "¬(p ∧ ¬q) ⇒ (¬q ⇒ p)", "Przesłanka: ¬(p ∧ ¬q)"),
    new("24c", "Zadanie 24 — Wnioskowanie (Jan: p=sprawny, q=młody)", "krz", "24c) Wniosek: Jeżeli Jan jest sprawny, to jest młody (p ⇒ q)", "¬(p ∧ ¬q) ⇒ (p ⇒ q)", "Przesłanka: ¬(p ∧ ¬q)"),
    new("24d", "Zadanie 24 — Wnioskowanie (Jan: p=sprawny, q=młody)", "krz", "24d) Wniosek: Jeżeli nie jest sprawny, to nie jest młody (¬p ⇒ ¬q)", "¬(p ∧ ¬q) ⇒ (¬p ⇒ ¬q)", "Przesłanka: ¬(p ∧ ¬q)"),

    // Zadanie 25 (Brutus=p, Kasjusz=q; przesłanka: p)
    new("25a", "Zadanie 25 — Wnioskowanie (p=Brutus, q=Kasjusz)", "krz", "25a) Brutus lub Kasjusz zabił Cezara (p ∨ q)", "p ⇒ (p ∨ q)", "Przesłanka: p"),
    new("25b", "Zadanie 25 — Wnioskowanie (p=Brutus, q=Kasjusz)", "krz", "25b) Jeśli Brutus, to nie Kasjusz (p ⇒ ¬q)", "p ⇒ (p ⇒ ¬q)", "Przesłanka: p"),
    new("25c", "Zadanie 25 — Wnioskowanie (p=Brutus, q=Kasjusz)", "krz", "25c) Brutus i nie Kasjusz (p ∧ ¬q)", "p ⇒ (p ∧ ¬q)", "Przesłanka: p"),
    new("25d", "Zadanie 25 — Wnioskowanie (p=Brutus, q=Kasjusz)", "krz", "25d) Jeśli nie Brutus, to Kasjusz (¬p ⇒ q)", "p ⇒ (¬p ⇒ q)", "Przesłanka: p"),
    new("25e", "Zadanie 25 — Wnioskowanie (p=Brutus, q=Kasjusz)", "krz", "25e) Jeśli nie Kasjusz, to Brutus (¬q ⇒ p)", "p ⇒ (¬q ⇒ p)", "Przesłanka: p"),

    // Zadanie 26 (Raport aspiranta: s=świadek zastraszony, h=Henry samobójstwo, t=testament odnaleziono)
    new("26.1", "Zadanie 26 — Raport policji (s=świadek, h=Henry, t=testament)", "krz", "26.1) Pytanie 1: Czy świadek NIE był zastraszony (⇒ ¬s)?", "((¬s ∨ (h ⇒ t)) ∧ (s ⇒ ¬h) ∧ (t ⇒ h) ∧ (¬h ⇒ t)) ⇒ ¬s", "Sprawdź ¬s!"),
    new("26.2", "Zadanie 26 — Raport policji (s=świadek, h=Henry, t=testament)", "krz", "26.2) Pytanie 2: Czy Henry popełnił samobójstwo (⇒ h)?", "((¬s ∨ (h ⇒ t)) ∧ (s ⇒ ¬h) ∧ (t ⇒ h) ∧ (¬h ⇒ t)) ⇒ h", "Sprawdź h!"),
    new("26.3", "Zadanie 26 — Raport policji (s=świadek, h=Henry, t=testament)", "krz", "26.3) Pytanie 3: Czy testament odnaleziono (⇒ t)?", "((¬s ∨ (h ⇒ t)) ∧ (s ⇒ ¬h) ∧ (t ⇒ h) ∧ (¬h ⇒ t)) ⇒ t", "Sprawdź t!")
};
