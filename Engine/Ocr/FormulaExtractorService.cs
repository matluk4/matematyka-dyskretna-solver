using System.Text.RegularExpressions;
using DiscreteMathSolver.Engine.Logic;
using DiscreteMathSolver.Engine.Sets;
using DiscreteMathSolver.Models;

namespace DiscreteMathSolver.Engine.Ocr;

public sealed partial class FormulaExtractorService
{
    public OcrExtractResponse ExtractFromText(string rawText)
    {
        if (string.IsNullOrWhiteSpace(rawText))
            return new OcrExtractResponse(false, "Nie odczytano żadnego tekstu z pliku.", "", new());

        string normalized = NormalizeRawSymbols(rawText);
        var lines = normalized
            .Split(new[] { '\r', '\n' }, StringSplitOptions.RemoveEmptyEntries)
            .Select(l => l.Trim())
            .Where(l => l.Length >= 3)
            .ToList();

        var tasks = new List<OcrExtractedTask>();
        var seenFormulas = new HashSet<string>(StringComparer.Ordinal);
        int id = 1;

        foreach (var rawLine in lines)
        {
            var candidate = CleanLineToFormula(rawLine, out string? label);
            if (string.IsNullOrWhiteSpace(candidate) || candidate.Length < 3) continue;

            // Skip plain Polish prose sentences that have no math operators
            if (!LooksLikeMathFormula(candidate)) continue;

            // Try parsing as Set Theory first if it contains uppercase set vars / set operators, else KRZ
            string? detectedModule = null;
            string finalFormula = candidate;
            bool valid = false;
            string? parseErr = null;

            bool prefersSets = HasSetIndicators(candidate);

            if (prefersSets)
            {
                if (TryParseSet(candidate, out var normSet, out var errSet))
                {
                    detectedModule = "sets";
                    finalFormula = normSet;
                    valid = true;
                }
                else if (TryParseKrz(candidate, out var normKrz, out _))
                {
                    detectedModule = "krz";
                    finalFormula = normKrz;
                    valid = true;
                }
                else
                {
                    // Apply extra OCR heuristics for sets (e.g. 'U' between sets -> ∪, 'n' -> ∩)
                    string heurSet = ApplySetOcrHeuristics(candidate);
                    if (TryParseSet(heurSet, out var normHeur, out _))
                    {
                        detectedModule = "sets";
                        finalFormula = normHeur;
                        valid = true;
                    }
                    else
                    {
                        detectedModule = "sets";
                        finalFormula = heurSet;
                        parseErr = errSet;
                    }
                }
            }
            else
            {
                if (TryParseKrz(candidate, out var normKrz, out var errKrz))
                {
                    detectedModule = "krz";
                    finalFormula = normKrz;
                    valid = true;
                }
                else if (TryParseSet(candidate, out var normSet, out _))
                {
                    detectedModule = "sets";
                    finalFormula = normSet;
                    valid = true;
                }
                else
                {
                    string heurKrz = ApplyKrzOcrHeuristics(candidate);
                    if (TryParseKrz(heurKrz, out var normHeur, out _))
                    {
                        detectedModule = "krz";
                        finalFormula = normHeur;
                        valid = true;
                    }
                    else
                    {
                        detectedModule = "krz";
                        finalFormula = heurKrz;
                        parseErr = errKrz;
                    }
                }
            }

            // Only keep invalid candidates if they strongly look like a formula (so we don't pollute with headings)
            if (!valid && !LooksStronglyLikeFormula(finalFormula))
                continue;

            if (!seenFormulas.Add($"{detectedModule}:{finalFormula}"))
                continue;

            tasks.Add(new OcrExtractedTask(
                Id: id++,
                Module: detectedModule ?? "sets",
                Title: string.IsNullOrWhiteSpace(label) ? $"Zadanie {id - 1}" : $"Zadanie {label}",
                Formula: finalFormula,
                Note: valid ? "Rozpoznano automatycznie (bez AI) i zweryfikowano parserem C#." : "Odczytano z OCR — sprawdź lub popraw znak przed rozwiązaniem.",
                SyntaxValid: valid,
                ParseError: parseErr
            ));
        }

        if (tasks.Count == 0)
        {
            return new OcrExtractResponse(
                Success: false,
                Error: "Nie udało się automatycznie wyłuskać poprawnych formuł matematycznych z tego tekstu/obrazu. Możesz poprawić odczytany tekst ręcznie poniżej.",
                Summary: "Brak rozpoznanych formuł.",
                Tasks: new()
            );
        }

        int validCount = tasks.Count(t => t.SyntaxValid);
        return new OcrExtractResponse(
            Success: true,
            Error: null,
            Summary: $"Wykryto {tasks.Count} zadań ({validCount} gotowych od razu do Z3, bez użycia klucza API).",
            Tasks: tasks
        );
    }

    private static string NormalizeRawSymbols(string s)
    {
        // Map Windows Symbol font private-use glyphs commonly found in Polish university PDFs (UAM!)
        return s
            .Replace('\uf0c7', '∩').Replace('', '∩')
            .Replace('\uf0c8', '∪').Replace('', '∪')
            .Replace('\uf0cc', '⊂').Replace('', '⊂')
            .Replace('\uf0cd', '⊆').Replace('', '⊆')
            .Replace('\uf0c6', '∅').Replace('', '∅')
            .Replace('\uf0d8', '¬').Replace('', '¬')
            .Replace('\uf0d9', '∧').Replace('', '∧')
            .Replace('\uf0da', '∨').Replace('', '∨')
            .Replace('\uf0de', '⇒').Replace('', '⇒')
            .Replace('\uf0db', '⇔').Replace('', '⇔')
            .Replace('’', '\'').Replace('‘', '\'').Replace('′', '\'').Replace('`', '\'')
            .Replace('–', '-').Replace('—', '-')
            .Replace("=>", "⇒").Replace("->", "⇒")
            .Replace("<=>", "⇔").Replace("<->", "⇔")
            .Replace("Ø", "∅").Replace("ø", "∅");
    }

    private static string CleanLineToFormula(string line, out string? label)
    {
        label = null;
        string s = line.Trim();

        // Strip leading numbering like "1.", "27.1", "a)", "18a)", "Zadanie 1:"
        var m = LeadingNumberRegex().Match(s);
        if (m.Success)
        {
            label = m.Groups[1].Value.Trim().TrimEnd('.', ')', ':');
            s = s[m.Length..].Trim();
        }

        // Strip trailing Polish descriptions after " - prawo ..." or ", gdzie ..."
        int dashIdx = s.IndexOf(" - ", StringComparison.Ordinal);
        if (dashIdx > 2) s = s[..dashIdx].Trim();

        // Strip trailing punctuation like comma or semicolon
        s = s.TrimEnd(',', ';', '.');
        return s;
    }

    private static bool HasSetIndicators(string s)
    {
        if (s.IndexOfAny(new[] { '∪', '∩', '\\', '⊂', '⊆', '∅', '\'', 'Δ' }) >= 0)
            return true;
        // Uppercase single-letter set variables with '='
        if (s.Contains('=') && UpperSetVarRegex().IsMatch(s))
            return true;
        return false;
    }

    private static bool LooksLikeMathFormula(string s)
    {
        if (s.IndexOfAny(new[] { '∪', '∩', '\\', '⊂', '⊆', '∅', '=', '⇒', '⇔', '∧', '∨', '¬', '⊕', '~', '&', '|', '\'' }) >= 0)
            return true;
        return false;
    }

    private static bool LooksStronglyLikeFormula(string s)
    {
        int ops = s.Count(c => "∪∩\\⊂⊆∅=⇒⇔∧∨¬⊕~&|'".Contains(c));
        int spaces = s.Count(c => c == ' ');
        return ops >= 2 && s.Length <= 120 && spaces < s.Length / 2;
    }

    private static string ApplySetOcrHeuristics(string s)
    {
        // Common Tesseract mistakes on set formulas:
        // "A U B" -> "A ∪ B", "A n B" -> "A ∩ B", "A / B" -> "A \ B"
        string r = s;
        r = Regex.Replace(r, @"(?<=[A-Z\)\]])\s+[Uu]\s+(?=[A-Z\(\[])", " ∪ ");
        r = Regex.Replace(r, @"(?<=[A-Z\)\]])\s+n\s+(?=[A-Z\(\[])", " ∩ ");
        r = Regex.Replace(r, @"(?<=[A-Z\)\]])\s*/\s*(?=[A-Z\(\[])", " \\ ");
        return r;
    }

    private static string ApplyKrzOcrHeuristics(string s)
    {
        string r = s;
        r = Regex.Replace(r, @"(?<=[a-z\)\]])\s+[vV]\s+(?=[a-z¬~\(\[])", " ∨ ");
        r = Regex.Replace(r, @"(?<=[a-z\)\]])\s+\^\s+(?=[a-z¬~\(\[])", " ∧ ");
        return r;
    }

    private static bool TryParseSet(string s, out string normalized, out string? error)
    {
        try
        {
            var parsed = SetParser.Parse(s);
            normalized = parsed.Format();
            error = null;
            return true;
        }
        catch (Exception ex)
        {
            normalized = s;
            error = ex.Message;
            return false;
        }
    }

    private static bool TryParseKrz(string s, out string normalized, out string? error)
    {
        try
        {
            var parsed = LogicParser.Parse(s);
            normalized = parsed.Format();
            error = null;
            return true;
        }
        catch (Exception ex)
        {
            normalized = s;
            error = ex.Message;
            return false;
        }
    }

    [GeneratedRegex(@"^(?:Zadanie\s+\d+\.?\s*)?([0-9]+(?:\.[0-9]+)?[a-z]?[\.\)\:]|[a-z]\))\s*", RegexOptions.IgnoreCase)]
    private static partial Regex LeadingNumberRegex();

    [GeneratedRegex(@"\b[A-Z]\b")]
    private static partial Regex UpperSetVarRegex();
}
