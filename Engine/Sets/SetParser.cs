using System.Text;

namespace DiscreteMathSolver.Engine.Sets;

public static class SetParser
{
    private enum Tok
    {
        Ident, Empty, Universe,
        Union, Inter, Diff, SymDiff, Comp, PrefixComp,
        Eq, Subset, LogicAnd, Implies, Iff,
        LParen, RParen, Eof
    }

    private record Token(Tok Type, string Text, int Pos);

    public static ParsedSetStatement Parse(string input)
    {
        if (string.IsNullOrWhiteSpace(input))
            throw new FormatException("Puste wyrażenie teorii mnogości.");

        var tokens = Tokenize(input);
        int idx = 0;

        // Check if this is an Equivalence of set relations (contains <=> / ⇔)
        bool hasIff = tokens.Any(t => t.Type == Tok.Iff);
        if (hasIff)
        {
            var leftRels = ParseRelationConjunction();
            if (leftRels.Count != 1)
                throw new FormatException("Lewa strona równoważności (⇔) powinna być pojedynczą relacją zbiorów (np. A ⊂ B).");
            if (tokens[idx].Type != Tok.Iff)
                throw new FormatException($"Oczekiwano symbolu równoważności (⇔) na pozycji {tokens[idx].Pos + 1}.");
            idx++;
            var rightRels = ParseRelationConjunction();
            if (rightRels.Count != 1)
                throw new FormatException("Prawa strona równoważności (⇔) powinna być pojedynczą relacją zbiorów (np. A ∩ B = A).");
            if (tokens[idx].Type != Tok.Eof)
                throw new FormatException($"Nieoczekiwany znak '{tokens[idx].Text}' na pozycji {tokens[idx].Pos + 1}.");

            return new ParsedSetStatement("Equivalence", Equivalence: new SetEquivalence(leftRels[0], rightRels[0]));
        }

        // Check if this is an Implication statement (contains => / ⇒)
        bool hasImplies = tokens.Any(t => t.Type == Tok.Implies);

        if (hasImplies)
        {
            var premises = ParseRelationConjunction();
            if (tokens[idx].Type != Tok.Implies)
                throw new FormatException($"Oczekiwano symbolu implikacji (⇒) na pozycji {tokens[idx].Pos + 1}.");
            idx++;
            var conclusions = ParseRelationConjunction();
            if (conclusions.Count != 1)
                throw new FormatException("Następnik implikacji powinien być pojedynczą relacją zbiorów (np. A ∩ C ⊂ B ∩ D).");
            if (tokens[idx].Type != Tok.Eof)
                throw new FormatException($"Nieoczekiwany znak '{tokens[idx].Text}' na pozycji {tokens[idx].Pos + 1}.");

            return new ParsedSetStatement("Implication", Implication: new SetImplication(premises, conclusions[0]));
        }

        // Single relation (Equality or Subset)
        var rels = ParseRelationChain();
        if (tokens[idx].Type != Tok.Eof)
            throw new FormatException($"Nieoczekiwany znak '{tokens[idx].Text}' na pozycji {tokens[idx].Pos + 1}.");

        if (rels.Count == 1)
        {
            if (rels[0] is SetEquality eq)
                return new ParsedSetStatement("Equality", Equality: eq);
            if (rels[0] is SetSubset sub)
                return new ParsedSetStatement("Subset", Subset: sub);
        }

        throw new FormatException("Podaj równość zbiorów (np. A ∪ B = B ∪ A), zawieranie (A ∩ B ⊂ A) lub implikację (np. (A ⊂ B) ∧ (C ⊂ D) ⇒ A ∩ C ⊂ B ∩ D).");

        // --- Local recursive descent helpers ---

        List<SetRelation> ParseRelationConjunction()
        {
            var list = new List<SetRelation>();
            list.AddRange(ParseGroupedOrPlainRelation());
            while (tokens[idx].Type == Tok.LogicAnd)
            {
                idx++;
                list.AddRange(ParseGroupedOrPlainRelation());
            }
            return list;
        }

        List<SetRelation> ParseGroupedOrPlainRelation()
        {
            if (tokens[idx].Type == Tok.LParen && LooksLikeParenRelation(idx))
            {
                idx++; // consume '('
                var inner = ParseRelationConjunction();
                if (tokens[idx].Type != Tok.RParen)
                    throw new FormatException($"Brak zamykającego nawiasu na pozycji {tokens[idx].Pos + 1}.");
                idx++;
                return inner;
            }
            return ParseRelationChain();
        }

        bool LooksLikeParenRelation(int startIdx)
        {
            int depth = 0;
            for (int k = startIdx; k < tokens.Count; k++)
            {
                if (tokens[k].Type == Tok.LParen) depth++;
                else if (tokens[k].Type == Tok.RParen)
                {
                    depth--;
                    if (depth == 0) return false;
                }
                else if (depth == 1 && tokens[k].Type is Tok.Eq or Tok.Subset or Tok.LogicAnd)
                {
                    return true;
                }
            }
            return false;
        }

        List<SetRelation> ParseRelationChain()
        {
            var first = ParseSetExpr();
            var list = new List<SetRelation>();

            if (tokens[idx].Type == Tok.Eq)
            {
                idx++;
                var right = ParseSetExpr();
                list.Add(new SetEquality(first, right));
                return list;
            }

            if (tokens[idx].Type == Tok.Subset)
            {
                var prev = first;
                while (tokens[idx].Type == Tok.Subset)
                {
                    idx++;
                    var next = ParseSetExpr();
                    list.Add(new SetSubset(prev, next));
                    prev = next;
                }
                return list;
            }

            throw new FormatException($"Oczekiwano znaku '=' lub '⊂' po wyrażeniu '{first.Format()}' (pozycja {tokens[idx].Pos + 1}).");
        }

        SetExpr ParseSetExpr() => ParseUnion();

        SetExpr ParseUnion()
        {
            var left = ParseDiff();
            while (tokens[idx].Type is Tok.Union or Tok.SymDiff)
            {
                var op = tokens[idx].Type == Tok.Union ? SetBinaryOp.Union : SetBinaryOp.SymDifference;
                idx++;
                var right = ParseDiff();
                left = new SetBinary(op, left, right);
            }
            return left;
        }

        SetExpr ParseDiff()
        {
            var left = ParseInter();
            while (tokens[idx].Type == Tok.Diff)
            {
                idx++;
                var right = ParseInter();
                left = new SetBinary(SetBinaryOp.Difference, left, right);
            }
            return left;
        }

        SetExpr ParseInter()
        {
            var left = ParseUnary();
            while (tokens[idx].Type == Tok.Inter)
            {
                idx++;
                var right = ParseUnary();
                left = new SetBinary(SetBinaryOp.Intersection, left, right);
            }
            return left;
        }

        SetExpr ParseUnary()
        {
            if (tokens[idx].Type == Tok.PrefixComp)
            {
                idx++;
                return new SetComplement(ParseUnary());
            }
            var node = ParsePrimary();
            while (tokens[idx].Type == Tok.Comp)
            {
                idx++;
                node = new SetComplement(node);
            }
            return node;
        }

        SetExpr ParsePrimary()
        {
            var tok = tokens[idx];
            if (tok.Type == Tok.Ident)
            {
                idx++;
                return new SetVar(tok.Text);
            }
            if (tok.Type == Tok.Empty)
            {
                idx++;
                return new SetEmpty();
            }
            if (tok.Type == Tok.Universe)
            {
                idx++;
                return new SetUniverse();
            }
            if (tok.Type == Tok.LParen)
            {
                idx++;
                var inner = ParseSetExpr();
                if (tokens[idx].Type != Tok.RParen)
                    throw new FormatException($"Brak zamykającego nawiasu na pozycji {tokens[idx].Pos + 1}.");
                idx++;
                return inner;
            }
            throw new FormatException($"Nieoczekiwany symbol '{tok.Text}' na pozycji {tok.Pos + 1}.");
        }
    }

    private static List<Token> Tokenize(string raw)
    {
        // Normalize common Polish natural language phrases & unicode variants
        string s = raw
            .Replace('’', '\'')
            .Replace('‘', '\'')
            .Replace('`', '\'')
            .Replace('′', '\'')
            .Replace("{}", "∅")
            .Replace("Ø", "∅")
            .Replace("ø", "∅");

        var tokens = new List<Token>();
        int i = 0;

        while (i < s.Length)
        {
            char c = s[i];
            if (char.IsWhiteSpace(c)) { i++; continue; }

            if (c is '(' or '[') { tokens.Add(new Token(Tok.LParen, c.ToString(), i)); i++; continue; }
            if (c is ')' or ']') { tokens.Add(new Token(Tok.RParen, c.ToString(), i)); i++; continue; }

            if (MatchAt(s, i, "<=>") || MatchAt(s, i, "<->"))
            {
                tokens.Add(new Token(Tok.Iff, "⇔", i)); i += 3; continue;
            }
            if (MatchAt(s, i, "=>") || MatchAt(s, i, "->"))
            {
                tokens.Add(new Token(Tok.Implies, "⇒", i)); i += 2; continue;
            }
            if (MatchAt(s, i, "<="))
            {
                tokens.Add(new Token(Tok.Subset, "⊂", i)); i += 2; continue;
            }
            if (MatchAt(s, i, "&&"))
            {
                tokens.Add(new Token(Tok.LogicAnd, "∧", i)); i += 2; continue;
            }

            switch (c)
            {
                case '∪': case '+': case '|':
                    tokens.Add(new Token(Tok.Union, "∪", i)); i++; continue;
                case '∩': case '*': case '·':
                    tokens.Add(new Token(Tok.Inter, "∩", i)); i++; continue;
                case '\\': case '-':
                    tokens.Add(new Token(Tok.Diff, "\\", i)); i++; continue;
                case 'Δ': case '△': case '⊕':
                    tokens.Add(new Token(Tok.SymDiff, "⊕", i)); i++; continue;
                case '\'':
                    tokens.Add(new Token(Tok.Comp, "'", i)); i++; continue;
                case '~': case '!': case '¬':
                    tokens.Add(new Token(Tok.PrefixComp, "~", i)); i++; continue;
                case '=':
                    tokens.Add(new Token(Tok.Eq, "=", i)); i++; continue;
                case '⊂': case '⊆':
                    tokens.Add(new Token(Tok.Subset, "⊂", i)); i++; continue;
                case '∧': case '&':
                    tokens.Add(new Token(Tok.LogicAnd, "∧", i)); i++; continue;
                case '⇒': case '→':
                    tokens.Add(new Token(Tok.Implies, "⇒", i)); i++; continue;
                case '⇔': case '↔':
                    tokens.Add(new Token(Tok.Iff, "⇔", i)); i++; continue;
                case '∅': case '0':
                    tokens.Add(new Token(Tok.Empty, "∅", i)); i++; continue;
                case 'Ω': case '1':
                    tokens.Add(new Token(Tok.Universe, "U", i)); i++; continue;
            }

            if (char.IsLetter(c))
            {
                int start = i;
                var sb = new StringBuilder();
                sb.Append(c);
                i++;
                while (i < s.Length && (char.IsLetterOrDigit(s[i]) || s[i] == '_'))
                {
                    sb.Append(s[i]);
                    i++;
                }
                string word = sb.ToString();
                string lower = word.ToLowerInvariant();

                bool prevIsOperand = tokens.Count > 0 && tokens[^1].Type is Tok.Ident or Tok.Empty or Tok.Universe or Tok.RParen or Tok.Comp;

                if (lower is "suma" or "union" or "lub")
                    tokens.Add(new Token(Tok.Union, "∪", start));
                else if (lower == "u" && word == "u" && prevIsOperand)
                    tokens.Add(new Token(Tok.Union, "∪", start));
                else if (lower is "iloczyn" or "inter" or "przekroj" or "przekrój")
                    tokens.Add(new Token(Tok.Inter, "∩", start));
                else if (lower == "n" && word == "n" && prevIsOperand)
                    tokens.Add(new Token(Tok.Inter, "∩", start));
                else if (lower is "roznica" or "różnica" or "minus" or "bez")
                    tokens.Add(new Token(Tok.Diff, "\\", start));
                else if (lower is "sym" or "symetryczna" or "xor")
                    tokens.Add(new Token(Tok.SymDiff, "⊕", start));
                else if (lower is "pusty" or "empty" or "zbiorpusty")
                    tokens.Add(new Token(Tok.Empty, "∅", start));
                else if (word == "U" || lower is "uniwersum" or "przestrzen" or "przestrzeń")
                    tokens.Add(new Token(Tok.Universe, "U", start));
                else if (lower is "dopelnienie" or "dopełnienie" or "nie")
                    tokens.Add(new Token(Tok.PrefixComp, "~", start));
                else if (lower is "podzbior" or "podzbiór" or "subset" or "zawiera")
                    tokens.Add(new Token(Tok.Subset, "⊂", start));
                else if (lower is "wynika" or "impl")
                    tokens.Add(new Token(Tok.Implies, "⇒", start));
                else if (word == "i" || lower is "oraz" or "and")
                    tokens.Add(new Token(Tok.LogicAnd, "∧", start));
                else
                    tokens.Add(new Token(Tok.Ident, word.ToUpperInvariant(), start));
                continue;
            }

            throw new FormatException($"Nierozpoznany znak '{c}' na pozycji {i + 1}.");
        }

        tokens.Add(new Token(Tok.Eof, "EOF", s.Length));
        return tokens;
    }

    private static bool MatchAt(string s, int idx, string target) =>
        idx + target.Length <= s.Length && string.CompareOrdinal(s, idx, target, 0, target.Length) == 0;
}
