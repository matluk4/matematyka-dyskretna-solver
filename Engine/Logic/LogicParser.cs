using System.Text;

namespace DiscreteMathSolver.Engine.Logic;

public static class LogicParser
{
    private enum TokenType
    {
        Var, Const, Not, And, Or, Xor, Impl, Iff, LParen, RParen, Eof
    }

    private record Token(TokenType Type, string Text, int Pos);

    public static LogicExpr Parse(string input)
    {
        if (string.IsNullOrWhiteSpace(input))
            throw new FormatException("Pusta formuła logiczna.");

        var tokens = Tokenize(input);
        int idx = 0;

        LogicExpr ParseIff()
        {
            var left = ParseImpl();
            while (tokens[idx].Type == TokenType.Iff)
            {
                idx++;
                var right = ParseImpl();
                left = new LogicBinary(BinaryLogicOp.Iff, left, right);
            }
            return left;
        }

        LogicExpr ParseImpl()
        {
            var left = ParseOr();
            if (tokens[idx].Type == TokenType.Impl)
            {
                idx++;
                var right = ParseImpl(); // right-associative
                return new LogicBinary(BinaryLogicOp.Impl, left, right);
            }
            return left;
        }

        LogicExpr ParseOr()
        {
            var left = ParseAnd();
            while (tokens[idx].Type is TokenType.Or or TokenType.Xor)
            {
                var op = tokens[idx].Type == TokenType.Or ? BinaryLogicOp.Or : BinaryLogicOp.Xor;
                idx++;
                var right = ParseAnd();
                left = new LogicBinary(op, left, right);
            }
            return left;
        }

        LogicExpr ParseAnd()
        {
            var left = ParseNot();
            while (tokens[idx].Type == TokenType.And)
            {
                idx++;
                var right = ParseNot();
                left = new LogicBinary(BinaryLogicOp.And, left, right);
            }
            return left;
        }

        LogicExpr ParseNot()
        {
            if (tokens[idx].Type == TokenType.Not)
            {
                idx++;
                return new LogicNot(ParseNot());
            }
            return ParseAtom();
        }

        LogicExpr ParseAtom()
        {
            var tok = tokens[idx];
            if (tok.Type == TokenType.Var)
            {
                idx++;
                return new LogicVar(tok.Text);
            }
            if (tok.Type == TokenType.Const)
            {
                idx++;
                return new LogicConst(tok.Text == "1");
            }
            if (tok.Type == TokenType.LParen)
            {
                idx++;
                var inner = ParseIff();
                if (tokens[idx].Type != TokenType.RParen)
                    throw new FormatException($"Brak zamykającego nawiasu na pozycji {tokens[idx].Pos + 1}.");
                idx++;
                return inner;
            }
            throw new FormatException($"Nieoczekiwany symbol '{tok.Text}' na pozycji {tok.Pos + 1}.");
        }

        var expr = ParseIff();
        if (tokens[idx].Type != TokenType.Eof)
            throw new FormatException($"Nieoczekiwany znak '{tokens[idx].Text}' na pozycji {tokens[idx].Pos + 1}.");

        return expr;
    }

    private static List<Token> Tokenize(string s)
    {
        var tokens = new List<Token>();
        int i = 0;

        while (i < s.Length)
        {
            char c = s[i];
            if (char.IsWhiteSpace(c)) { i++; continue; }

            if (c is '(' or '[') { tokens.Add(new Token(TokenType.LParen, c.ToString(), i)); i++; continue; }
            if (c is ')' or ']') { tokens.Add(new Token(TokenType.RParen, c.ToString(), i)); i++; continue; }

            // Multi-char operators
            if (MatchAt(s, i, "<->") || MatchAt(s, i, "<=>"))
            {
                tokens.Add(new Token(TokenType.Iff, "<=>", i)); i += 3; continue;
            }
            if (MatchAt(s, i, "->") || MatchAt(s, i, "=>"))
            {
                tokens.Add(new Token(TokenType.Impl, "=>", i)); i += 2; continue;
            }
            if (MatchAt(s, i, "&&"))
            {
                tokens.Add(new Token(TokenType.And, "∧", i)); i += 2; continue;
            }
            if (MatchAt(s, i, "||"))
            {
                tokens.Add(new Token(TokenType.Or, "∨", i)); i += 2; continue;
            }

            // Single-char operators
            switch (c)
            {
                case '~': case '!': case '¬':
                    tokens.Add(new Token(TokenType.Not, "¬", i)); i++; continue;
                case '&': case '∧': case '*': case '^': case '·':
                    tokens.Add(new Token(TokenType.And, "∧", i)); i++; continue;
                case '|': case '∨': case '+':
                    tokens.Add(new Token(TokenType.Or, "∨", i)); i++; continue;
                case '⊕':
                    tokens.Add(new Token(TokenType.Xor, "⊕", i)); i++; continue;
                case '>': case '⇒': case '→':
                    tokens.Add(new Token(TokenType.Impl, "⇒", i)); i++; continue;
                case '=': case '⇔': case '↔': case '≡':
                    tokens.Add(new Token(TokenType.Iff, "⇔", i)); i++; continue;
                case '0': case '⊥':
                    tokens.Add(new Token(TokenType.Const, "0", i)); i++; continue;
                case '1': case '⊤':
                    tokens.Add(new Token(TokenType.Const, "1", i)); i++; continue;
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

                if (lower is "and" or "i" or "oraz")
                    tokens.Add(new Token(TokenType.And, "∧", start));
                else if (lower is "or" or "lub")
                    tokens.Add(new Token(TokenType.Or, "∨", start));
                else if (lower is "not" or "nie")
                    tokens.Add(new Token(TokenType.Not, "¬", start));
                else if (lower is "xor")
                    tokens.Add(new Token(TokenType.Xor, "⊕", start));
                else if (lower is "impl" or "wynika")
                    tokens.Add(new Token(TokenType.Impl, "⇒", start));
                else if (lower is "iff" or "wtw")
                    tokens.Add(new Token(TokenType.Iff, "⇔", start));
                else if (lower is "true" or "prawda")
                    tokens.Add(new Token(TokenType.Const, "1", start));
                else if (lower is "false" or "falsz" or "fałsz")
                    tokens.Add(new Token(TokenType.Const, "0", start));
                else if (lower == "v" && tokens.Count > 0 && tokens[^1].Type is TokenType.Var or TokenType.Const or TokenType.RParen)
                    tokens.Add(new Token(TokenType.Or, "∨", start));
                else
                    tokens.Add(new Token(TokenType.Var, word, start));
                continue;
            }

            throw new FormatException($"Nierozpoznany znak '{c}' na pozycji {i + 1}.");
        }

        tokens.Add(new Token(TokenType.Eof, "EOF", s.Length));
        return tokens;
    }

    private static bool MatchAt(string s, int idx, string target) =>
        idx + target.Length <= s.Length && string.CompareOrdinal(s, idx, target, 0, target.Length) == 0;
}
