module

public import Lean
public meta import Lean

public section

/-! # LaTeX, read by Lean

PLAER's LaTeX is a language Lean itself can read. This file only makes room for it: the
syntax categories `tex` (formulas), `texTy` (types) and `texName` (bound variables), and
`⟪ … ⟫`, which reads LaTeX as a Lean term. Every rule of the language, from quantifiers
to `\binom{n}{k}`, is defined in the dictionary paper, `examples/Dictionary/Paper.md`. -/

namespace Plaer.Latex

declare_syntax_cat tex
declare_syntax_cat texTy
/-- A bound variable: `x`, `\alpha`, or `\operatorname{name}`. -/
declare_syntax_cat texName

/-- LaTeX, read as a Lean term. -/
syntax "⟪" tex "⟫" : term
/-- A LaTeX type, read as a Lean type. -/
syntax "⟪" texTy "⟫ₜ" : term

end Plaer.Latex
