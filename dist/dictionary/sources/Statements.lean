-- # The dictionary: LaTeX and the Lean it means

-- ```lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.ModEq
import Plaer.Latex.Print
-- ```

-- **This paper defines every shortcut PLAER uses to write Lean as LaTeX, in a form that is easy to inspect.** Every rule PLAER follows when it shows Lean as mathematics is defined here, as Lean, and nowhere else. To trust a formula in any PLAER paper, read this paper: the formula means exactly what these rules say.

-- PLAER uses the rules in both directions. It writes a box's claim as LaTeX, then Lean reads that LaTeX back with these same rules, and the box shows the LaTeX only if Lean gets back exactly the claim, confirmed by Lean's kernel.

-- There are two kinds of rule:

-- - **Reading rules** say how Lean reads the parts every formula is made of: types, names, numbers, brackets, functions applied to arguments, quantifiers and sums. Each is a Lean `syntax` declaration, the LaTeX, with a `macro_rules` that says which Lean it means.
-- - **Definitions** give each symbol, such as $\land$, $\mathbin{\dot{-}}$ or $\binom{n}{k}$, its meaning. Each is one line,

--   `latex_notation monus (a b : ℕ) := a - b as:65 a:65 " \\mathbin{\\dot{-}} " b:66`

--   which defines `monus a b` to be the Lean `a - b`, and lets Lean read the LaTeX `a \mathbin{\dot{-}} b` as it. The numbers say how tightly the symbol binds, so that brackets go where they are needed: `as:65` for the whole form, and `a:65`, `b:66` for its two sides.

-- <!-- cell -->

-- ## Reading rules

-- The number types are written as usual.

-- ```lean
/-- ℕ, ℤ and ℝ, and the type of propositions -/
syntax "\\mathbb{N}" : texTy
syntax "\\mathbb{Z}" : texTy
syntax "\\mathbb{R}" : texTy
syntax "\\mathbf{Prop}" : texTy

macro_rules
  | `(⟪\mathbb{N}⟫ₜ) => `(Nat)
  | `(⟪\mathbb{Z}⟫ₜ) => `(Int)
  | `(⟪\mathbb{R}⟫ₜ) => `(Real)
  | `(⟪\mathbf{Prop}⟫ₜ) => `(Prop)
-- ```

-- A type the paper defines is written by its name, and a function type with its inputs together: $(\mathbb{N}, \mathbb{N}) \to \mathbb{N}$ takes two natural numbers.

-- ```lean
/-- Named types, brackets, and function types -/
syntax "\\operatorname{" ident "}" : texTy
syntax ident : texTy
syntax "(" texTy ")" : texTy
syntax "(" texTy ", " texTy,+ ")" " \\to " texTy : texTy
syntax:25 texTy:26 " \\to " texTy:25 : texTy

macro_rules
  | `(⟪\operatorname{ $x }⟫ₜ) => `($x)
  | `(⟪$x:ident⟫ₜ) => `($x)
  | `(⟪( $t )⟫ₜ) => `(⟪$t⟫ₜ)
  | `(⟪( $t, $ts,* ) \to $out⟫ₜ) => do
    let mut acc ← `(⟪$out⟫ₜ)
    for s in ts.getElems.reverse do
      acc ← `(⟪$s⟫ₜ → $acc)
    `(⟪$t⟫ₜ → $acc)
  | `(⟪$a \to $b⟫ₜ) => `(⟪$a⟫ₜ → ⟪$b⟫ₜ)
-- ```

-- A one-letter variable is written as itself, $x$; a longer name upright, $\operatorname{triangle}$. Numbers are written in digits. $(2 : \mathbb{Z})$ is $2$ as an integer, for a number whose type nothing else in the formula decides, and $(p : \mathbb{Z})$ is the natural number $p$ moved into $\mathbb{Z}$. A function applied to arguments is written $f(a, b)$.

-- ```lean
/-- Names, numbers, brackets, types given, and functions applied -/
syntax:max ident : tex
syntax:max "\\operatorname{" ident "}" : tex
syntax:max num : tex
syntax:max "(" tex ")" : tex
syntax:max "(" tex " : " texTy ")" : tex
syntax:max tex:max "(" tex,+ ")" : tex

macro_rules
  | `(⟪$x:ident⟫) => `($x)
  | `(⟪\operatorname{ $x }⟫) => `($x)
  | `(⟪$n:num⟫) => `($n)
  | `(⟪( $e )⟫) => `(⟪$e⟫)
  | `(⟪( $e : $t )⟫) => `((⟪$e⟫ : ⟪$t⟫ₜ))
  | `(⟪$f( $args,* )⟫) => do
    let args ← args.getElems.mapM fun a => `(⟪$a⟫)
    `(⟪$f⟫ $args*)
-- ```

-- Greek letters can be variables, and type variables.

-- ```lean
/-- α, β and γ -/
syntax:max "\\alpha" : tex
syntax:max "\\beta" : tex
syntax:max "\\gamma" : tex
syntax "\\alpha" : texTy
syntax "\\beta" : texTy
syntax "\\gamma" : texTy

macro_rules
  | `(⟪\alpha⟫) => return Lean.mkIdent `α
  | `(⟪\beta⟫) => return Lean.mkIdent `β
  | `(⟪\gamma⟫) => return Lean.mkIdent `γ
  | `(⟪\alpha⟫ₜ) => return Lean.mkIdent `α
  | `(⟪\beta⟫ₜ) => return Lean.mkIdent `β
  | `(⟪\gamma⟫ₜ) => return Lean.mkIdent `γ
-- ```

-- $\forall x, y \in T,\; P$ means: for all $x$ and $y$ in $T$, $P$. $\exists x \in T,\; P$ means: there is an $x$ in $T$ with $P$. A variable over functions or propositions is written $f : T$ instead of $f \in T$.

-- ```lean
/-- The variables a quantifier binds -/
syntax ident : texName
syntax "\\alpha" : texName
syntax "\\beta" : texName
syntax "\\gamma" : texName
syntax "\\operatorname{" ident "}" : texName

def Dictionary.variable (b : Lean.TSyntax `texName) : Lean.MacroM Lean.Ident :=
  match b with
  | `(texName| $x:ident) => pure x
  | `(texName| \alpha) => pure (Lean.mkIdent `α)
  | `(texName| \beta) => pure (Lean.mkIdent `β)
  | `(texName| \gamma) => pure (Lean.mkIdent `γ)
  | `(texName| \operatorname{ $x }) => pure x
  | _ => Lean.Macro.throwUnsupported
-- ```

-- ```lean
/-- For all, and there is -/
syntax:0 "\\forall " texName,+ " \\in " texTy ",\\; " tex:0 : tex
syntax:0 "\\forall " texName,+ " : " texTy ",\\; " tex:0 : tex
syntax:0 "\\exists " texName,+ " \\in " texTy ",\\; " tex:0 : tex
syntax:0 "\\exists " texName,+ " : " texTy ",\\; " tex:0 : tex

macro_rules
  | `(⟪\forall $xs,* \in $t,\; $p⟫) => do
    let xs ← xs.getElems.mapM Dictionary.variable
    `(∀ ($xs* : ⟪$t⟫ₜ), ⟪$p⟫)

macro_rules
  | `(⟪\forall $xs,* : $t,\; $p⟫) => do
    let xs ← xs.getElems.mapM Dictionary.variable
    `(∀ ($xs* : ⟪$t⟫ₜ), ⟪$p⟫)

macro_rules
  | `(⟪\exists $xs,* \in $t,\; $p⟫) => do
    let xs ← xs.getElems.mapM Dictionary.variable
    let mut acc ← `(⟪$p⟫)
    for x in xs.reverse do
      acc ← `(∃ $x:ident : ⟪$t⟫ₜ, $acc)
    return acc

macro_rules
  | `(⟪\exists $xs,* : $t,\; $p⟫) => do
    let xs ← xs.getElems.mapM Dictionary.variable
    let mut acc ← `(⟪$p⟫)
    for x in xs.reverse do
      acc ← `(∃ $x:ident : ⟪$t⟫ₜ, $acc)
    return acc
-- ```

-- $\sum_{i=0}^{n} f$ is the sum of $f$ over $i = 0, \ldots, n$, and $\prod_{i=0}^{n} f$ the product.

-- ```lean
/-- Sums and products over 0, …, n -/
syntax:67 "\\sum_{" ident "=0}^{" tex:0 "} " tex:67 : tex
syntax:67 "\\prod_{" ident "=0}^{" tex:0 "} " tex:67 : tex

macro_rules
  | `(⟪\sum_{ $i =0}^{ $n } $f⟫) => `(Finset.sum (Finset.range (⟪$n⟫ + 1)) fun $i => ⟪$f⟫)
  | `(⟪\prod_{ $i =0}^{ $n } $f⟫) => `(Finset.prod (Finset.range (⟪$n⟫ + 1)) fun $i => ⟪$f⟫)
-- ```

-- <!-- cell -->

-- ## Definitions

-- ### Logic

-- ```lean
/-- If p, then q -/
latex_notation Dictionary.implies (p q : Prop) := p → q as:25 p:26 " \\implies " q:26
-- ```

-- ```lean
/-- p exactly when q -/
latex_notation Dictionary.iff (p q : Prop) := p ↔ q as:25 p:26 " \\iff " q:26
-- ```

-- ```lean
/-- p or q -/
latex_notation Dictionary.or (p q : Prop) := p ∨ q as:30 p:31 " \\lor " q:30
-- ```

-- ```lean
/-- p and q -/
latex_notation Dictionary.and (p q : Prop) := p ∧ q as:35 p:36 " \\land " q:35
-- ```

-- ```lean
/-- Not p -/
latex_notation Dictionary.not (p : Prop) := ¬p as:40 "\\neg " p:40
-- ```

-- <!-- cell -->

-- ### Comparisons

-- ```lean
/-- Equal -/
latex_notation Dictionary.eq {α : Sort u} (a b : α) := a = b as:50 a:51 " = " b:51
-- ```

-- ```lean
/-- Not equal -/
latex_notation Dictionary.ne {α : Sort u} (a b : α) := a ≠ b as:50 a:51 " \\neq " b:51
-- ```

-- ```lean
/-- Less than -/
latex_notation Dictionary.lt {α : Type} [LT α] (a b : α) := a < b as:50 a:51 " < " b:51
-- ```

-- ```lean
/-- At most -/
latex_notation Dictionary.le {α : Type} [LE α] (a b : α) := a ≤ b as:50 a:51 " \\le " b:51
-- ```

-- ```lean
/-- Greater than -/
latex_notation Dictionary.gt {α : Type} [LT α] (a b : α) := a > b as:50 a:51 " > " b:51
-- ```

-- ```lean
/-- At least -/
latex_notation Dictionary.ge {α : Type} [LE α] (a b : α) := a ≥ b as:50 a:51 " \\ge " b:51
-- ```

-- ```lean
/-- a divides b -/
latex_notation Dictionary.dvd (a b : ℕ) := a ∣ b as:50 a:51 " \\mid " b:51
-- ```

-- ```lean
/-- a and b are congruent modulo n -/
latex_notation Dictionary.modEq (n a b : ℤ) := Int.ModEq n a b as:50 a:51 " \\equiv " b:51 " \\pmod{" n:0 "}"
-- ```

-- <!-- cell -->

-- ### Arithmetic

-- Subtraction and division in $\mathbb{N}$ are not the ordinary ones: subtraction stops at $0$, and division rounds down. They have their own symbols, so they cannot be mistaken for the ordinary ones, which are entries only for types where they are ordinary.

-- ```lean
/-- The types in which subtraction is the ordinary one -/
class Dictionary.OrdinarySub (α : Type) : Prop
-- ```

-- ```lean
instance : Dictionary.OrdinarySub ℤ := ⟨⟩

instance : Dictionary.OrdinarySub ℝ := ⟨⟩
-- ```

-- ```lean
/-- Addition -/
latex_notation Dictionary.add {α : Type} [Add α] (a b : α) := a + b as:65 a:65 " + " b:66
-- ```

-- ```lean
/-- Subtraction, in ℤ and ℝ -/
latex_notation Dictionary.sub {α : Type} [Sub α] [Dictionary.OrdinarySub α] (a b : α) := a - b as:65 a:65 " - " b:66
-- ```

-- ```lean
/-- Subtraction in ℕ, which stops at 0 -/
latex_notation Dictionary.monus (a b : ℕ) := a - b as:65 a:65 " \\mathbin{\\dot{-}} " b:66
-- ```

-- ```lean
/-- Multiplication -/
latex_notation Dictionary.mul {α : Type} [Mul α] (a b : α) := a * b as:70 a:70 " \\cdot " b:71
-- ```

-- ```lean
/-- Division in ℕ, rounded down -/
latex_notation Dictionary.floorDiv (a b : ℕ) := a / b as:max "\\left\\lfloor\\frac{" a:0 "}{" b:0 "}\\right\\rfloor"
-- ```

-- ```lean
/-- Division in ℝ -/
latex_notation Dictionary.div (a b : ℝ) := a / b as:max "\\frac{" a:0 "}{" b:0 "}"
-- ```

-- ```lean
/-- Powers -/
latex_notation Dictionary.pow {α : Type} [HPow α ℕ α] (a : α) (n : ℕ) := a ^ n as:75 a:76 "^{" n:0 "}"
-- ```

-- <!-- cell -->

-- ### Number theory

-- ```lean
/-- p is prime -/
latex_notation Dictionary.prime (p : ℕ) := Nat.Prime p as:max "\\operatorname{Prime}(" p:0 ")"
-- ```

-- ```lean
/-- The number of ways to choose k things from n -/
latex_notation Dictionary.choose (n k : ℕ) := Nat.choose n k as:max "\\binom{" n:0 "}{" k:0 "}"
-- ```

-- <!-- cell -->

-- ### Real functions

-- ```lean
/-- Sine -/
latex_notation Dictionary.sin (x : ℝ) := Real.sin x as:max "\\sin(" x:0 ")"
-- ```

-- ```lean
/-- Cosine -/
latex_notation Dictionary.cos (x : ℝ) := Real.cos x as:max "\\cos(" x:0 ")"
-- ```

-- ```lean
/-- The number π -/
latex_notation Dictionary.pi := Real.pi as:max "\\pi"
-- ```
