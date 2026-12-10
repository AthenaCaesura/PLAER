-- # Theorems, conjectures, and definitions

-- ```lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Dictionary.Statements
-- ```

-- A paper holds the things Lean has: definitions, and claims. A claim is a conjecture until a proof of it is checked; then it is a theorem. PLAER shows each one in its own kind of box.

-- ## Definition

-- These Lean declarations make a **Definition** box:

-- - `def` (and `abbrev`, `noncomputable def`) that is not a claim: a function, a number, a set, …
-- - `structure` and `class`: a new type whose values are made of named fields.
-- - `inductive`: a new type, or a property, given by the rules that build its values.

-- Each box starts with the name's type, as Lean records it. For a function that is its domain and range: `triangle : ℕ → ℕ` takes a natural number and gives one back. Below it is the definition itself. The $n$-th triangular number is $0 + 1 + \dots + n$:

-- ```lean
/-- Triangular numbers -/
def Basics.triangle (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), i
-- ```

-- A `structure` or `class` box lists its fields and their types. Its type line, $\operatorname{Point} : \mathbf{Type}$, says that `Point` is itself a type, like $\mathbb{N}$.

-- ```lean
/-- A point with natural-number coordinates -/
structure Basics.Point where
  x : ℕ
  y : ℕ
-- ```

-- A `class` is a structure whose values Lean finds by itself. Its fields can include laws: here a monoid is a type with an operation and a unit, where the operation is associative and the unit does nothing. The class has a parameter, the type $\alpha$, named once in its type line.

-- ```lean
/-- A monoid -/
class Basics.Monoid (α : Type) where
  op : α → α → α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)
  unit : α
  op_unit : ∀ a : α, op a unit = a
-- ```

-- An `inductive` box lists the ways to build its values. Here the even numbers are defined by two rules: $0$ is even, and if $n$ is even, so is $n + 2$. Its type, $\operatorname{even} : \mathbb{N} \to \mathbf{Prop}$, says that `even` takes a natural number and gives a proposition: it is a property of numbers.

-- ```lean
/-- Even numbers, by two rules -/
inductive Basics.even : ℕ → Prop
  | zero : Basics.even 0
  | step (n : ℕ) : Basics.even n → Basics.even (n + 2)
-- ```

-- ## Conjecture

-- A `def … : Prop` is a claim: Lean calls it a proposition. Writing it down does not assert it. Until a proof of it is checked, it is a **Conjecture**. Goldbach's conjecture has been checked for every even number up to $4 \times 10^{18}$, but nobody has proved it:

-- ```lean
/-- Goldbach's conjecture -/
def Basics.goldbach : Prop :=
  ∀ n : ℕ, n > 2 ∧ 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
-- ```

-- A conjecture can be false. Euler noticed that $n^2 + n + 41$ is prime for $n = 0, 1, \dots, 39$, but at $n = 40$ it is $41^2$. The proof attached here is wrong, and the second proof file does not exist, so the claim stays a conjecture:

-- ```lean
/-- Euler's prime-generating polynomial -/
def Basics.euler_statement : Prop := ∀ n : ℕ, (n ^ 2 + n + 41).Prime
-- proof: proofs/File.lean Basics.Proofs.euler
-- proof: proofs/Missing.lean Basics.Proofs.euler_missing
-- ```

-- ## Theorem

-- A `-- proof:` line attaches a proof file to a claim. When a play button checks a proof, Lean has proved the claim and the box says **Theorem**. A proof checked in another run, for example when this page was built, says **Proved in another run** beside its play button; press play to check it again.

-- A proof may use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); a check that finds any other axiom fails. A claim can have several proofs. Gauss's formula for the triangular numbers defined above has two, both from that definition:

-- ```lean
/-- Gauss's formula -/
def Basics.gauss_statement : Prop := ∀ n : ℕ, 2 * Basics.triangle n = n * (n + 1)
-- proof: proofs/Gauss.lean Basics.Proofs.gauss_by_induction
-- proof: proofs/Gauss.lean Basics.Proofs.gauss_by_steps
-- ```

-- ## A theorem that assumes a conjecture

-- A proof can never assume a conjecture. To build on one, put it in the claim: "if Goldbach's conjecture holds, then …". The theorem below is then honest about what it rests on, because the assumption is part of what it says:

-- ```lean
/-- If Goldbach is right, 100 is a sum of two primes -/
def Basics.hundred_statement : Prop :=
  Basics.goldbach → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 100
-- proof: proofs/Primes.lean Basics.Proofs.hundred
-- ```

-- ## Lean

-- All other Lean is folded into one **Lean** line, because it matters to Lean, not to the reader. That includes imports (the folded line at the top), `instance` declarations, and quick checks such as `example`. This one gives points a default value, makes $\mathbb{N}$ under $+$ a monoid, and checks that $\operatorname{triangle}(4) = 10$:

-- ```lean
instance : Inhabited Basics.Point := ⟨⟨0, 0⟩⟩

instance : Basics.Monoid ℕ where
  op := (· + ·)
  unit := 0
  op_assoc := Nat.add_assoc
  op_unit := Nat.add_zero

example : Basics.triangle 4 = 10 := by simp [Basics.triangle, Finset.sum_range_succ]
-- ```

-- ## Not allowed in a paper

-- A paper states claims; proofs live in proof files. Lean refuses to build a paper that contains:

-- - a `theorem`, because a `theorem` carries its proof. Write it as a conjecture with a `-- proof:` line; it shows as a theorem once that proof is checked.
-- - an `axiom`, because every proof could then quietly assume it. Write it as a conjecture, and put it in the claims that depend on it, as above.
-- - `sorry`, which would pretend a claim is proved.

-- This sample is not compiled:

-- ```lean ignore
-- theorem Basics.zero_add (n : ℕ) : 0 + n = n := by simp      -- refused: the proof belongs in a proof file
-- axiom Basics.goldbach_holds : Basics.goldbach                -- refused: an unproved assumption
-- def Basics.half : ℕ → ℕ := sorry                            -- refused: sorry
-- ```

-- ## Notation

-- The LaTeX view knows common notation, such as sums, binomial coefficients, and trigonometric functions. Two examples, proved in `proofs/Notation.lean`:

-- ```lean
/-- Pascal's rule -/
def Basics.pascal_statement : Prop :=
  ∀ n k : ℕ, Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1)
-- proof: proofs/Notation.lean Basics.Proofs.pascal

/-- The Pythagorean identity -/
def Basics.sin_cos_statement : Prop := ∀ x : ℝ, Real.sin x ^ 2 + Real.cos x ^ 2 = 1
-- proof: proofs/Notation.lean Basics.Proofs.sin_cos
-- ```
