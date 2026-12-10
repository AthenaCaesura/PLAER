-- # Blocklet protocols: code distance and protocol distance

-- ```lean
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Dictionary.Statements
-- ```

-- This page follows Appendix A of Litinski, *Blocklet concatenation: Low-overhead fault-tolerant protocols for fusion-based quantum computation* (arXiv:2506.13619). It has three parts:

-- - **A theorem checked by Lean**, about the $[7,1,3]$ example: two error patterns that pass every check of the product code and flip its logical, one of weight $7$ and one of weight $9$. This is where the numbers $7$ and $9$ come from.
-- - **A conjecture**, stated in Lean with no proof: for $L \ge 2$, the protocol distance is $D_L = d_{\rm prod}\, d^{L-2}$, not the concatenated-code distance $d^L$. Nobody has proved it in general.
-- - **Solver results** for small cases, each labeled by the level $L$ and the chain length $T$ that were checked. These support the conjecture at those sizes but do not prove it.

-- For the $[7,1,3]$ code ($d = 3$, $d_{\rm prod} = 7$):

-- | Level $L$ | Concatenated-code distance $d^L$ | Conjectured protocol distance $D_L$ |
-- | --- | --- | --- |
-- | 1 | 3 | 3 |
-- | 2 | 9 | 7 |
-- | 3 | 27 | 21 |
-- | 4 | 81 | 63 |

-- For $L \ge 2$ the ratio is $D_L / d^L = d_{\rm prod}/d^2 = 7/9$. From $L = 2$ on, each concatenation step multiplies both columns by $d = 3$: the protocol loses a factor $7/9$ once, at $L = 2$, and keeps it.

-- ## The [7,1,3] example: where 9 and 7 come from

-- In an $L = 2$ protocol, each blocklet of the $L = 1$ chain becomes a block of $2 \times 7$ blocklets in two layers. The $49$ fusions inside one block (Litinski's B-type layer) connect port $i$ of bottom-layer blocklet $j$ to port $j$ of top-layer blocklet $i$. In one sector (say the $ZZ$ outcomes) an error on this layer is a $7 \times 7$ pattern $E$ of flipped bits, row $j$, column $i$.

-- The checks that read this layer are the **product code** of the $[7,1,3]$ code: parities $u^\top E\, v$ for $(u, v)$ in $H \otimes H$, $H \otimes L$ and $L \otimes H$. Its logical is $L \otimes L$. Here $H$ and $L$ are the parity-check matrix and logical of the $[7,1,3]$ code, Eqs. (1) and (2) of the paper:

-- ```lean
/-- The [7,1,3] parity-check matrix, Eq. (1) of the paper -/
def BlockletDistance.hamming : Fin 3 → Fin 7 → ZMod 2 :=
  ![![1, 1, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0], ![0, 1, 0, 1, 0, 1, 1]]

/-- The [7,1,3] logical operator, Eq. (2) of the paper -/
def BlockletDistance.logical : Fin 7 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 1]

/-- The parity u ⊗ v of a 7 × 7 pattern of flipped bits
Row j is bottom-layer blocklet j; column i is its port i, which is fused to top-layer blocklet i. -/
def BlockletDistance.tensorParity (u v : Fin 7 → ZMod 2) (E : Fin 7 × Fin 7 → ZMod 2) : ZMod 2 :=
  ∑ x : Fin 7 × Fin 7, u x.1 * v x.2 * E x

/-- E flips none of the product-code checks H ⊗ H, H ⊗ L and L ⊗ H -/
def BlockletDistance.PassesProductChecks (E : Fin 7 × Fin 7 → ZMod 2) : Prop :=
  (∀ a b : Fin 3,
    BlockletDistance.tensorParity (BlockletDistance.hamming a) (BlockletDistance.hamming b) E = 0) ∧
  (∀ a : Fin 3,
    BlockletDistance.tensorParity (BlockletDistance.hamming a) BlockletDistance.logical E = 0) ∧
  ∀ b : Fin 3,
    BlockletDistance.tensorParity BlockletDistance.logical (BlockletDistance.hamming b) E = 0

/-- E flips the product-code logical L ⊗ L -/
def BlockletDistance.FlipsProductLogical (E : Fin 7 × Fin 7 → ZMod 2) : Prop :=
  BlockletDistance.tensorParity BlockletDistance.logical BlockletDistance.logical E = 1

/-- The number of flipped bits -/
def BlockletDistance.weight {β : Type} [Fintype β] (e : β → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x => e x ≠ 0).card
-- ```

-- The two error patterns of Fig. 32 of the paper, drawn as $7 \times 7$ grids (● is a flipped bit):

-- ```text
--    E ⊗ E, Fig. 32a (weight 9)        E_prod, Fig. 32b (weight 7)
--        column i                          column i
--        0 1 2 3 4 5 6                     0 1 2 3 4 5 6
--  row 0 ● ● · · · · ●               row 0 ● · · · · · ·
--      1 ● ● · · · · ●                   1 · ● · · · · ·
--      2 · · · · · · ·                   2 · · ● · · · ·
--      3 · · · · · · ·                   3 · · · ● · · ·
--      4 · · · · · · ·                   4 · · · · ● · ·
--      5 · · · · · · ·                   5 · · · · · ● ·
--      6 ● ● · · · · ●                   6 · · · · · · ●
-- ```

-- **Weight 9.** $E \otimes E$ with $E = L$, the weight-$3$ logical: $E \otimes E(j, i) = L_j L_i$. Every check reads it as a product of two parities, for example $H_a (L L^\top) H_b^\top = (H_a L^\top)(L H_b^\top) = 0$, and the logical reads $(L L^\top)^2 = 3^2 \equiv 1$. It is the lowest-weight logical error of the concatenated $[49,1,9]$ code, of weight $d^2 = 9$.

-- **Weight 7.** $E_{\rm prod}$ is one flip in each code block, on the diagonal. The checks read $H_a H_b^\top$, $H_a L^\top$ and $L H_b^\top$, all even: the rows of $H$ overlap pairwise in an even number of positions, and $L$ commutes with every stabilizer. The logical reads $L L^\top = |L| = 3 \equiv 1$. The concatenated code would reject this pattern, because its checks $1 \otimes H$ see each row separately, and a single flip in a row is odd. The product code has $H \otimes H$ in place of $1 \otimes H$, so it cannot.

-- ```lean
/-- E_prod: one flip in each code block (Fig. 32b) -/
def BlockletDistance.Eprod : Fin 7 × Fin 7 → ZMod 2 := fun x => if x.1 = x.2 then 1 else 0

/-- E ⊗ E with E the weight-3 logical (Fig. 32a) -/
def BlockletDistance.EE : Fin 7 × Fin 7 → ZMod 2 :=
  fun x => BlockletDistance.logical x.1 * BlockletDistance.logical x.2

/-- Both patterns are undetected logical errors of the [7,1,3] product code, of weights 7 and 9 -/
def BlockletDistance.witness_statement : Prop :=
  BlockletDistance.weight BlockletDistance.Eprod = 7 ∧
    BlockletDistance.PassesProductChecks BlockletDistance.Eprod ∧
    BlockletDistance.FlipsProductLogical BlockletDistance.Eprod ∧
  BlockletDistance.weight BlockletDistance.EE = 9 ∧
    BlockletDistance.PassesProductChecks BlockletDistance.EE ∧
    BlockletDistance.FlipsProductLogical BlockletDistance.EE
-- proof: proofs/Witness.lean BlockletDistance.Proofs.witness
-- ```

-- The proof evaluates all $9 + 3 + 3$ check parities and the logical parity for each pattern, and counts the flipped bits. So $d_{\rm prod} \le 7$ for the $[7,1,3]$ code.

-- What this theorem does **not** show: that no product-code error lighter than $7$ exists, or that no error mixing several layers of the full protocol is lighter. The paper found $d_{\rm prod} = 7$ by numerical search. For the full $L = 2$ protocol, the exact solver below finds distance exactly $7$ at every chain length it checked; at $T = 1$ its weight-$7$ witness is a pattern of this kind, one flip in each row and each column of one B-type layer.

-- ## Blocklets are encoded Bell pairs

-- A **blocklet** of an $[n,k,d]$ code is a $2n$-qubit stabilizer state: a Bell pair in which both qubits are encoded in the code. Its stabilizers are $S \otimes 1$ and $1 \otimes S$ for every stabilizer $S$ of the code, and $\bar X_a \otimes \bar X_a$ and $\bar Z_a \otimes \bar Z_a$ for every logical pair. The bottom half is the input side and the top half the output side.

-- A **protocol** is a network of blocklets joined by Bell fusions. Each fusion measures $XX$ and $ZZ$ on two ports and gives two outcome bits. The $L = 1$ protocol is a chain of $T$ blocklets, top half of one fused to bottom half of the next. One **concatenation step** replaces every blocklet by $2n$ blocklets in two layers, with port $i$ of bottom-layer blocklet $j$ fused to port $j$ of top-layer blocklet $i$, and every fusion by $n$ fusions. The two-layer block is itself an encoded Bell pair, of the once-concatenated code, which is why the recursion works. (The analysis notes prove this as Theorem A, and check it by computer at $L = 2$ and $3$ for all four codes.)

-- The model below states this in Lean. It is the same model as the solver's (`blocklets.py`). Pauli operators are written as their $X$ and $Z$ parts over $\mathbb{F}_2$; signs are dropped, as they do not affect which outcome flips are detected.

-- ```lean
/-- A Pauli operator on qubits labelled by α: its X part and its Z part, over 𝔽₂ (signs dropped) -/
abbrev BlockletDistance.Pauli (α : Type) : Type := α → ZMod 2 × ZMod 2

/-- The Pauli operator written as a string of I, X, Y and Z, on qubits 0, 1, 2, … -/
def BlockletDistance.pauli (s : String) : BlockletDistance.Pauli ℕ := fun j =>
  match s.toList[j]? with
  | some 'X' => (1, 0)
  | some 'Y' => (1, 1)
  | some 'Z' => (0, 1)
  | _ => (0, 0)

/-- An [n,k,d] base code
Its stabilizer generators, its k logical pairs (X̄, Z̄), its distance d, and the product-code distance
d_prod that the paper reports for it. -/
structure BlockletDistance.BaseCode where
  n : ℕ
  d : ℕ
  dprod : ℕ
  stabilizers : List (BlockletDistance.Pauli ℕ)
  logicals : List (BlockletDistance.Pauli ℕ × BlockletDistance.Pauli ℕ)
-- ```

-- The four base codes of the paper, with the values of $d_{\rm prod}$ it reports: $4 = d^2$ for $[4,2,2]$ and $[6,4,2]$, and $5$ and $7$, below $d^2 = 9$, for $[5,1,3]$ and $[7,1,3]$.

-- ```lean
/-- The [7,1,3] code -/
def BlockletDistance.code713 : BlockletDistance.BaseCode where
  n := 7
  d := 3
  dprod := 7
  stabilizers := ["XXXXIII", "IIXXXXI", "IXIXIXX", "ZZZZIII", "IIZZZZI", "IZIZIZZ"].map BlockletDistance.pauli
  logicals := [(BlockletDistance.pauli "XXIIIIX", BlockletDistance.pauli "ZZIIIIZ")]

/-- The [5,1,3] code -/
def BlockletDistance.code513 : BlockletDistance.BaseCode where
  n := 5
  d := 3
  dprod := 5
  stabilizers := ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"].map BlockletDistance.pauli
  logicals := [(BlockletDistance.pauli "XXXXX", BlockletDistance.pauli "ZZZZZ")]

/-- The [4,2,2] code -/
def BlockletDistance.code422 : BlockletDistance.BaseCode where
  n := 4
  d := 2
  dprod := 4
  stabilizers := ["XXXX", "ZZZZ"].map BlockletDistance.pauli
  logicals := [(BlockletDistance.pauli "XXII", BlockletDistance.pauli "ZIZI"),
               (BlockletDistance.pauli "XIXI", BlockletDistance.pauli "ZZII")]

/-- The [6,4,2] code -/
def BlockletDistance.code642 : BlockletDistance.BaseCode where
  n := 6
  d := 2
  dprod := 4
  stabilizers := ["XXXXXX", "ZZZZZZ"].map BlockletDistance.pauli
  logicals := [(BlockletDistance.pauli "XXIIII", BlockletDistance.pauli "IZIIIZ"),
               (BlockletDistance.pauli "XIXIII", BlockletDistance.pauli "IIZIIZ"),
               (BlockletDistance.pauli "XIIXII", BlockletDistance.pauli "IIIZIZ"),
               (BlockletDistance.pauli "XIIIXI", BlockletDistance.pauli "IIIIZZ")]
-- ```

-- A port is a triple (blocklet, side, position), with side $0$ the bottom half and side $1$ the top half. A protocol lists its blocklets, its fusions, and its open ports: the input face, then the output face.

-- ```lean
/-- A port: (blocklet, side, position); side 0 is the bottom (input) half, side 1 the top (output) half -/
abbrev BlockletDistance.Port : Type := ℕ × ℕ × ℕ

/-- A protocol: the number of blocklets, the fused port pairs, and the open ports (input face, then output face) -/
structure BlockletDistance.Protocol where
  blocklets : ℕ
  fusions : List (BlockletDistance.Port × BlockletDistance.Port)
  boundary : List BlockletDistance.Port

/-- The L = 1 protocol: a chain of T blocklets, each top port fused to the matching bottom port of the next -/
def BlockletDistance.chain (n T : ℕ) : BlockletDistance.Protocol where
  blocklets := T
  fusions := (List.range (T - 1)).flatMap fun t => (List.range n).map fun j => ((t, 1, j), (t + 1, 0, j))
  boundary := (List.range n).map (fun j => (0, 0, j)) ++ (List.range n).map (fun j => (T - 1, 1, j))

/-- One concatenation step
Blocklet b becomes bottom-layer blocklets 2nb + j and top-layer blocklets 2nb + n + i; port i of bottom
blocklet j is fused to port j of top blocklet i. Each old fusion becomes n fusions, and each open port n
open ports. -/
def BlockletDistance.concatenate (n : ℕ) (P : BlockletDistance.Protocol) : BlockletDistance.Protocol where
  blocklets := P.blocklets * (2 * n)
  fusions :=
    ((List.range P.blocklets).flatMap fun b => (List.range n).flatMap fun j => (List.range n).map fun i =>
      ((b * (2 * n) + j, 1, i), (b * (2 * n) + n + i, 0, j))) ++
    P.fusions.flatMap fun f =>
      let pq := if f.1.2.1 = 1 then f else (f.2, f.1)
      (List.range n).map fun m =>
        ((pq.1.1 * (2 * n) + n + pq.1.2.2, 1, m), (pq.2.1 * (2 * n) + pq.2.2.2, 0, m))
  boundary := P.boundary.flatMap fun p =>
    (List.range n).map fun m =>
      if p.2.1 = 0 then (p.1 * (2 * n) + p.2.2, 0, m) else (p.1 * (2 * n) + n + p.2.2, 1, m)

/-- The level-L protocol of chain length T: the chain, concatenated L − 1 times -/
def BlockletDistance.protocol (C : BlockletDistance.BaseCode) (L T : ℕ) : BlockletDistance.Protocol :=
  (BlockletDistance.concatenate C.n)^[L - 1] (BlockletDistance.chain C.n T)
-- ```

-- Lean evaluates the model's size for $[7,1,3]$ at $L = 2$, $T = 3$: $42$ blocklets, $245$ fusions and $98$ open ports, the same as the solver run below.

-- ```lean
example : (BlockletDistance.protocol BlockletDistance.code713 2 3).blocklets = 42 ∧
    (BlockletDistance.protocol BlockletDistance.code713 2 3).fusions.length = 245 ∧
    (BlockletDistance.protocol BlockletDistance.code713 2 3).boundary.length = 98 := by
  decide +kernel
-- ```

-- ## Protocol distance

-- The blocklets' stabilizers decide which parities of fusion outcomes are fixed. The input and output faces carry the level-$L$ concatenated code, which is assumed perfectly encoded.

-- ```lean
/-- A Pauli operator on n qubits, placed on one side of blocklet b -/
def BlockletDistance.place (b side : ℕ) (s : BlockletDistance.Pauli ℕ) :
    BlockletDistance.Pauli BlockletDistance.Port :=
  fun p => if p.1 = b ∧ p.2.1 = side then s p.2.2 else 0

/-- The blocklet stabilizers: S ⊗ 1 and 1 ⊗ S for each code stabilizer S, and X̄ ⊗ X̄ and Z̄ ⊗ Z̄ for each logical pair -/
def BlockletDistance.blockletStabilizers (C : BlockletDistance.BaseCode) (P : BlockletDistance.Protocol) :
    Set (BlockletDistance.Pauli BlockletDistance.Port) :=
  {g | ∃ b < P.blocklets,
    (∃ s ∈ C.stabilizers, g = BlockletDistance.place b 0 s ∨ g = BlockletDistance.place b 1 s) ∨
    ∃ lg ∈ C.logicals, g = BlockletDistance.place b 0 lg.1 + BlockletDistance.place b 1 lg.1 ∨
      g = BlockletDistance.place b 0 lg.2 + BlockletDistance.place b 1 lg.2}

/-- Stabilizer generators of the code concatenated l + 1 times
Level l + 1 has each code stabilizer on each block of n qubits, and each level-l stabilizer with qubit q
replaced by a logical operator of block q. -/
def BlockletDistance.faceStabilizers (C : BlockletDistance.BaseCode) : ℕ → List (BlockletDistance.Pauli ℕ)
  | 0 => C.stabilizers
  | l + 1 =>
    ((List.range (C.n ^ (l + 1))).flatMap fun q => C.stabilizers.map fun s =>
        fun f => if f / C.n = q then s (f % C.n) else 0) ++
    C.logicals.flatMap fun lg => (BlockletDistance.faceStabilizers C l).map fun s =>
        fun f => (s (f / C.n)).1 • lg.1 (f % C.n) + (s (f / C.n)).2 • lg.2 (f % C.n)

/-- A face operator, placed on the open ports from position `start` of the boundary list -/
def BlockletDistance.onBoundary (P : BlockletDistance.Protocol) (start : ℕ) (s : BlockletDistance.Pauli ℕ) :
    BlockletDistance.Pauli BlockletDistance.Port :=
  fun p => if start ≤ P.boundary.idxOf p then s (P.boundary.idxOf p - start) else 0

/-- The face stabilizers: the level-L concatenated code on the input face and on the output face -/
def BlockletDistance.faceGroup (C : BlockletDistance.BaseCode) (L : ℕ) (P : BlockletDistance.Protocol) :
    Set (BlockletDistance.Pauli BlockletDistance.Port) :=
  {g | ∃ s ∈ BlockletDistance.faceStabilizers C (L - 1),
    g = BlockletDistance.onBoundary P 0 s ∨ g = BlockletDistance.onBoundary P (C.n ^ L) s}
-- ```

-- A parity of fusion outcomes is a **check** when the fusion operators it multiplies are a product of blocklet stabilizers and face stabilizers: its value is fixed, so flipping it is detected. It reads a **logical membrane** when they are a product of blocklet stabilizers and an operator on the faces that commutes with every face stabilizer but is not a check: its value is a logical measurement outcome, and flipping it is a logical error.

-- ```lean
/-- The fusion-outcome bits: bit (i, 0) is the XX outcome of fusion i, and (i, 1) its ZZ outcome -/
abbrev BlockletDistance.Bits (P : BlockletDistance.Protocol) : Type := Fin P.fusions.length × Fin 2

/-- The product of the fusion operators whose outcomes the parity r adds up -/
def BlockletDistance.fusionProduct (P : BlockletDistance.Protocol) (r : BlockletDistance.Bits P → ZMod 2) :
    BlockletDistance.Pauli BlockletDistance.Port :=
  ∑ x : BlockletDistance.Bits P, r x • fun p =>
    if p = (P.fusions.get x.1).1 ∨ p = (P.fusions.get x.1).2 then (if x.2 = 0 then (1, 0) else (0, 1)) else 0

/-- r is a check: its fusion operators are a product of blocklet and face stabilizers -/
def BlockletDistance.IsCheck (C : BlockletDistance.BaseCode) (L : ℕ) (P : BlockletDistance.Protocol)
    (r : BlockletDistance.Bits P → ZMod 2) : Prop :=
  BlockletDistance.fusionProduct P r ∈
    Submodule.span (ZMod 2) (BlockletDistance.blockletStabilizers C P ∪ BlockletDistance.faceGroup C L P)

/-- r reads a logical membrane
Its fusion operators are blocklet stabilizers times an operator Q on the faces that commutes with every
face stabilizer, and r is not a check. -/
def BlockletDistance.IsMembrane (C : BlockletDistance.BaseCode) (L : ℕ) (P : BlockletDistance.Protocol)
    (r : BlockletDistance.Bits P → ZMod 2) : Prop :=
  ¬ BlockletDistance.IsCheck C L P r ∧
  ∃ g ∈ Submodule.span (ZMod 2) (BlockletDistance.blockletStabilizers C P),
  ∃ Q : BlockletDistance.Pauli BlockletDistance.Port,
    (∀ p, p ∉ P.boundary → Q p = 0) ∧ BlockletDistance.fusionProduct P r = g + Q ∧
    ∀ s ∈ BlockletDistance.faceGroup C L P,
      ∑ i : Fin P.boundary.length,
        ((Q P.boundary[i]).1 * (s P.boundary[i]).2 + (Q P.boundary[i]).2 * (s P.boundary[i]).1) = 0
-- ```

-- The **protocol distance** is the minimum weight of a fusion-outcome error that passes every check and flips a logical membrane.

-- ```lean
/-- e is an undetected logical error: it flips no check and flips some logical membrane -/
def BlockletDistance.UndetectedLogical (C : BlockletDistance.BaseCode) (L : ℕ) (P : BlockletDistance.Protocol)
    (e : BlockletDistance.Bits P → ZMod 2) : Prop :=
  (∀ r, BlockletDistance.IsCheck C L P r → ∑ x, r x * e x = 0) ∧
  ∃ r, BlockletDistance.IsMembrane C L P r ∧ ∑ x, r x * e x = 1

/-- The protocol distance: the least weight of an undetected logical error of the level-L, length-T protocol -/
noncomputable def BlockletDistance.protocolDistance (C : BlockletDistance.BaseCode) (L T : ℕ) : ℕ :=
  sInf {w | ∃ e : BlockletDistance.Bits (BlockletDistance.protocol C L T) → ZMod 2,
    BlockletDistance.UndetectedLogical C L (BlockletDistance.protocol C L T) e ∧ BlockletDistance.weight e = w}
-- ```

-- ## The conjecture

-- The faces of a level-$L$ protocol carry the concatenated code, of distance $d^L$. The protocol can have a smaller distance, because B-type layers are checked only by the product code. Litinski conjectures that this costs exactly one factor $d_{\rm prod}/d^2$, at $L = 2$, and nothing more:

-- ```lean
/-- Litinski's distance conjecture
For each of the paper's four base codes, every level L ≥ 2 and every chain length T ≥ 1, the protocol
distance is d_prod · d^(L − 2). Open: no proof is attached. -/
def BlockletDistance.distance_conjecture : Prop :=
  ∀ C : BlockletDistance.BaseCode, ∀ L T : ℕ,
    (C = BlockletDistance.code422 ∨ C = BlockletDistance.code513 ∨
      C = BlockletDistance.code642 ∨ C = BlockletDistance.code713) ∧ L ≥ 2 ∧ T ≥ 1 →
    BlockletDistance.protocolDistance C L T = C.dprod * C.d ^ (L - 2)
-- ```

-- The paper states it for any $[n,k,d]$ code; here it is stated for the four codes whose $d_{\rm prod}$ the paper gives. Errors of weight $d_{\rm prod}\, d^{L-2}$ come from an explicit construction: each concatenation step replaces every flipped bit of a minimal error by a weight-$d$ logical pattern of its $n$ refined fusions (Fig. 32c, d of the paper). The solver checked these errors against every check at $L = 3$ and $4$; a proof that they pass every check at every $L$ is not written out either. The harder, open part is the lower bound: that no error, including one spread over many layers and levels, is lighter.

-- ## What the solver checked

-- The solver in `analysis/` builds the same model and finds the exact distance of one protocol: a witness at weight $w$, checked against every check and membrane, and a SAT proof that no undetected logical error of weight $w - 1$ exists. Each result holds only for the level $L$ and chain lengths $T$ listed.

-- | Code | $L$ | Chain lengths $T$ | Conjectured | Solver result |
-- | --- | --- | --- | --- | --- |
-- | $[7,1,3]$ | 2 | 1 to 8 | 7 | exactly 7 |
-- | $[5,1,3]$ | 2 | 1 to 6 | 5 | exactly 5 |
-- | $[4,2,2]$ | 2 | 1, 2, 3, 5 | 4 | exactly 4 |
-- | $[6,4,2]$ | 2 | 1, 2, 3 | 4 | exactly 4 |
-- | $[4,2,2]$ | 3 | 1, 2, 3 | 8 | exactly 8 |
-- | $[6,4,2]$ | 3 | 1 | 8 | exactly 8 |
-- | $[5,1,3]$ | 3 | 1 | 15 | exactly 15 |
-- | $[7,1,3]$ | 3 | 1, 2 | 21 | at most 21; lower bound not finished |
-- | $[4,2,2]$ | 4 | 1, 2 | 16 | at most 16; lower bound not finished |

-- Re-run for this page: `python3 run.py 713 2 3` reports exact distance $7$ with a verified witness, for $[7,1,3]$ at $L = 2$, $T = 3$ ($245$ fusions, $490$ outcome bits, $162$ independent checks, $2$ membranes; about one second).

-- At $L = 2$, for $[7,1,3]$, $[5,1,3]$ and $[4,2,2]$, the chain lengths checked reach $d_{\rm prod} + 1$; an error lighter than $T$ must leave some time step untouched, which is what an argument for all $T$ would use. That argument is not written out (the pumping lemma T′ below), so even $L = 2$ is proved only for the chain lengths in the table.

-- ## What is open

-- The analysis notes reduce the general lower bound to three lemmas, none of them proved:

-- - **B′, bookkeeping.** Every check and membrane of the level-$L$ protocol, restricted to one bundle of fusions or one block, depends on that bundle or block only through a fixed small set of parities.
-- - **Γ, mixed configurations.** Inside one level of encoded blocklet, errors that mix encoded-fusion flips with blocklet faults cannot be cheaper than the pure ones. Counting each blocklet fault by its cost alone fails: it gives only $D_L \ge (d_{\rm prod}/d)\, D_{L-1}$, which for $[7,1,3]$ at $L = 3$ is $16\tfrac{1}{3}$, not $21$.
-- - **T′, pumping.** A minimal error fits in a bounded time window, so the small-$T$ results extend to all $T$.

-- The natural route to Γ was an induction over the concatenation tree, keeping a bounded state for each node. For $[5,1,3]$ a measurement rules that route out. At level $3$, the checks of a parent block read $24$ dimensions of a level-$2$ child's $50$-dimensional class space, and those $24$ dimensions are not inside the $10$-dimensional local state the induction keeps. They are the child's internal-face class, of dimension $n^m - k^m = 24, 124, 624$ at $m = 2, 3, 4$: it grows without bound. This rules out that one induction, not every finite-state argument. A different decomposition, an additive dual certificate, or an induction on $D_L$ directly are still possible. The general lower bound is open.
