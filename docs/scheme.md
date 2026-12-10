# The PLAER scheme

This is what a PLAER paper is. Every paper follows it, whoever writes it, a
person or an agent. `python plaer.py` checks every paper against it whenever the
paper is opened or built, and refuses one that breaks a rule, saying which.

## Working with a paper

There is one command, `python plaer.py`:

| Command | What it does |
| --- | --- |
| `python plaer.py new Primes --title "Facts about primes"` | Creates the paper `examples/Primes/`, registers it with Lean, and opens it. |
| `python plaer.py open examples/Primes` | Opens the paper: the page where its Lean is edited, with **Edit Lean**, and its proofs are checked, with the play buttons. |
| `python plaer.py build examples/Primes` | Makes the paper's read-only copy, `dist/primes/index.html`, for sharing. The copy says at its top that it is read-only. |
| `python plaer.py check examples/Primes` | Checks the paper follows this scheme, without running Lean. |

To show someone a paper they can work on, give them the address `open` prints,
never the `dist/` copy.

## The rules

1. **A paper is a folder** `examples/<Name>/`, where `<Name>` is capitalized,
   such as `Primes`. It is the paper's Lean module name.
2. **It is registered with Lean** in `lakefile.toml`. `plaer.py new` does this.
3. **It holds `Paper.md`**, the one file you write: HTML cells, where Markdown
   and `$math$` also work, and Lean cells, ` ```lean ` blocks. An HTML cell
   with a script or a style runs in its own sandboxed frame. `Statements.lean`
   is generated from it, line for line; never edit it.
4. **The first Lean block holds the imports**, and nothing else comes before
   them.
5. **It imports `Dictionary.Statements`**, the
   [dictionary](../examples/Dictionary/Paper.md): the definitions every box's
   LaTeX is read through. (The dictionary itself is the one exception.)
6. **Everything it declares is in its own namespace**: `def Primes.twin`,
   `structure Primes.Pair`. A dictionary entry too: `latex_notation Primes.gcd`.
7. **A claim is a `def … : Prop`.** Papers state claims; they never prove them.
   A `theorem`, an `axiom` or `sorry` in a paper is refused.
8. **Proofs live in `proofs/`**, one or more `.lean` files that import
   `<Name>.Statements`. A claim names each of its proofs on a line under it:
   `-- proof: proofs/Main.lean Primes.Proofs.twin`.
9. **A proof may use only Lean's standard axioms**, `propext`,
   `Classical.choice` and `Quot.sound`. A proof that uses any other fails its
   check.

Rules 1 to 6 and 8 are checked before Lean runs, by
[scripts/scheme.py](../scripts/scheme.py). Rule 7 is checked when Lean compiles
the paper, and rule 9 when a proof is checked.
