# ProofFrontier

[Read the preprint](Preprint.pdf) · [Browse the Lean proofs](Proofs.lean) · [LaTeX source](Preprint.tex)

This collection proves **28 mathematical statements** from [Left to Solve](https://lefttosolve.com/) in Lean 4. The five-page preprint states each result and gives a short argument. Some statements cover special cases of the original MathOverflow questions.

Each identifier in the paper links to its formal statement. For example, search for `S_mo_186227` in the Lean file to find the proof that exactly the two alternating words minimize interval discrepancy among balanced binary words.

## Verify

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env leanchecker --verbose Proofs
```

The project pins Lean 4.33.1 and Mathlib. Each theorem prints its axiom dependencies. The proof file credits the source authors and formalizations. Proof development and writing used OpenAI Codex.
