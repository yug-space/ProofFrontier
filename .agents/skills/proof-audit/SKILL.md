---
name: proof-audit
description: Audit a Lean claim against its source, theorem dependencies and reproducible kernel replay.
---

Read the source statement including local notation, domains, definitions, imports and typeclass assumptions. Check the actual elaborated type against the intended conjecture. A text hash alone cannot establish equivalence.

Run the applicable verifier from the repository root. Inspect changed proof files for unsound shortcuts or assumptions replacing the target. Check each exported declaration with `#print axioms` and replay new modules with `leanchecker`. The standard allowlist here is propext, Classical.choice and Quot.sound.

Keep source hashes and receipts with the proof. Track known proofs with attribution. Label a bounded result, conditional result or a theorem with different quantifiers as partial. Publish a full resolution only after checking both directions of the translation and verifying the original target.
