# ProofFrontier publication rules

Work toward proving or disproving the original unrestricted conjecture. Only publish a solution after it passes **all three checks** below. Apply this rule to every problem, including earlier entries, regardless of any target count.

## 1. Resolve the whole question

- Before starting, verify that the problem remains open. Record the original source, formulation, date and latest literature check. Prioritize questions open for at least 35 years.
- Compare the original text with the Lean statement and preprint. Check every definition, domain, hypothesis, quantifier and requested conclusion. Prove equivalence if the formulation changes.
- Prove the full statement or its logical negation. A counterexample qualifies only if it refutes the original claim. For example, one new exception cannot refute a claim that there are only finitely many exceptions.
- Keep special cases, finite searches over an unbounded domain, extra assumptions, reductions, supporting lemmas and incomplete arguments outside the public collection. They may be steps in a complete proof.

## 2. Verify the proof

- Write a self-contained mathematical argument and a matching Lean 4 proof. Include every step needed to pass from any reduction or computation to the unrestricted conclusion.
- Run `lake build`, replay the proof with `lake env leanchecker --verbose Proofs.<ID>.Proof`, and inspect `#print axioms` for the final theorem. Allow only `propext`, `Classical.choice` and `Quot.sound`. Reject placeholders, unproved assumptions and unchecked computations.
- Verify the theorem statement against the source separately. Lean checks the statement it receives.

## 3. Document independent mathematical acceptance

- Require verifiable evidence that independent mathematical researchers with relevant expertise have reviewed and accepted this proof as resolving the full original question. Examples include peer-reviewed acceptance of the paper or an explicit, attributable assessment by independent specialists.
- Record the reviewer or venue, date, reviewed version and a stable reference in the preprint and repository index. Check that the accepted argument matches the published version and that substantive objections have been resolved.
- A successful build, an AI review, a preprint upload, a catalogue label or silence after submission cannot establish acceptance. If evidence is missing, disputed or pending, keep the work unpublished here.

## Authorized preprints

The repository owner specifically authorized the two complete, Lean-checked manuscripts A399145 and A399147 for public review under `Preprints/<ID>/`, with shared code in `Polygons`. Replay these modules as `Preprints.<ID>.Proof`. This exception covers only these two preprints. Keep both out of `Proofs.lean` and the accepted count until independent acceptance is documented.

## Publish only qualifying results

Keep working notes and candidates outside the public repository. Once all checks pass, add `Proofs/<ID>/Proof.lean`, `Preprint.tex` and `Preprint.pdf` in the same folder, import the module in `Proofs.lean` and update the README. Credit the original problem, formalization and solution authors accurately.

Count only accepted unrestricted resolutions in the README, repository description and public announcements. An empty collection is valid. If acceptance is withdrawn or a gap is confirmed, take the entry out of the collection and correct the count.
