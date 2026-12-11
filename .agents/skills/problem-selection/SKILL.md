---
name: problem-selection
description: Choose longstanding open conjectures using primary references, current status and exact Lean declarations.
---

1. Locate the full research entry on Left to Solve. Save the identifier, declaration, imports, revision, solution field and underlying source. Reject solved or pending entries. Inspect the definitions and binder order.
2. Check the original problem database and dated bibliography. Give the reference year and indicate if the date of first formulation is uncertain. For this collection require a reference from 1996 or earlier.
3. Search current papers, discussion and formal proof repositories. Quarantine plausible full claims until checked. Treat specialized variants, reductions and known results separately. Record conflicts.
4. Run `python3 -B Classics/verify.py --skip-lean --live`. This checks saved identifiers and two status records. Independently check newer literature and pending submissions.
5. Add one specific obstruction or a falsifiable approach and a stopping condition to the problem note.
