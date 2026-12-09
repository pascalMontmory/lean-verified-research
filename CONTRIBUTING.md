# Contributing

Changes should keep the exact formal statements, their stated scope and the
verification evidence aligned. Please identify the theorem or file concerned,
explain the mathematical change, and include relevant references and assumptions.

## Proof changes

1. Use the pinned Lean and Mathlib versions. Discuss toolchain upgrades as a
   separate change so that their effect on the complete collection can be reviewed.
2. Add every new theorem to `lean/declarations.json`, `lean/Audit.lean` and its
   domain catalogue. New modules must be reachable from the relevant library root.
3. Keep proofs free of `sorry`, `admit`, `native_decide`, additional axioms and
   kernel-checking bypasses. The permitted axiom set is `propext`,
   `Classical.choice` and `Quot.sound`.
4. Run `python3 scripts/verify.py` and `python3 timestamps/check_integrity.py`
   from the repository root. Describe the result and any change in scope in the
   pull request. A successful inventory preflight alone is not a Lean proof check.
5. Update publication hashes, provenance and catalogues when their referenced
   source files change. Keep the historical timestamp pieces unchanged; update
   their correspondence index so that they are never attributed to new bytes.

## Documentation and attribution

State hypotheses and limitations explicitly. Distinguish a checked theorem from
an interpretation of it, and finite verification from a universal result. Cite
prior work and disclose relevant tool assistance. Keep the English and French
entry pages consistent when changing counts, scope or reproduction instructions.

The existing timestamp receipts and source metadata are historical records.
Corrections should be documented without rewriting those records or implying an
earlier publication date. This repository’s initial publication does not grant
a blanket reuse licence; consult [ATTRIBUTION.md](ATTRIBUTION.md).
