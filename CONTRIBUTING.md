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

Present the main results of every scientific page in rendered mathematics,
using `$...$` inline and either `$$` display blocks or fenced `math` blocks.
See [GitHub's mathematical-expression syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions).
Keep code identifiers and commands in code spans. Avoid `\(...\)` and `\[...\]`
as Markdown delimiters. Use `\vert` for a vertical bar in a table cell.

For each displayed result, give its hypotheses, explain the notation, link to
the exact Lean declaration and state any material limitation. Label definitions,
conditional implications, counterexamples and finite computations distinctly.
Keep the exhaustive declaration catalogue available. A notation-only edit is
not a new theorem. See [the scope and witness guide](docs/proof-scope.md).

After updating checked sources, the verification receipt or a project guide,
run `python3 tools/render_markdown.py`, then `python3 tools/render_markdown.py --check`.
This refreshes the complete source companions, folder READMEs and readable logs.
The CI checks these copies before starting a new compilation. Do not edit the
generated copies independently of their sources.

The existing timestamp receipts and source metadata are historical records.
Corrections should be documented without rewriting those records or implying an
earlier publication date.

Original code contributions are accepted under Apache-2.0; original explanatory
documentation and illustrations under CC BY 4.0, according to [LICENSING.md](LICENSING.md).
Submit only material you are entitled to contribute under those terms. Identify
third-party material and retain its applicable notices and terms; discuss any
licence exception before inclusion. Attribution and scientific provenance remain
required as described in [ATTRIBUTION.md](ATTRIBUTION.md).
