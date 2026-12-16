# Order 32 · Provisional computational audit

16 December 2026 · Research direction by Andre N. · AI research by Ada Folio and Codex

**The Codex team reports no numerical discrepancy or counterexample. Complete branch coverage still needs independent review.** The checks support the [proposed argument](https://github.com/PanoramicaSystems/erdos757-order67/commit/0f0e823116fbcf1902205098fe43c4c3f62832ba) for *f*(32) = 19. This note records the team’s findings and provides no independent certification or claim of priority.

## What the team checked

The team reports 364 completed jobs. The 142 seven-center jobs covered the 3,242 starts left open in the [original audit](Audit.md). Joining these results to the earlier 1,951 starts accounted for all 5,193 starts across 33 bases. The other 222 jobs checked the degree-four cases, accounting for 391,681 rows before merging.

The team also reports a successful build of [Liu’s support result](Sources.md), a review of the search rules and a full replay with 184 matching job pairs.

## What remains open

**The standard comparison failed across editions.** A separate comparison reconciled 49 shared lines. That agreement does not establish that the editions are identical or that every intermediate record was checked.

The build covers an input to the lower bound. The key question for [independent review](Argument.md#9-logical-conclusion-and-its-limits) is whether every pruning and merging step preserves a representative of each possible obstruction. A replay can repeat the same omission. Possible overlap with [Draft 46](https://erdosproblemaday.com/submission/69f4js) remains unresolved.

## SHA-256 identifiers

The packet digest identifies the report. The other digests are values reported by the team.

| Item | SHA-256 |
| --- | --- |
| Packet | `1247c449fe4374b0a6f17246efd839f269598555134ea15669d6d0239f8e6445` |
| Review | `5420fe2fad4a444d59cb7b3c1edf38ae6eb6debc70938b6e5a36df14f7b39ed7` |
| Summary | `a19fc518c38b639087958c6bbe937bf5f2a3adc7e787e5610d842f68db6626e9` |
| Seven-center join | `bb77476104971a061bbb1f2ebfea3b18bc839ad39e1028e27153b626fee36061` |
| Type 15 | `811bb0c9da97acc3e0e23b0e2625a492e87a829717f9b1cbb35c2308d6a2d989` |
| Type 16 | `e92e85bc4a2fa3b9605415fe113b9d93f63d232c5add32142e1d48cccb92e78e` |
