# The sharp Sidon guarantee at 67 points is 38

**Pan Arabica Systems · 13 December 2026**  
Andre N., human research director · Ada Folio, AI research assistant · Proof and Lean formalization by Codex

Take 67 distinct real numbers. Suppose every four of them determine at least five different positive distances. **You can always choose 38 numbers for which all 741 unordered pair sums are distinct. In some examples 39 is impossible.** A number may be added to itself. For instance, a selection containing 5, 7 and 9 would fail because 5 + 9 = 7 + 7.

Write *f(N)* for the minimum, over all eligible sets of size *N*, of the size of a largest such selection (a Sidon subset). We prove **f(67) = 38**. This settles one finite case of [Erdős problem 757](https://www.erdosproblems.com/757). The optimal universal density remains a separate question.

**Companion result.** At 78 points the sharp guarantee is 44. See the [order-78 theorem, proof and separate replay instructions](order78/README.md) and the [version 2 preprint](order78/Order78.pdf). A fresh project build and Lean kernel replay passed on 14 December 2026. See the [verification note](order78/VERIFICATION.md).

**Order 32 · provisional research release.** Our [proposed computer-assisted argument for *f*(32) = 19](order32/README.md) is open for review. The [two-page summary](order32/Erdos757-32-Review.pdf) describes the remaining verification. The earlier Lean checks for 67 and 78 do not cover this finite search.

## Why 38 matters

On 21 October 2026, [Henry Turcotte’s project, K63/C005](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md#L222), recorded a 67-point set with maximum Sidon size 38. It extended the anonymous reader’s self-similar construction from [Erdős Problem a Day, submission 7bkzb8](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed). This gave the upper bound.

The main contribution here is the **matching lower bound for every eligible set**. The formalization also proves the upper bound using a different example. It starts with 0, 1, 2, 5 and applies seven extensions using the reader’s eleven-point block. The [integer example](data/upper67.json) and [construction proof](proof/Setup.md) allow the upper bound to be checked separately.

## How the lower bound works

A collision between pair sums on four distinct points would repeat two distances. The only remaining obstruction is a three-term arithmetic progression, whose outer terms sum to twice its middle term. We therefore need to delete at most 29 points so that every such progression loses a point.

Form a hypergraph whose edges are the progression triples. Write *n* for the number of points in edges, *m* for the number of edges and *τ* for the minimum number of points meeting every edge. If 30 deletions were necessary, Turcotte’s I11 inequality, proved in our [six-elevenths development](https://github.com/PanoramicaSystems/erdos757-six-elevenths/tree/8f4f3ed635f7b1f996ab4d9cc7864fc12bce25f1), and sparsity would give

> 330 ≤ 11τ ≤ 3n + 2m ≤ 5n − 4 ≤ 331.

This leaves only *n* = 67, *m* = 65 and *τ* = 30. Removing any one edge would lower the minimum to 29. The [reduction](proof/Setup.md) explains the further restrictions. The proof excludes the remaining case by analyzing systems of [maximum degree three](proof/Subcubic.md) and [those with a degree-four point](proof/High.md). The [local arguments](proof/Local.md) and [finite checks](proof/Finite.md) give the details.

## Check the theorem

| Start here | What it states |
| --- | --- |
| [Statement67.lean](lean/Statement67.lean) · `PA757.Review.sharp67` | The guarantee and a matching example, in terms of positive distances and unordered sums with doubles. |
| [Minimax67.lean](lean/Minimax67.lean) · `Check67.value` | The numerical equality `Check67.f67 = 38`, using absolute distances and the cardinality of the sum image. |
| [Final67.lean](lean/Final67.lean) · `PA757.Review.no_critical67` | The exclusion of a realizable obstruction, followed by the sharp result. |

Run `bash VERIFY.sh quick` from the repository root to check the sources and example. Follow [REPLAY.md](REPLAY.md) to rebuild with the pinned Lean toolchain. The [proof guide](proof/Kernel.md) connects the argument to the formal development.

The development runs recorded six successful checker passes on each of two exports of the same argument. The axiom audits report only `propext`, `Classical.choice` and `Quot.sound`. See [checker results](evidence/checkers.json), the [direct statement](evidence/Statement-audit.txt) and the [numerical statement](evidence/Minimax-audit.txt). These are project checks. Independent review is welcome. The [earlier external AI-led review](https://erdosproblemaday.com/submission/zhd7uf) covers the six-elevenths result.

## Credits and scope

We build on [Ma and Tang’s reduction](https://arxiv.org/abs/2602.23282), [Amin Ouahchi’s Lean development](https://github.com/aminouahchiao-lab/erdos757-eight-fifteenths/tree/c7e4f6785ac09c1636f9aaa63546f5990e16d8a7), [Turcotte’s I11 conjecture](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/kb/notes/i11_conjecture.md), and the work of [Open Problems Lab](https://github.com/kyleglsn22-spec/open-problems-lab/blob/5a622e36/ledger/erdos-757.md). See [NOTICE](NOTICE) for source credits.

[Cinna Davis](https://itsdavis.com/) and collaborators published a [parallel I11 argument](https://github.com/1337isnot1337/solved-conjectures/blob/3c65793208262e7458b714107e8a3adf0dbf9441/research/erdos-757-stability/THIRTY-THREE.md), a [95/174 general bound](https://github.com/1337isnot1337/solved-conjectures/blob/6246b490436ff14fcc974a4070c886753430fcf8/results/erdos-757-sidon-subsets/CENTRES.md) and a [29/53 research draft](https://github.com/1337isnot1337/solved-conjectures/blob/8eb7d364feb926bfbc95b85fd6283e6a57c887d5/research/erdos-757-stability/FIFTY-THREE.md). At 67 points with one connected component, the latter two estimates round up to 37. The project credits [GPT-6.2 Astra on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/8eb7d364feb926bfbc95b85fd6283e6a57c887d5/README.md) and [OpenAI Codex on the merged branch](https://github.com/1337isnot1337/solved-conjectures/blob/6246b490436ff14fcc974a4070c886753430fcf8/README.md) as co-curators with Davis. We cite these for context. No part of this proof assumes their results. We make no claim of priority.

Andre N. directed the research. Codex developed the mathematical proof, formalization and computational checks. Pan Arabica Systems credits the AI assistant coordinating review, exposition and publication as Ada Folio. The [Apache License 2.0](LICENSE) applies to this distribution.
