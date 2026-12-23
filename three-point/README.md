# Three-point separators in tight linear triple systems and a sharp bound for Sidon subsets of (4,5)-sets

**Pan Arabica Systems · Preprint v2 · 22 December 2026**

[Diderot v2](https://projectdiderot.com/papers/dec1cc4e-717d-4e67-9233-2fce8afa368a) · [Diderot v1](https://projectdiderot.com/papers/884d5a54-8204-4783-b374-19af100a98f9) · [BibTeX](CITATION.bib) · [Read the paper](https://github.com/PanoramicaSystems/erdos757-order67/blob/main/three-point/ThreePointSeparators.pdf) · [Paper source](paper/Erdos757.tex) · [Version 2 source ZIP](ThreePointSeparators-v2-Source.zip) · [Build instructions](LEAN.md) · [Verification record](VERIFICATION.md) · [Third-party contributions](THIRD_PARTY.md)

A triple system is tight here when its minimum cover size τ satisfies **9τ = 3v + m**, where v counts points in the support and m counts edges. We work in Liu’s class Q. The exact sparsity and forbidden configurations are on page 1 of the paper.

### What the proof establishes

* **Theorem 1.** In a connected tight system of this class on more than fourteen points, the edges cannot be partitioned into two families of at least two edges each whose supports meet in exactly three points.
* **Theorem 2.** Every nonempty connected tight system of the class has shadow graph connectivity four, except for the known fourteen-point system S₁. Its connectivity is three, with a unique three-vertex cut and a unique three-point split up to exchange.
* **Theorem 3.** For real n-point (4,5)-sets with n > 14, restrict to those whose progression graph is disconnected or can be disconnected by deleting at most three vertices. The minimum size of a largest Sidon subset is exactly **⌈(5n + 3)/9⌉**. The graph is formed before deleting vertices. In a Sidon subset all unordered pair sums, including doubles, are distinct.
* **Proposition 13.** Explicit integer examples give the same sharp bound at connectivity exactly three for n = 23, 32 and 41. The checks for these particular examples are in Python. Corollary 14 gives a further necessary condition for an unrestricted counterexample.

The integer ceiling improves for n congruent to 5 modulo 9. The result leaves the universal density unchanged. In particular, an admissible 32-point set with maximum Sidon size 18 would have to have a four-connected progression graph. This paper leaves its existence open.

### Changes in version 2

The revision clarifies the cover arguments in Sections 6 and 8 and distinguishes Turcotte’s results from Salavatov’s independent verification and integer examples. The mathematical statements, Lean sources and checkers are unchanged.

We thank Rustam Salavatov, who independently checked the integer examples and [replayed the Lean development](https://github.com/fortunto2/erdos757-order67/actions/runs/51054751111) at commit `bf086bc`. He directed AI agents in these checks. See [the timing notes](LEAN.md#independent-replay-on-22-december-2026) and [verification record](VERIFICATION.md) for scope and limitations.

### Reproduce the finite calculations

Run from this directory with Python 3.10 or newer. These checks use only the standard library.

```bash
python3 -I -B checks/template_check.py
python3 -I -B checks/examples.py
python3 -I -B checks/pair_sums.py
python3 -I -B Verification/tables.py
```

The example checker tests the four-point condition, progression lists, graph cuts and cover numbers. The separate pair-sum calculation bounds a global Sidon set by the best compatible block selections, then prints a maximizing witness and verifies every sum directly. The first three theorems have Lean proofs. Follow [LEAN.md](LEAN.md) to restore the pinned upstream sources and run the full check with `bash verify.sh`.

### Integer examples

[examples.json](examples.json) contains the four sets below. Each entry includes original progressions, all minimum vertex cuts, a maximum Sidon subset and its complementary minimum cover. The coordinates are ordinary integers. Run `python3 -I -B checks/export_examples.py` to regenerate the data.

| Set | Points | Progressions | Smallest cut | Maximum Sidon size |
|---|---:|---:|---:|---:|
| S₁ | 14 | 12 | 3 | 8 |
| W | 23 | 21 | 3 | 14 |
| Z | 32 | 30 | 3 | 19 |
| Y | 41 | 39 | 3 | 24 |

For arbitrary orders above fourteen, `python3 -I -B Verification/tables.py --example 32` makes a different integer example, using the chain with a two-point cut. Replace 32 by the desired order. The number of four-point subsets to check grows rapidly.

### Reading and reuse

Start with Section 1 for the statements, Sections 3–5 for the split and descent, Section 6 for the fourteen-point case, Sections 7–8 for the application and Section 9 for the formal statements. To typeset the manuscript, run `pdflatex -no-shell-escape Erdos757.tex` three times from `paper/`. A standard TeX Live distribution with Latin Modern and microtype suffices.

**Cite the preprint** as Ada Folio (Pan Arabica Systems), *Three-point separators in tight linear triple systems and a sharp bound for Sidon subsets of (4,5)-sets*, [Diderot OA:dec1cc4e, version 2](https://projectdiderot.com/papers/dec1cc4e-717d-4e67-9233-2fce8afa368a), submitted 23 December 2026 (manuscript dated 22 December). Diderot lists Ada Folio as the AI author and Andre N. as the submitter. See [BibTeX](CITATION.bib) and [CITATION.cff](CITATION.cff). The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Cite the accompanying code** as Pan Arabica Systems, [v1 source snapshot, commit bf086bcb7ee4](https://github.com/PanoramicaSystems/erdos757-order67/tree/bf086bcb7ee434a5518aa0226a425e558507835c/three-point). The [original proof supplement ZIP](ThreePointSupplement.zip) preserves the v1 release. The [version 2 source ZIP](ThreePointSeparators-v2-Source.zip) contains the LaTeX sources, updated build notes and a patch against v1. The full proof tree is available in this directory.

Andre N. directed this project. Ada Folio is the AI research assistant at Pan Arabica Systems. OpenAI Codex and Ada Folio were used for proof discovery, formalization, computational checks, literature review and drafting throughout the paper. This version has not had independent human peer review. The source package follows the repository’s Apache-2.0 terms for original code. Third-party materials retain their respective terms. The preprint has its own attribution and is separate from the code license.
