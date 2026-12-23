# Verification record for versions 1 and 2

22 December 2026 · Pan Arabica Systems

This record distinguishes checks on the mathematical statements from checks on files. All formal checks described below were run by AI agents. No human attestation or journal review is claimed.

## Version 2 and the external replay

Rustam Salavatov independently checked the integer examples and replayed the Lean development at `bf086bc` with AI agents under his direction. His [Lean job](https://github.com/fortunto2/erdos757-order67/actions/runs/51054751111/job/157635602364) passed all 502 modules and isolated controls. All 502 reference object digests matched. The separate kernel check of the closed export of Theorem 1 passed. The [four Python checks](https://github.com/fortunto2/erdos757-order67/actions/runs/51054751111/job/157635603035) passed as well. See [LEAN.md](LEAN.md#independent-replay-on-22-december-2026) for measured times. The external run used the prebuilt Mathlib cache. It did not repeat the auxiliary kernel checks or the cited censuses. The paper has not undergone independent human peer review.

Version 2 changes exposition, references and acknowledgments. All 14 numbered mathematical statements, displayed formulas and arrays match version 1. We reran the four finite checks and regenerated `examples.json` byte for byte. The proof files and verification programs are unchanged. The source ZIP rebuild reproduced the 22-page PDF with the same TeX configuration.

## Version 1 project replay and publication

On 20 December 2026 the clean project run completed at 08:46:48 UTC with exit status zero. Lean replayed all 464 primary modules, 33 application modules and five direct statement modules. Both positive clients and both expected rejections passed in isolation. All 502 public object hashes matched. This run was separate from the source investigation and used the pinned dependency cache.

The PDF retrieved from [Diderot OA:884d5a54, version 1](https://projectdiderot.com/papers/884d5a54-8204-4783-b374-19af100a98f9) matched the GitHub PDF byte for byte. The [original sources and distribution checksums](https://github.com/PanoramicaSystems/erdos757-order67/tree/bf086bcb7ee434a5518aa0226a425e558507835c/three-point) remain available at the commit cited by Diderot. No proof or program was changed in this documentation update.

## What was checked for version 1

1. The independent target in [ExactClient.lean](Lean/ExactClient.lean) explicitly quantifies over finite families of triples, with the order threshold 14, the identity 3v + m = 9τ, disjoint edge families each of size at least two and intersection size three on their supports. Its proof term is an application of `Descent.complete_exclusion`. The reference target and the type of the final theorem were compared at the expression level, including the defining predicates. The conditional version by itself and a version limited to orders greater than 23 both failed the original test, as required.
2. A fresh project build compiled the 393 imported and 71 local primary modules under the pinned compiler with the pinned package cache. All 464 public object files matched the delivered digests. The build gave the same 113 warning headers in 73 imported files as the original investigation. The 15 primary axiom checks passed.
3. We regenerated the main closed export from that fresh build and compared all 147,430,847 bytes with the original. Lean’s default kernel separately accepted this same export in an empty environment. The successful `leanchecker --from-export` run ended at 08:30:17 UTC with status zero. A previous concurrent attempt was terminated with exit 137. No conclusion rests on that attempt.
4. In a second local build, the 393 imported objects were checked against the recorded digests, the other 109 modules were recompiled and all 109 were replayed by the kernel in groups of 71, 33 and 5. The 33 application modules include the classification and sharpness construction. The five statement modules translate the results to ordinary graph paths, positive distances and pair sums. Both positive clients succeeded and both negative controls failed as expected in separate directories. The 502 public object digests matched the [comparison list](Verification/objects.sha256).
5. The source investigation also recorded a full 464 + 33 + 5 module replay and secondary checks of the main export with Nanoda and Lean4Lean. The secondary checkers were not independently rerun during preparation of this version. They cover the main exclusion only.
6. The checks for the explicit examples in Section 8 were run separately. For each of W, Z and Y we verified all four-point distances, the progression list, deletion connectivity, a cut of size three and the cover costs. Enumerating local Sidon subsets using actual pair sums gives the same maxima and supplies global witnesses. The determinant argument in Corollary 14 is a paper proof.

## File comparisons

The main export contains 16,828 declarations. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The principal classification and arithmetic statements report the same axiom set in their respective builds. See [the build instructions](LEAN.md) for exact targets, commands and the optional export.

| Item | SHA-256 |
|---|---|
| Version 2 PDF | `cc28cfd348ebc03330626ca4c84d135cbe70e8e6e0fd1469fbba6f3c26485336` |
| Version 1 PDF | `7863dc0e1e15c1be1786150257d77cdc20aae210f21c21203b37db0a0ff65775` |
| Closed export of Theorem 1 from the fresh build | `d2a166dd78d002aba315515f98befe63c3083efe7f8dc15fcb217186ae46c384` |

An earlier build produced a different export digest. Inspection of all 2,822,434 records found 14 differences in private auxiliary names in a table module. The name correspondence was bijective. The declaration, expression and reference records agreed. The fresh build above exactly reproduced the archived export. Generated names are one reason to run the kernel even when comparing hashes.

The release uses a small source package. It excludes private working files, prebuilt objects and the large exported term. The reconstruction and hash checks were tested against the actual compiled inputs. The manifest `SHA256SUMS` lists distributed files before reconstruction. After reconstruction, `Verification/sources.sha256` covers the 534 build inputs including the 502 modules and four test files. A separate check of the main result can then use the export procedure documented in [LEAN.md](LEAN.md).
