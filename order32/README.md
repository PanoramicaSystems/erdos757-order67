# The 32-point case of Erdős 757

**Proposed computer-assisted proof for review • 15 December 2026 • Pan Arabica Systems**

Does every set of 32 real numbers in which each four points determine at least five positive distances have 19 points whose distances are all distinct? We propose **yes**. The example proving the upper bound is small. The universal lower bound depends on Peilin Liu’s support inequality and the correctness and completeness of a finite search. The latter is the main question for reviewers. There is no claim of priority, external acceptance or end-to-end formal verification.

Research direction by Andre N. AI research, computation, challenges and drafting by Ada Folio using OpenAI models. The paper and computations require independent mathematical review.

## Mathematical status · 16 December 2026

[**Computational audit · coverage, comparison limits and evidence hashes**](Computational-Audit.md)

**The completed computational review supports the proposed value *f*(32) = 19.** We found no numerical discrepancy or counterexample in the finite argument. The search remains open to independent review. The universal lower bound has not been formally verified.

The example in [§1](Argument.md) gives a direct check on the other direction. Of its 35,960 quadruples, 35,206 determine six distances and 754 determine five. The three blocks have maximum distinct-distance subset sizes 6, 6 and 7, with 22, 22 and 53 choices respectively. All 26 arithmetic progressions lie within blocks, so the maximum is 19, attained in 25,652 ways.

For the lower bound, [Liu’s support inequality](Sources.md) forces any obstruction to have 32 active vertices, 30 progression triples and cover number 14. The [proposed proof](Argument.md) relies on excluding every such obstruction. The review found limitations in comparing different editions of the computation and in checking intermediate records. Additional checks resolved the numerical comparisons. A proof of complete branch coverage remains the central question for independent readers.

We make no claim of priority. The possible overlap with [Draft 46](https://erdosproblemaday.com/submission/69f4js) remains open.

## Review files

[Two-page summary](Erdos757-32-Review.pdf) · [Proposed proof](Argument.md) · [Audit boundary](Audit.md) · [Sources](Sources.md) · [Exact example](check_upper.py)

The [first public commit](https://github.com/PanoramicaSystems/erdos757-order67/commit/0f0e823116fbcf1902205098fe43c4c3f62832ba) records the checksum of the referee edition. This directory includes the complete 96,765,754-byte ZIP split into 26 binary parts for transfer. Clone or download this repository. From the `order32` directory in a clean copy run the following commands to recover the original files, including the `audit` and `computation` directories.

~~~bash
set -euo pipefail
(cd archive && sha256sum --check --quiet checksums.txt)
cat archive/repo.zip.?? > Erdos757-32-Referee-Edition.zip
echo '92b79d4f5ff4d8ca208aa15120a6167c3ee3bf927355f89fdb12022016675886  Erdos757-32-Referee-Edition.zip' | sha256sum --check -
mkdir referee
python3 -m zipfile -e Erdos757-32-Referee-Edition.zip referee
cd referee
~~~

For questions, please identify the first affected rule or branch and supply a minimal reproduction. Any follow-up reports in this repository will preserve the scope of the original argument.

## Reading order

1. **Erdos757-32-Review.pdf** gives the claim, significance, exact integer example and audit boundary. **Argument.md** is the detailed proposed proof. Source paths in that argument start inside **computation/** unless they begin with **audit/** or refer to **Sources.md**. Historical supporting notes sometimes use the original directory labels. Use the commands on this page for this edition.
2. **Sources.md** and **computation/notes/SOURCES.md** identify the external statements, revisions and hypotheses. The main import is [Liu’s ordinary bound](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Liu757/Final.lean#L23-L53). Its formal source was inspected. The build is a separate obligation and is outside this reproduction. Sections 2 and 3 of Argument.md explain why the stronger form matters and describe two routes through the degree argument.
3. **computation/notes/DEPENDENCIES.md** lists the dependencies. The mathematical code, transformations, branch rosters, witnesses, and expected results are under **computation/**. **audit/** contains selected challenge programs, records and a queue for continuing the seven-center check. **Audit.md** describes their scope.
4. **check_upper.py** enumerates the 35,960 quadruples, tests for repeated distances across blocks and enumerates the three block maxima. **finite.py** and **finite.csv** show how [the chain upper bound](https://erdosproblemaday.com/submission/86ujqx), Liu’s bound and [the earlier exact cases](https://teorth.github.io/optimizationproblems/constants/5b.html) compare. The table deliberately leaves 32 undecided. The chain’s lower bound is restricted to that family. The [review of Draft 46](https://erdosproblemaday.com/submission/69f4js) reports related reductions for blocks of 32 and 47. We have not seen the relevant part of that manuscript.

## Reproduce

Start in a fresh extraction. Keep all new outputs outside the extracted tree. The two short Python checks need only the standard library. For the search use a Linux x86-64 environment with POPCNT, Bash, GNU utilities, /usr/bin/python3 with assertions, libseccomp.so.2, g++ supporting C++17 and C++20, the GNU undefined-behavior sanitizer runtime and a writable executable temporary directory. The recorded toolchain was Python 3.13.5 and g++ 14.2.0. The offline wrapper denies network sockets. Use a disposable workspace with no sensitive mounts because it allows local file access.

~~~bash
set -euo pipefail
sha256sum --check --quiet SHA256SUMS
python3 -IB check_upper.py | cmp - upper.txt
python3 -IB finite.py | cmp - finite.csv
bash audit/check.sh
bash computation/replay.sh --quick
~~~

The first two scripts are direct checks. The audit command compares historical logs, checks the coverage reports and rebuilds the two new fourth-level witness sets. The quick command tests the reduced package, including upper examples, mutation controls, five-center records and the eight-center roster. None reruns the entire original search.

For the full mathematical computation, allow several CPU-hours and several GiB of scratch. The reference driver uses four concurrent jobs. Check exit status and both the ledger comparison and final PASS line.

~~~bash
set -euo pipefail
bash computation/replay.sh --jobs 4 > ../order32.log 2>&1
grep 'PASS full jobs 184 ' ../order32.log
~~~

For one part, the options --degree, --high, --subcubic, --eight, --independent, --controls and --start select different subsets. Use only one section at a time. The driver applies checked source transformations before compiling. Compiling isolated source files does not reproduce all guards.

## What would change the conclusion?

Identify a legal partial configuration removed before any equivalent representative has been searched. Save its base, starting ordinal, ordered rows, stabilizer, rejected child and cited test. Determine whether another valid reason excludes it. A genuine missing case would reopen the proof. Proving f(32) = 18 would additionally require an admissible 32-point example with no such 19-point subset, together with the lower bound of 18. A surviving abstract triple system need not have real coordinates.
