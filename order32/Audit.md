# What is independently checked?

The original computation reports no remaining case. Its distinct replay passed 184 jobs and matched 52 normalized non-job lines. The interrupted run stopped after 80 jobs and contributes nothing to that total. See audit/supplied.txt, audit/full.log, audit/sealed-incomplete.log and audit/transcript.json. These are historical records of the original calculation. Repeating a rule can repeat a mistake.

The separate six- and seven-center programs check deletion reasons using their own recursion. They still share proposal code and some representations. The following figures measure this second check. They are neither a confidence score nor the fraction of the original computation completed.

## Six centers

The original return included 921 of 1,532 complete bases. The present edition adds 611 more. The readback in audit/H6.json accounts for all 1,532 bases. Each completed base must agree on 26 non-time fields, including the per-depth counts and the absence of an unexplained final case. See audit/breadth6 for the driver, verification code and individual records. The original 921 are retained. The later runs include controls for a wrong symmetry generator, pressure, exchange, cover witness and missing child.

## Seven centers

The returned audit covered 1,949 of 5,193 starts. Two additional starts now pass, bringing the combined scope to 1,951. Only 15 of 33 whole bases have all starts checked in this second traversal. The partial join deliberately compares the available inventory fields and exact per-slot visit and scan totals on split bases. All 26 fields can be reconciled against the whole-base ledger once all of its pieces are present. The filenames and PASS lines give the zero-based half-open intervals. The JSON field called start in a farm record is a time.

| Base and ordinal | First key | Visits at all depths | Candidate scans at all depths | Fourth positions | Fourth arrivals | Immediate exits |
|---|---:|---:|---:|---:|---:|---:|
| 25, 15 | 418824661 | 11,108,394 | 21,411,140,886 | 1,411,930,729 | 1,182,082 | 270,601 |
| 24, 11 | 313865614 | 9,325,697 | 23,582,032,483 | 1,205,152,571 | 1,229,689 | 125,402 |

The two targets were selected for the largest outstanding fourth-row domains on bases 24 and 25. We compared the ordered arrays, group boundaries and entry traces from stopped versions of the search and its checker. Each fourth arrival was repriced from the actual triples. Immediate exits after installation had an explicit packing, forbidden pattern or support witness. The rows passing this point went to deeper tests. The domain positions are overlapping suffix positions, so they must not be interpreted as distinct point sets. The saved results are in audit/next24 and audit/next25. The complete new traversals are in audit/new. The compact traces are retained. Regeneration recomputes the larger domain bytes.

## Degree four and other cases

We also compared the price decision on each reached row at every depth of three selected duals. Here d15 and d16 stand for one degree-four center with five or six cubic centers, respectively. Lines 1 and 182 of d15 and line 2 of d16 gave 262,249,494 comparisons at depth at least three, in aggregate. The control with an altered pair mask failed as expected. See audit/price.log. These are targeted checks with shared generation code. They may overlap earlier work. The risk is a legal prefix lost before a surviving type is recorded. The remaining individual price decisions beyond depth two, the input to merging and the later lifts all merit scrutiny.

For five and eight centers, the main replay includes the complete searches. Additional tests in the prior review covered all 454 five-center terminal occurrences and all 74,019 eight-center starts. This edition includes selected supporting material from that review. The original computation and the additional H6/H7 checks below can be run without the private review records.

## Additional commands

Run the following inside audit/ under the same system requirements as the main computation. Never add results under computation/. All new outputs here go to a new temporary directory. CPU usage varies with the selected test.

~~~bash
set -euo pipefail
D=$(mktemp -d)
r() { /usr/bin/python3 -IB offline.py /usr/bin/python3 -IB "$@"; }
r validate.py
r remain.py "$D/rest" 4 --plan | cmp - remaining.txt
r extend.py 25 "$D/four25"
r extend.py 24 "$D/four24"
r slots.py ../computation "$D/two" 2 all
r lead/quartic-price.py ../computation 15:1 15:182 16:2
~~~

To continue the 3,242 unreviewed H7 starts, keep the same empty or previously used external destination. The plan splits the uncovered starts on bases 24 and 25 individually, leaving other uncovered bases whole. It contains 142 jobs. The final comparison requires all 5,193 starts once and all 33 base vectors. A disagreement is a reason to investigate. Do not count a partial interval.

~~~bash
r remain.py "$D/rest" 4
~~~

To reproduce H6 from scratch use the commands below. The first command writes new records and runs five deliberate faults. The last command requires the complete result. Compare the normalized digest to audit/H6.json for the full comparison.

~~~bash
r breadth6/sweep.py ../computation "$D/six" --jobs 4 --controls
r breadth6/sweep.py ../computation "$D/six" --inspect
~~~

## Scope of this edition

The original computation archive has SHA-256 e0bafdb9d17175c0de0cd364a17cdc756742cf6a38b5bd99b0292f9e22add47b. This edition removes administrative and launch material and the private decision journal. The replay coordinator and input verifier now check the repacked input against its own hashes. A preflight check of the journal code was removed. The arithmetic, exclusions, build guards, job definitions, expected mathematical outputs and proof trees are unchanged. See audit/edition-quick.log for this edition’s five-job smoke test. The two 184-job records predate this repackaging. No claim is made that every job has run again on the repackaged bytes. Historical notes can refer to paths or additional experiments outside this selected edition. Use the commands above and in README.md as the supported entry points.
