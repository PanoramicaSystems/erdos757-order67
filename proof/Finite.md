# Finite checks for order 67

The finite certificates are Lean definitions. See [the proof guide](Kernel.md#how-a-finite-certificate-works) for the representation and the coverage argument. The reductions use [the local estimates](Local.md) and [the subcubic induction](Subcubic.md). The [high-degree argument](High.md) combines their conclusions.

To inspect the 192 final representatives independently, run `python3 -B scripts/verify20.py` from the repository root. The program reads the 24 books in `lean/Grid20Book*.lean`, checks the stored covers and tests the remaining triples of requests. A deliberately missing row and an omitted witness are negative controls. See [REPLAY.md](../REPLAY.md) for the expected counts and how to check the proof that the lists suffice.
