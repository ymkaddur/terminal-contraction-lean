# Masked terminal readings with mandatory state writes

A consumer declares which outputs of a known input prefix it will observe. At state `s` and input `x`, a component computes a persistent transition `w s x` and a local reading `r s x`. The transition must be available independently of evaluating the local reading. This includes a terminal attention layer whose key/value write precedes its query, attention output and feed-forward branch, provided no other consumer needs those outputs.

The dense program retains a flag and reading at every position. The selective program performs every transition and calls the reading function only at visible positions. Structural induction proves equality of the final state and of all visible outputs. Consequently every finite continuation from either final state has the same trace. For unequal physical states, equality of every finite future trace holds precisely when every next input produces equal readings and again reaches future-equivalent states.

For state-dependent, additive natural-number charges, the omitted readings cost exactly the difference between the dense and selective programs. Shared acquisitions, cache admission, asynchronous overlap and hardware latency need a separate cost model. In particular, removing a computation can leave traffic unchanged if the retained positions still fetch the same bytes.

The finite counterexample uses a one-bit input selecting either a constant reading or a read of the state. Equal visible readings on the first input do not establish equivalence on the next input. A self-feedback implementation must include that dependency in its transition or establish future equivalence of the resulting states. A client requesting logits at every position changes the visibility flags and loses the corresponding savings.

The finite-trace equivalence is the deterministic transducer version of behavioral equivalence. Eliminating unused pure outputs is standard. The contribution here is the checked combination of an executable masked schedule, its exact state and cost obligations, and the counterexample delimiting its application to deferred decoder readouts. The module establishes no global novelty claim or hardware speed bound.

The repository pins Lean 4.33.1 and Mathlib. Run `lake build` and `python scripts/check_observable_writes.py` from the repository root. The kernel module is imported by `TerminalContraction` and uses only Lean's core library.
