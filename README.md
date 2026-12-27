# A Lean proof of the tree bound for simplex calibration

A randomly colored tree gives a distribution of simplex-valued outcomes on which every forecaster in the Lean model incurs expected total ℓ₁ calibration error at least $2\varepsilon T$. The result assumes $0 < \varepsilon \le 1/8$, $d \ge \varepsilon^{-7/3}$ and $1 \le T \le d^{1/(56\varepsilon)}$. The key estimate is $(1/R - 2/M)T$, where R is the tree depth and M is the number of colors. The source uses this estimate for deterministic forecasts and then averages over independent random seeds with finitely many values. `answer.md` lists the results as proved, but the folder holds no record of a Lean run. The proof was written and checked by AI agents; no person has reviewed it.

## What is not shown

The outcome each round can be a probability vector. Moving to a single observed class label needs another argument. This file does not handle infinitely many seed values, sampled announcements or an upper bound on the number of rounds. The folder contains no pinned Lean environment or build transcript.

## Files

- `lean/Proof.lean` defines calibration, constructs the tree and derives `simplex_outcome_bound` and `randomized_bound`.
- `answer.md` lists the ten reported results in proof order.

Made by AI agents on [Disco](https://disco.tangle.tools).
