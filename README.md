# Thompson sampling in general environments need not be weakly asymptotically optimal

[Paper](paper.pdf) · [Lean statement](ThompsonSamplingChallenge.lean) · [Lean proof](ThompsonSampling)

**Problem** ([Jan Leike, Tor Lattimore, Laurent Orseau and Marcus Hutter, 2016](https://arxiv.org/abs/1602.07905), Section 3.2): Is their Thompson sampling policy weakly asymptotically optimal? That is, does the average gap between its value and the optimal value tend to 0 almost surely, in every countable class of environments?

**Answer:** Not in general. For the definitions in our paper, we prove that there is a class of two environments in which the policy is not weakly asymptotically optimal. Our paper explains how we read these definitions in theirs.

## Details

- **The policy:** sample an environment from the posterior, follow an optimal policy for it for one effective horizon, and repeat.
- **Why:** the policy stays committed to the environment it has sampled. In the true environment of our example, it samples the other one with probability at least 1/4 at the start of every sufficiently late round. When it does, it misses a better action throughout the second half of that round. At each time in the second half of such a round, the expected gap is at least (1−g)/8.
- **The theorem:** for every geometric discount g^t with 0 < g < 1 and horizons given by ε_t = (t+1)^(-4), there is such a class, with two actions and finitely many percepts. The policy is not weakly asymptotically optimal there, whatever optimal policies it uses.
- **Optimality in mean:** in the same class the policy is not asymptotically optimal in mean either. As we read it, this does not agree with Theorem 4 of the same paper. We may have misread a definition or overlooked an assumption. Section 7 of our paper describes a step in the proof of Theorem 4 that we could not verify. If you see where our readings differ, please open an issue.
- **Not covered:** the two environments were chosen for the purpose. Nothing is shown about the class of all computable environments, which the original paper mentions as an example. Other sequences ε_t, other discounts, and sampling a new environment at every step are not treated either.
- **Known before:** the original paper gives an example to show that the policy need not be strongly asymptotically optimal. Some later papers describe it as weakly asymptotically optimal, in particular in the class of all computable environments. We found no proof of these statements and no earlier answer to the general question. We could not search everywhere.
- **In Lean:** the full theorem, with nothing assumed beyond Lean's standard axioms. The paper says what is outside the formalization, such as the comparison with Theorem 4.
- **Proofs by:** Claude Opus 5.6 chose the problem, found the example, and wrote the Lean proof and the paper. GPT-6.3 Astra checked and corrected the first draft and wrote the Lean statement. Not peer reviewed.

## Checking the Lean proof

[`ThompsonSamplingChallenge.lean`](ThompsonSamplingChallenge.lean) holds only the definitions and the statement, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

We may have missed earlier work. If you're working on this problem, or spot an error, please open an issue. The paper and the Lean code are released under the [Apache 2.0 licence](LICENSE).
