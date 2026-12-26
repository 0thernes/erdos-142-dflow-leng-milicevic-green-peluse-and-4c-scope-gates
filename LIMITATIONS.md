# Limitations and Explicit Open Boundaries

1. **Open Conjectures Remain Unsolved Worldwide:**
   - Erdős Problem #142 (\$10,000 prize) and Erdős Problem #3 (\$5,000 prize) remain **OPEN WORLDWIDE**.
   - Exact asymptotic constants for `teorth/optimizationproblems` benchmarks `4a`, `4b`, and `4c` remain **OPEN WORLDWIDE**.
   - `0 / 2,000` grand Mega-Atlas problems are retired by this repository.
2. **Scope of `REDUCTION_ONLY` Theorems:**
   - `green_peluse_u4_polynomial_inverse_reduction` formally checks the algebraic 3-cocycle integration bridge once a symmetric trilinear 3-cocycle is supplied; it does **not** formalize the full Marton/BSG/symmetry inverse proof of Green--Peluse (`arXiv:2612.13906`).
   - `erdos142_dflow_summability_reduction` formally checks that dyadic $D$-flow upper bounds transfer cleanly to reciprocal-sum shell bounds; proving $\sum_j \beta_k(2^j) < \infty$ remains open for all $k \ge 3$.
3. **Finite Bellman--Ford Horizons:**
   - Pure-kernel Bellman--Ford duals close $\beta_3(3)=1/2$, $\beta_3(4..8)=4/9$, and $\beta_4(2..3)=2/3$. Larger $(k, D)$ state spaces grow as $2^{(k-1)D}$ and are beyond direct kernel enumeration without symmetry reduction or structural cuts.
4. **Peer Review:**
   - This repository and accompanying preprint have **not** undergone external peer review.
