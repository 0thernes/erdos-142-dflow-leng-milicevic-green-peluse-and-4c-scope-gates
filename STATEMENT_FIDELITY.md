# Statement Fidelity & Anti-Vacuity Audit

Every headline theorem in `Wave9Crowns` is audited against its literal mathematical statement in `paper/main.tex` and matched verbatim between the Palomar Comparator pair `Challenge.lean` and `Solution.lean`.

## 1. Zero-Loophole Definition Checklist

- `DSafePeriodic k D P w`: Requires `0 < P` (prevents vacuous `P = 0` periodicity), exact shift invariance `∀ t, w (t + P) = w t`, and explicit witness `∃ j < k, w (t + j * d) = false` for every `1 ≤ d ≤ D`.
- `APFreeOn k N A`: Requires `1 ≤ d` (excludes trivial zero-step progressions) and `a + (k - 1) * d < N` (keeps all `k` terms strictly inside `[0, N - 1]`).
- `FinAbGroup n`: Requires `0 < n`, closure `< n` of `add`/`sub`/`zero`, associativity, commutativity, identity, and exact cancellation laws `add (sub x y) y = x` and `sub (add x y) y = x`.
- `IsPrime p`: Requires `2 ≤ p` and `∀ d, d ∣ p → d = 1 ∨ d = p` (excludes `0` and `1`).
- `SquareDiffFreeOn N A`: Requires `a < N`, `b < N`, and `0 < m` (excludes `m = 0` triviality `b = a`).
- Integer clearing: Every rational inequality (`Q * W ≤ P_num * P`, `4 * δ^3 ≤ 27 * D * τ * β^2`, `23520^901 < 2^1583 * 6959^901`, `448^1489 < 2^2708 * 127^1489`) avoids `Nat` truncating-division loopholes by expressing the exact cleared multiplication over `Nat`/`Int`.

## 2. Non-Vacuity & Adversarial Controls (`Wave9Crowns/GrandBridgeAndControls.lean`)

- **Non-vacuity witnesses:** `nonvacuity_primes_and_spf` (`IsPrime 5`, `IsPrime 7`, `spf` values), `nonvacuity_green_peluse_p5` (concrete `SymTrilinearMod 5 Nat` realizing Theorem 3.6), and `nonvacuity_sarkozy_locality_B4_k5_w2` (concrete `2`-local rule refuted by Theorem 4.1).
- **Adversarial sharpness controls:**
  - `adversarial_beta3_D3_witness_fails_at_D4`: `11000110` is `D=3`-safe and fails at `D=4`.
  - `adversarial_beta3_D8_cantor_fails_at_D9`: `000110110` is `D=8`-safe and fails at `D=9`.
  - `adversarial_beta4_D3_witness_fails_at_D4`: `111001110110` is `D=3`-safe and fails at `D=4`.
  - `adversarial_ehps_two_sided_bracket`: two-sided strict powers bracketing `6959/23520` (`2^351 * 6959^200 < 23520^200` and `23520^901 < 2^1583 * 6959^901`).

## 3. Palomar `Challenge.lean` ↔ `Solution.lean` Exact Parity

All 6 targets in namespace `PalomarWave9` (`target_dflow_allk_phase_transition`, `target_dflow_exact_dual_closures`, `target_leng_milicevic_u2r_inverse_and_separation`, `target_green_peluse_entropic_and_3cocycle`, `target_triple_crown_scope_gates`, `target_behrend4c_obstructions_and_escape`) carry identical type signatures across `Challenge.lean` (isolated `sorry` targets, excluded from `defaultTargets`) and `Solution.lean` (zero `sorry`, verified by `leanchecker --fresh Solution`).
