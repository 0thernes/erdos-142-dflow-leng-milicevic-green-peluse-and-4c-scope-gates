# Universal All-$k$ $D$-Flow Phase Transitions, Kelley--Meka $U^{2,r}$ and Entropic $U^4$ Finite Cores, and Triple-Crown `4a`--`4c` Scope Gates (Zero-Mathlib Lean 4.36.0)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
**Contact / Brand Handle:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)
**Version:** `v1.0.0` (2026-12-26)
**Status:** Preprint and formal verification repository — **Not peer reviewed**.

---

## Overview

This repository (`Wave9Crowns`) provides a self-contained, **zero-Mathlib Lean 4.36.0** formalization suite (`autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) spanning five structurally disjoint pillars connected to Erdős Problem #142 and the Tao optimization Triple Crown (`4a` cap sets, `4b` Sárközy square-difference-free sets, and `4c` Behrend 3-AP lower bounds):

1. **Pillar 1 (`Wave9Crowns/DFlowAllKAndDirectionTransfer.lean`):**
   - **Original Universal All-$k$ $D$-Flow First-Drop Phase Transition (`dflow_exact_plateau_below_spf`, `dflow_strict_quantitative_drop_at_spf`):** For every $k \ge 3$ with $q = \mathrm{spf}(k)$, $\beta_k(D) = (k-1)/k$ throughout $1 \le D < q$, and at $D \ge q$ drops quantitatively below $(k-1)/k$ uniformly across all periods $P \ge 1$ with explicit window $L = ((k-1)q + 1)k + 1$.
   - **Exact Pure-Kernel Bellman--Ford Dual Closures (`bellman_ford_potential_sound`):**
     - $\beta_3(3) = 1/2$ (`beta3_D3_exact_half`, 64-state dual, period-8 witness `11000110`).
     - $\beta_3(4) = \beta_3(5) = \beta_3(6) = \beta_3(7) = \beta_3(8) = 4/9$ (`beta3_D4_to_D8_exact_four_ninths`, 256-state dual + 9-periodic Cantor witness `000110110`).
     - $\beta_4(2) = \beta_4(3) = 2/3$ (`beta4_D2_and_D3_exact_two_thirds`, 64-state dual + 12-periodic witness `111001110110`).
   - Universal single-$D$ buffer scale interpolation (`dflow_universal_single_D_buffer_upper`), dyadic Erdős #3/#142 shell bridge (`dflow_erdos3_dyadic_equivalence_bridge`), $\mathbb{F}_p^m$ direction-sparsity transfer (`orbit_direction_sparsity_pigeonhole_all_k`), and pure-integer $k=3$ alteration cube bound $27 D \tau \beta^2 \ge 4\delta^3$ (`alteration_gate_k3_sharp_cube_bound`).
2. **Pillar 2 (`Wave9Crowns/LengMilicevicU2rInverse.lean` — motivated by Leng & Milićević, `arXiv:2612.23392`):**
   - Exact finite-group $U^{2,r}$ $(2,r)$-grid identity, integer Hölder & log-convexity tower (`u2r_monotonicity_holder`), odd-order cyclic 3-AP convolution control (`u2r_3ap_convolution_control`), Fourier-free physical-space dependent-random-choice multi-shift dense fiber inverse (`leng_milicevic_u2r_combinatorial_fiber_inverse`), and exact $\mathbb{Z}/12\mathbb{Z}$ separation witness `A = {0,1,2,3,5}` vs `B = {0,1,2,6,8}` simultaneously tying $U^2$ (`E_2 = 73`) and $U^{2,3}$ (`E_3 = 253`) while strictly separating $U^{2,4}$ (`985 < 1009`).
3. **Pillar 3 (`Wave9Crowns/GreenPeluseU4EntropicCore.lean` — motivated by Green & Peluse, `arXiv:2612.13906`):**
   - Pure-integer log-free Log-Sum Inequality (`nat_log_sum_ineq`), Gibbs (`negentropy_gibbs_lower`), Subadditivity (`negentropy_subadditivity`), Deterministic Fiber Conditioning (`green_peluse_deterministic_fiber_conditioning`), Conditional Subadditivity (`green_peluse_cond_indep_entropy_bound`), all-prime $p \ge 5$ symmetric 3-cocycle global cubic integration (`green_peluse_symmetric_3cocycle_integrates_all_p_ge_5`), sharp 0-axiom characteristic-2 and characteristic-3 obstructions (`char2_classical_cubic_obstruction`, `char3_classical_cubic_obstruction`), and explicit `REDUCTION_ONLY` bridge (`green_peluse_u4_polynomial_inverse_reduction`).
4. **Pillar 4 (`Wave9Crowns/TripleCrownScopeGates.lean`):**
   - Universal all-$(B, k, w)$ Sárközy `4b` digit-locality obstruction (`sarkozy_locality_obstruction_all_B_k_w`) + concrete 0-axiom `B=4, k=8, w=2` witness (`272 - 16 = 16^2`, `306 - 17 = 17^2`).
   - Zero-Mathlib `4c` geometric-grid all-$N$ transfer (`behrend_geometric_grid_all_N_transfer`), exact EHPS two-band algebraic optimum $A(k) \le \frac{1}{2} - \frac{1}{\sqrt{24}}$ attaining $6959/23520$ at $k=49/40$, and exact integer powering certificates (`23520^901 < 2^1583 * 6959^901`, `448^1489 < 2^2708 * 127^1489`).
5. **Pillar 5 (`Wave9Crowns/Behrend4cObstructionsAndEscape.lean`):**
   - Unified integer Collatz--Wielandt transfer-operator engine (`collatz_wielandt_total_mass_lower_all_t`) instantiated across `4a`, `4b`, and `4c`, sharp rank-1 and half-capacity sub-2 obstructions (`matrix_half_rank_sub2_obstruction`), carry-coupled strict gain $8 > 4$ on `[0, 15]`, and 0-axiom $\mathbb{F}_3^3$ 9-point paraboloid cap strictly beating the exhaustive `2 * 4 = 8` product-cap ceiling (`correlated_cap_graph_beats_product_ceiling`).

---

## Honest Epistemic Boundaries

- **Not peer reviewed.** This work is an independent research preprint and Lean 4 formalization.
- **Open problems remain OPEN WORLDWIDE:** None of Erdős Problem #142 (\$10,000), Erdős Problem #3 (\$5,000), or the exact asymptotic constants for `4a`, `4b`, and `4c` are resolved by this work (`0 / 2,000` grand Mega-Atlas open problems retired).
- **Tagged reductions (`REDUCTION_ONLY`):** `green_peluse_u4_polynomial_inverse_reduction` and `erdos142_dflow_summability_reduction` are conditional implication schemas whose upstream analytic inputs are explicitly not formalized here.
- **AI disclosure:** Alexander Stephen Donahue conceived the research program, selected mathematical targets, governed verification and epistemic boundaries, and reviewed all outputs, using AI assistance for Lean 4 proof engineering, verification scripting, and AMS-LaTeX typesetting. Every formal claim is independently checked by Lean 4.36.0, `leanchecker --fresh`, and an AST-audited zero-float Python oracle.

---

## Quick Verification

```bash
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh Wave9Crowns
lake env leanchecker --fresh Solution
lake env lean -DwarningAsError=false Challenge.lean
python3 scripts/verify_wave9_crowns.py --with-lean
python3 scripts/check_readme_axioms.py
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim `#print axioms` Output (`VerifyAxioms.lean`)

All **64** audited theorems depend strictly within `[propext, Classical.choice, Quot.sound]` (**47 choice-free**, **8 zero-axiom**, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms). Drift is checked automatically by `scripts/check_readme_axioms.py`.

<!-- AXIOMS_BEGIN -->
```text
'Wave9Crowns.Core.int_cauchy_schwarz' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Core.nat_am_gm_prod_le_sum_pow' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Core.spf_isPrime' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Core.inv6_mod_prime_ge_5' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_periodic_window_avg_lower' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_universal_single_D_buffer_upper' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_scale_interpolation_exact' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_erdos3_dyadic_equivalence_bridge' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_exact_plateau_below_spf' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.dflow_strict_quantitative_drop_at_spf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.DFlow.orbit_direction_sparsity_gate_all_k' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.orbit_direction_sparsity_pigeonhole_all_k' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.alteration_gate_all_k_integer_cleared' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.DFlow.alteration_gate_k3_sharp_cube_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.DFlow.bellman_ford_potential_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.DFlow.beta3_D3_exact_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.DFlow.beta3_D4_to_D8_exact_four_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.DFlow.beta4_D2_and_D3_exact_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.LengMilicevic.u2r_grid_eq_conv_power' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.LengMilicevic.u2r_r1_eq_mass_sq' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.LengMilicevic.u2r_monotonicity_holder' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.LengMilicevic.u2r_3ap_convolution_control' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.LengMilicevic.leng_milicevic_u2r_combinatorial_fiber_inverse' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.LengMilicevic.u2r_strict_separation_mod12_exact' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.nat_log_sum_ineq' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.negentropy_gibbs_lower' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.negentropy_subadditivity' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.green_peluse_deterministic_fiber_conditioning' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.green_peluse_cond_indep_entropy_bound' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.green_peluse_symmetric_3cocycle_integrates_all_p_ge_5' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GreenPeluse.char2_classical_cubic_obstruction' does not depend on any axioms
'Wave9Crowns.GreenPeluse.char3_classical_cubic_obstruction' does not depend on any axioms
'Wave9Crowns.GreenPeluse.green_peluse_single_atom_codim_bound' depends on axioms: [propext]
'Wave9Crowns.GreenPeluse.green_peluse_u4_polynomial_inverse_reduction' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.ScopeGates.sarkozy_locality_obstruction_all_B_k_w' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crowns.ScopeGates.sarkozy_locality_witness_B4_k8_w2' does not depend on any axioms
'Wave9Crowns.ScopeGates.behrend_geometric_grid_all_N_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crowns.ScopeGates.behrend_sub2_lambda_iff_two_lambda_sq_gt_one' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.ScopeGates.ehps_two_band_exact_algebraic_optimum' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.ScopeGates.ehps_rational_witness_6959_23520_lt_265099' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crowns.ScopeGates.mixed_even_2d_127_448_lt_2697162' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.Behrend4c.collatz_wielandt_integer_min_ratio_all_t' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Behrend4c.collatz_wielandt_total_mass_lower_all_t' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Behrend4c.triple_crown_collatz_wielandt_unified_instantiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crowns.Behrend4c.rank1_matPowVec_exact' depends on axioms: [propext]
'Wave9Crowns.Behrend4c.matrix_half_rank_sub2_obstruction' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Behrend4c.even_radix_carry_free_max_shell' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.Behrend4c.even_radix_carry_coupled_strict_gain_witness' does not depend on any axioms
'Wave9Crowns.Behrend4c.correlated_cap_graph_beats_product_ceiling' does not depend on any axioms
'Wave9Crowns.GrandBridge.nonvacuity_primes_and_spf' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GrandBridge.nonvacuity_green_peluse_p5' depends on axioms: [propext, Quot.sound]
'Wave9Crowns.GrandBridge.nonvacuity_sarkozy_locality_B4_k5_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crowns.GrandBridge.adversarial_beta3_D3_witness_fails_at_D4' does not depend on any axioms
'Wave9Crowns.GrandBridge.adversarial_beta3_D8_cantor_fails_at_D9' does not depend on any axioms
'Wave9Crowns.GrandBridge.adversarial_beta4_D3_witness_fails_at_D4' does not depend on any axioms
'Wave9Crowns.GrandBridge.adversarial_ehps_two_sided_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.GrandBridge.wave9_five_pillar_grand_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crowns.GrandBridge.erdos142_dflow_summability_reduction' depends on axioms: [propext, Quot.sound]
'PalomarWave9.target_dflow_allk_phase_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarWave9.target_dflow_exact_dual_closures' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarWave9.target_leng_milicevic_u2r_inverse_and_separation' depends on axioms: [propext, Quot.sound]
'PalomarWave9.target_green_peluse_entropic_and_3cocycle' depends on axioms: [propext, Quot.sound]
'PalomarWave9.target_triple_crown_scope_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarWave9.target_behrend4c_obstructions_and_escape' depends on axioms: [propext, Quot.sound]
```
<!-- AXIOMS_END -->

---

## License

- Code (`Wave9Crowns/`, `*.lean`, `scripts/`, `.github/`): **Apache-2.0** (`LICENSE`).
- Manuscripts, PDFs, and documentation (`paper/`, `dist/`, `*.md`): **CC-BY-4.0**.
