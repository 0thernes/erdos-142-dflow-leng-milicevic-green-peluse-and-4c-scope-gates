# Claims & Epistemic Classification Ledger

Every mathematical claim in this repository is explicitly classified into one of:
- **Class B (Unconditional Novel/Structural Theorem):** Proved in zero-Mathlib Lean 4.36.0 for infinite parameter families with zero `sorry` and standard axioms.
- **Class C (Exact Finite/Bounded Closure or Separation Witness):** Proved in zero-Mathlib Lean 4.36.0 by pure kernel reduction or Bellman--Ford dual certificate + independent integer Python oracle.
- **Class E (Known Result Formalized in Pure Integer / Zero-Mathlib Form):** Classical inequalities or structural lemmas formalized without Mathlib/reals.
- **REDUCTION_ONLY (Conditional Implication Schema):** Machine-checked glue theorem whose upstream analytic hypothesis is NOT formalized here.

| ID | Lean Declaration | Module | Epistemic Class | Scope / Domain |
|---|---|---|---|---|
| C1 | `dflow_exact_plateau_below_spf` & `dflow_strict_quantitative_drop_at_spf` | `DFlowAllKAndDirectionTransfer.lean` | **Class B** | All $k \ge 3$, all $D \ge 1$, all periods $P \ge 1$ |
| C2 | `dflow_universal_single_D_buffer_upper`, `dflow_periodic_window_avg_lower`, `dflow_scale_interpolation_exact` | `DFlowAllKAndDirectionTransfer.lean` | **Class B** | All $k \ge 2$, $N \ge 1$, $D \ge 1$ |
| C3 | `beta3_D3_exact_half`, `beta3_D4_to_D8_exact_four_ninths`, `beta4_D2_and_D3_exact_two_thirds` | `DFlowAllKAndDirectionTransfer.lean` | **Class C** | Exact $\beta_3(3)=\tfrac12$, $\beta_3(4..8)=\tfrac49$, $\beta_4(2..3)=\tfrac23$ across all $P \ge 1$ |
| C4 | `orbit_direction_sparsity_pigeonhole_all_k`, `alteration_gate_k3_sharp_cube_bound` | `DFlowAllKAndDirectionTransfer.lean` | **Class B** | All primes $p \ge 3$, all $D,\tau,\beta,\delta$ with $\delta \le 3 D\tau$ |
| C5 | `u2r_grid_eq_conv_power`, `u2r_monotonicity_holder`, `u2r_3ap_convolution_control`, `leng_milicevic_u2r_combinatorial_fiber_inverse` | `LengMilicevicU2rInverse.lean` | **Class B / E** | All finite abelian groups (and all odd $\mathbb{Z}/n\mathbb{Z}$ for 3-AP), all $r \ge 1$ |
| C6 | `u2r_strict_separation_mod12_exact` | `LengMilicevicU2rInverse.lean` | **Class C** | $\mathbb{Z}/12\mathbb{Z}$ exact $U^2$/$U^{2,3}$-tie ($73, 253$) & $U^{2,4}$-separation ($985 < 1009$) |
| C7 | `nat_log_sum_ineq`, `negentropy_gibbs_lower`, `negentropy_subadditivity`, `green_peluse_deterministic_fiber_conditioning`, `green_peluse_cond_indep_entropy_bound` | `GreenPeluseU4EntropicCore.lean` | **Class E** | Log-free pure-`Nat` entropic calculus for all finite count tables |
| C8 | `green_peluse_symmetric_3cocycle_integrates_all_p_ge_5`, `char2_classical_cubic_obstruction`, `char3_classical_cubic_obstruction` | `GreenPeluseU4EntropicCore.lean` | **Class B / C** | All primes $p \ge 5$ vs sharp $p \in \{2, 3\}$ obstructions |
| C9 | `sarkozy_locality_obstruction_all_B_k_w`, `sarkozy_locality_witness_B4_k8_w2` | `TripleCrownScopeGates.lean` | **Class B / C** | All $B \ge 2$, $w \ge 1$, $k \ge 2w+1$ + explicit $B=4,k=8,w=2$ |
| C10 | `behrend_geometric_grid_all_N_transfer`, `ehps_two_band_exact_algebraic_optimum`, `ehps_rational_witness_6959_23520_lt_265099`, `mixed_even_2d_127_448_lt_2697162` | `TripleCrownScopeGates.lean` | **Class B / C** | All rational $k = p/q > 0$, exact powering brackets ($C<2.65099$, $C<2.697162$) |
| C11 | `collatz_wielandt_total_mass_lower_all_t`, `triple_crown_collatz_wielandt_unified_instantiation`, `matrix_half_rank_sub2_obstruction` | `Behrend4cObstructionsAndEscape.lean` | **Class B / E** | All dimensions $m$, all iterates $t$, unified `4a`/`4b`/`4c` + sub-2 obstructions |
| C12 | `even_radix_carry_coupled_strict_gain_witness`, `correlated_cap_graph_beats_product_ceiling` | `Behrend4cObstructionsAndEscape.lean` | **Class C** | $8 > 4$ carry-coupled gain on $[0, 15]$; $9 > 8$ $\mathbb{F}_3^3$ paraboloid cap |
| R1 | `green_peluse_u4_polynomial_inverse_reduction` | `GreenPeluseU4EntropicCore.lean` | **REDUCTION_ONLY** | Upstream `arXiv:2612.13906` analytic inverse not formalized |
| R2 | `erdos142_dflow_summability_reduction` | `GrandBridgeAndControls.lean` | **REDUCTION_ONLY** | Erdős #142 (\$10,000) and Erdős #3 (\$5,000) remain **OPEN WORLDWIDE** |
