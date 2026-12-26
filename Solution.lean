import Wave9Crowns

/-!
# Solution (Palomar Comparator Discharged Targets)

Zero-`sorry`, zero-Mathlib Lean 4.36.0 proofs matching every declaration signature in
`Challenge.lean` verbatim, using strictly standard Lean axioms.
-/

namespace PalomarWave9

open Wave9Crowns.Core
open Wave9Crowns.DFlow
open Wave9Crowns.LengMilicevic
open Wave9Crowns.GreenPeluse
open Wave9Crowns.ScopeGates
open Wave9Crowns.Behrend4c

/-- Target 1 discharged: Universal all-`k` `D`-flow exact plateau below `spf(k)` and strict quantitative drop at `D ≥ spf(k)`. -/
theorem target_dflow_allk_phase_transition :
    (∀ k D, 3 ≤ k → 1 ≤ D → D < spf k →
      (∀ P w, DSafePeriodic k D P w → k * weightSum P w ≤ (k - 1) * P) ∧
      (∃ w, DSafePeriodic k D k w ∧ weightSum k w = k - 1)) ∧
    (∀ k D P w, 3 ≤ k → spf k ≤ D → DSafePeriodic k D P w →
      let q := spf k
      let L := ((k - 1) * q + 1) * k + 1
      k * L * weightSum P w ≤ ((k - 1) * L - (k - 1)) * P) :=
  ⟨fun _ _ hk hD1 hDlt => dflow_exact_plateau_below_spf hk hD1 hDlt,
   fun _ _ _ _ hk hD hw => dflow_strict_quantitative_drop_at_spf hk hD hw⟩

/-- Target 2 discharged: Exact Bellman–Ford dual closures `β_3(3) = 1/2`, `β_3(4..8) = 4/9`, and `β_4(2..3) = 2/3`. -/
theorem target_dflow_exact_dual_closures :
    ((∀ P w, DSafePeriodic 3 3 P w → 2 * weightSum P w ≤ P) ∧
     (∃ w, DSafePeriodic 3 3 8 w ∧ weightSum 8 w = 4)) ∧
    (∀ D, 4 ≤ D → D ≤ 8 →
      (∀ P w, DSafePeriodic 3 D P w → 9 * weightSum P w ≤ 4 * P) ∧
      (∃ w, DSafePeriodic 3 D 9 w ∧ weightSum 9 w = 4)) ∧
    (∀ D, 2 ≤ D → D ≤ 3 →
      (∀ P w, DSafePeriodic 4 D P w → 3 * weightSum P w ≤ 2 * P) ∧
      (∃ w, DSafePeriodic 4 D 12 w ∧ weightSum 12 w = 8)) :=
  ⟨beta3_D3_exact_half,
   fun _ h4 h8 => beta3_D4_to_D8_exact_four_ninths h4 h8,
   fun _ h2 h3 => beta4_D2_and_D3_exact_two_thirds h2 h3⟩

/-- Target 3 discharged: Leng–Milićević `U^{2,r}` physical-space multi-shift dense fiber inverse and `ℤ/12ℤ` strict separation. -/
theorem target_leng_milicevic_u2r_inverse_and_separation :
    (∀ (n : Nat) (G : FinAbGroup n) (r : Nat) (f : Nat → Nat), 0 < sumNat n f →
      ∃ y : Nat → Nat, (∀ j, j < r → y j < n ∧ 0 < f (y j)) ∧
        u2rNorm G r f ≤ (sumNat n f) ^ r * commonShiftCount G r f y) ∧
    (let G := cyclicGroup 12 (by decide)
     sumNat 12 indA12 = 5 ∧ sumNat 12 indB12 = 5 ∧
     u2rNorm G 2 indA12 = 73 ∧ u2rNorm G 2 indB12 = 73 ∧
     u2rNorm G 3 indA12 = 253 ∧ u2rNorm G 3 indB12 = 253 ∧
     u2rNorm G 4 indA12 = 985 ∧ u2rNorm G 4 indB12 = 1009 ∧
     u2rNorm G 4 indA12 < u2rNorm G 4 indB12) :=
  ⟨fun _ G r f hf => (leng_milicevic_u2r_combinatorial_fiber_inverse G r f hf).2,
   u2r_strict_separation_mod12_exact⟩

/-- Target 4 discharged: Green–Peluse integer Log-Sum + `p ≥ 5` 3-cocycle integration vs char-3 obstruction. -/
theorem target_green_peluse_entropic_and_3cocycle :
    (∀ n (a b : Nat → Nat),
      (sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i)) ≤
      (sumNat n b) ^ (sumNat n a) * negEntProd n a) ∧
    (∀ (p : Nat) (V : Type), IsPrime p → 5 ≤ p → ∀ (S : SymTrilinearMod p V),
      ∃ P : V → Nat, ∀ x a b c : V,
        let add := S.add
        (P (add (add (add x a) b) c) + P (add x a) + P (add x b) + P (add x c)) % p =
        (P (add (add x a) b) + P (add (add x a) c) + P (add (add x b) c) + P x + S.T a b c) % p) ∧
    (∀ c0 c1 c2 c3 : Fin 3,
      let P := evalCubic 3 c0.1 c1.1 c2.1 c3.1
      (P ((0 + 1 + 1 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3)) % 3 ≠
      (P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P 0 + 1) % 3) :=
  ⟨nat_log_sum_ineq,
   fun _ _ hp h5 S => green_peluse_symmetric_3cocycle_integrates_all_p_ge_5 hp h5 S,
   fun c0 c1 c2 c3 => (char3_classical_cubic_obstruction c0 c1 c2 c3).2⟩

/-- Target 5 discharged: Universal `(B, k, w)` `4b` locality obstruction + exact `4c` EHPS algebraic optimum & powering brackets. -/
theorem target_triple_crown_scope_gates :
    (∀ B k w, 2 ≤ B → 1 ≤ w → 2 * w + 1 ≤ k →
      ∀ (Allowed A : Nat → Prop), IsWLocalDigitSet B k w Allowed A → A (B ^ w) →
      ¬ SquareDiffFreeOn (B ^ k) A) ∧
    (∀ p q : Nat, 24 * p ^ 2 * q ^ 2 ≤ (3 * q ^ 2 + 2 * p ^ 2) ^ 2) ∧
    (23520 ^ 901 < 2 ^ 1583 * 6959 ^ 901 ∧ 1583 * (200000 ^ 2) ≤ 901 * (265099 ^ 2)) ∧
    (448 ^ 1489 < 2 ^ 2708 * 127 ^ 1489 ∧ 2708 * (2000000 ^ 2) ≤ 1489 * (2697162 ^ 2)) :=
  ⟨fun _ _ _ hB hw hk Allowed A hloc ha => sarkozy_locality_obstruction_all_B_k_w hB hw hk Allowed A hloc ha,
   ehps_two_band_exact_algebraic_optimum.1,
   ehps_rational_witness_6959_23520_lt_265099,
   mixed_even_2d_127_448_lt_2697162⟩

/-- Target 6 discharged: Unified Collatz–Wielandt transfer engine, sub-2 rank-1 obstruction, and `4a`/`4c` strict escape witnesses. -/
theorem target_behrend4c_obstructions_and_escape :
    (∀ (m P Q : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat),
      (∀ i, i < m → P * v i ≤ Q * matVec m M v i) →
      ∀ t, P ^ t * sumNat m v ≤ Q ^ t * sumNat m (matPowVec m M t v)) ∧
    (∀ (m S : Nat) (u w v : Nat → Nat),
      let M := fun i j => u i * w j
      let tr := sumNat m (fun j => w j * u j)
      2 * tr ^ 2 ≤ S ^ 2 →
      ∀ t, 2 ^ t * (sumNat m (matPowVec m M (t + 1) v)) ^ 2 ≤
        S ^ (2 * t) * (sumNat m u * sumNat m (fun j => w j * v j)) ^ 2) ∧
    (is3APFreeCheck 16 carryCoupledSet16 = true ∧
      (4 / 2) ^ 2 < sumNat 16 (fun x => if carryCoupledSet16 x then 1 else 0)) ∧
    (isCapF3CubeCheck paraboloidCap27 = true ∧
      2 * 4 < sumNat 27 (fun i => if paraboloidCap27 i then 1 else 0)) :=
  ⟨fun _ _ _ M v hrow t => collatz_wielandt_total_mass_lower_all_t M v hrow t,
   matrix_half_rank_sub2_obstruction.1,
   ⟨even_radix_carry_coupled_strict_gain_witness.1, even_radix_carry_coupled_strict_gain_witness.2.2⟩,
   ⟨correlated_cap_graph_beats_product_ceiling.2.1, correlated_cap_graph_beats_product_ceiling.2.2.2⟩⟩

end PalomarWave9
