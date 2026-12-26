import Wave9Crowns.Core

/-!
# Wave9Crowns.GreenPeluseU4EntropicCore

**Pillar 3:** Pure-Integer Entropic `U^4` Core & All-Prime Symmetric 3-Cocycle
Integration (`Green & Peluse`, *A polynomial inverse theorem for the `U^4(F_p^n)`-norm*,
`arXiv:2612.13906`, Dec 2026):
- Exact log-free integer Log-Sum Inequality (`nat_log_sum_ineq`) proved purely from
  `Core.nat_am_gm_prod_le_sum_pow` (zero logarithms, zero reals, zero Mathlib!)
- Exact Integer Gibbs Inequality (`negentropy_gibbs_lower`), Subadditivity / Mutual
  Information Non-Negativity (`negentropy_subadditivity`), Deterministic Fiber
  Conditioning (`green_peluse_deterministic_fiber_conditioning`), and Conditional
  Independence Entropy Bound (`green_peluse_cond_indep_entropy_bound`)
- All-prime `p ≥ 5` symmetric 3-cocycle global cubic integration
  (`green_peluse_symmetric_3cocycle_integrates_all_p_ge_5`) via constructive `6^{-1} mod p`
- Exact 0-axiom Characteristic-2 and Characteristic-3 classical cubic obstructions
  (`char2_classical_cubic_obstruction`, `char3_classical_cubic_obstruction`)
- Explicit `REDUCTION_ONLY` polynomial-codimension `U^4` inverse glue theorem
  (`green_peluse_u4_polynomial_inverse_reduction`)

Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace Wave9Crowns
namespace GreenPeluse

open Wave9Crowns.Core

/-- Pure-`Nat` multiplicative negentropy `∏_{i < n} (c i)^(c i)` (equals `exp(-M * H(c) + M * log M)`). -/
def negEntProd (n : Nat) (c : Nat → Nat) : Nat :=
  prodNat n (fun i => (c i) ^ (c i))

/-- Helper: flattening a list of multiplicities `(a_0, ..., a_{n-1})` with value `x_i` repeated `a_i` times
yields exact sum `∑ a_i * x_i` and exact product `∏ x_i^(a_i)`. -/
theorem flat_am_gm_weighted (n : Nat) (a x : Nat → Nat) :
    (sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (x i) ^ (a i)) ≤
    (sumNat n (fun i => a i * x i)) ^ (sumNat n a) := by
  -- Construct an explicit flat array `flat : Nat → Nat` of length `M = sumNat n a`
  -- by induction on `n`, proving `∃ flat, sumNat (sumNat n a) flat = sumNat n (a * x) ∧ prodNat (sumNat n a) flat = prodNat n (x ^ a)`.
  have hflat : ∃ flat : Nat → Nat,
      sumNat (sumNat n a) flat = sumNat n (fun i => a i * x i) ∧
      prodNat (sumNat n a) flat = prodNat n (fun i => (x i) ^ (a i)) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0, by simp [sumNat], by simp [prodNat, sumNat]⟩
    | succ k ih =>
      obtain ⟨f0, hsum0, hprod0⟩ := ih
      let S := sumNat k a
      let flat : Nat → Nat := fun idx => if idx < S then f0 idx else x k
      refine ⟨flat, ?_, ?_⟩
      · simp only [sumNat]
        rw [sumNat_split S (a k)]
        have hL : sumNat S flat = sumNat S f0 :=
          sumNat_congr (fun idx hidx => by simp [flat, hidx])
        have hR : sumNat (a k) (fun i => flat (S + i)) = a k * x k := by
          have hc : sumNat (a k) (fun i => flat (S + i)) = sumNat (a k) (fun _ => x k) :=
            sumNat_congr (fun i _ => by simp [flat, show ¬ (S + i < S) by omega])
          rw [hc, sumNat_const]
        rw [hL, hsum0, hR]
      · simp only [sumNat, prodNat]
        have hpsplit : ∀ p q (g : Nat → Nat),
            prodNat (p + q) g = prodNat p g * prodNat q (fun i => g (p + i)) := by
          intro p q g
          induction q with
          | zero => simp [prodNat]
          | succ m ihm => rw [Nat.add_succ]; simp only [prodNat, ihm, Nat.mul_assoc]
        rw [hpsplit S (a k)]
        have hL : prodNat S flat = prodNat S f0 :=
          prodNat_congr (fun idx hidx => by simp [flat, hidx])
        have hR : prodNat (a k) (fun i => flat (S + i)) = (x k) ^ (a k) := by
          have hc : prodNat (a k) (fun i => flat (S + i)) = prodNat (a k) (fun _ => x k) :=
            prodNat_congr (fun i _ => by simp [flat, show ¬ (S + i < S) by omega])
          rw [hc]
          clear hL hpsplit hc
          induction (a k) with
          | zero => simp [prodNat]
          | succ m ihm => simp [prodNat, Nat.pow_succ, ihm]
        rw [hL, hprod0, hR]
  obtain ⟨flat, hsum, hprod⟩ := hflat
  have ham := nat_am_gm_prod_le_sum_pow (sumNat n a) flat
  rw [hsum, hprod] at ham
  exact ham

/-- **Theorem 3.1 (`nat_log_sum_ineq` — Exact Pure-Integer Log-Sum Inequality):**
For ALL `n : Nat` and ALL `a b : Nat → Nat`:
`(∑ a_i)^(∑ a_i) * ∏ b_i^(a_i) ≤ (∑ b_i)^(∑ a_i) * ∏ a_i^(a_i)`.
Proved purely from `flat_am_gm_weighted` with zero logarithms, zero reals, and zero `Classical.choice`! -/
theorem nat_log_sum_ineq (n : Nat) (a b : Nat → Nat) :
    (sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i)) ≤
    (sumNat n b) ^ (sumNat n a) * negEntProd n a := by
  let nz : Nat → Nat := fun i => if a i = 0 then 1 else a i
  have hnz_pos : ∀ i, 0 < nz i := by
    intro i; dsimp only [nz]; split <;> omega
  let A := prodNat n nz
  have hprod_pos : ∀ m (g : Nat → Nat), (∀ i, 0 < g i) → 0 < prodNat m g := by
    intro m g hg
    induction m with
    | zero => simp [prodNat]
    | succ k ih => simp only [prodNat]; exact Nat.mul_pos ih (hg k)
  have hA_pos : 0 < A := hprod_pos n nz hnz_pos
  have hnz_dvd : ∀ m i, i < m → nz i ∣ prodNat m nz := by
    intro m i hi
    induction m with
    | zero => omega
    | succ k ih =>
      simp only [prodNat]
      by_cases hik : i = k
      · rw [hik]; exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)
  let x : Nat → Nat := fun i => b i * (A / nz i)
  have hax : ∀ i, i < n → a i * x i = (if a i = 0 then 0 else b i * A) := by
    intro i hi
    by_cases ha0 : a i = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte, x]
      have hnz_eq : nz i = a i := by simp [nz, ha0]
      have hdvd : a i ∣ A := by rw [← hnz_eq]; exact hnz_dvd n i hi
      have hmul : a i * (A / a i) = A := Nat.mul_div_cancel' hdvd
      calc
        a i * (b i * (A / nz i)) = b i * (a i * (A / a i)) := by rw [hnz_eq]; ac_rfl
        _ = b i * A := by rw [hmul]
  have ham := flat_am_gm_weighted n a x
  -- Multiply both sides by `negEntProd n a`!
  have hmul_ne := Nat.mul_le_mul_right (negEntProd n a) ham
  -- Simplify LHS: `∏ x_i^(a_i) * ∏ a_i^(a_i) = A^(∑ a_i) * ∏ b_i^(a_i)`!
  have hlhs_prod : prodNat n (fun i => (x i) ^ (a i)) * negEntProd n a =
      A ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i)) := by
    unfold negEntProd
    have hcombine : ∀ m, (∀ i, i < m → a i * x i = (if a i = 0 then 0 else b i * A)) →
        prodNat m (fun i => (x i) ^ (a i)) * prodNat m (fun i => (a i) ^ (a i)) =
        A ^ (sumNat m a) * prodNat m (fun i => (b i) ^ (a i)) := by
      intro m hm
      induction m with
      | zero => simp [prodNat, sumNat]
      | succ k ih =>
        simp only [prodNat, sumNat]
        rw [Nat.pow_add]
        have hprev := ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
        have hstep : (x k) ^ (a k) * (a k) ^ (a k) = A ^ (a k) * (b k) ^ (a k) := by
          by_cases hak : a k = 0
          · simp [hak]
          · rw [← Nat.mul_pow, Nat.mul_comm (x k) (a k), hm k (Nat.lt_succ_self k)]
            simp only [hak, ↓reduceIte, Nat.mul_pow, Nat.mul_comm]
        calc
          prodNat k (fun i => x i ^ a i) * x k ^ a k * (prodNat k (fun i => a i ^ a i) * a k ^ a k)
            = (prodNat k (fun i => x i ^ a i) * prodNat k (fun i => a i ^ a i)) * (x k ^ a k * a k ^ a k) := by ac_rfl
          _ = (A ^ sumNat k a * prodNat k (fun i => b i ^ a i)) * (A ^ a k * b k ^ a k) := by rw [hprev, hstep]
          _ = A ^ sumNat k a * A ^ a k * (prodNat k (fun i => b i ^ a i) * b k ^ a k) := by ac_rfl
    exact hcombine n hax
  -- Simplify RHS: `∑ a_i * x_i ≤ (∑ b_i) * A`!
  have hsum_le : sumNat n (fun i => a i * x i) ≤ sumNat n b * A := by
    have hpt : ∀ i, i < n → a i * x i ≤ b i * A := by
      intro i hi
      rw [hax i hi]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have hle := sumNat_le_sumNat hpt
    rw [sumNat_mul_right] at hle
    exact hle
  have hpow_le : (sumNat n (fun i => a i * x i)) ^ (sumNat n a) ≤
      A ^ (sumNat n a) * (sumNat n b) ^ (sumNat n a) := by
    have h1 := nat_pow_le_pow_left hsum_le (sumNat n a)
    rw [Nat.mul_pow, Nat.mul_comm] at h1
    exact h1
  have hchain : A ^ (sumNat n a) * ((sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i))) ≤
      A ^ (sumNat n a) * ((sumNat n b) ^ (sumNat n a) * negEntProd n a) := by
    have hl : A ^ (sumNat n a) * ((sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i))) =
        (sumNat n a) ^ (sumNat n a) * prodNat n (fun i => (x i) ^ (a i)) * negEntProd n a := by
      calc
        _ = (sumNat n a) ^ (sumNat n a) * (A ^ (sumNat n a) * prodNat n (fun i => (b i) ^ (a i))) := by ac_rfl
        _ = (sumNat n a) ^ (sumNat n a) * (prodNat n (fun i => (x i) ^ (a i)) * negEntProd n a) := by rw [hlhs_prod]
        _ = _ := by ac_rfl
    have hr : (sumNat n (fun i => a i * x i)) ^ (sumNat n a) * negEntProd n a ≤
        A ^ (sumNat n a) * ((sumNat n b) ^ (sumNat n a) * negEntProd n a) := by
      have h1 := Nat.mul_le_mul_right (negEntProd n a) hpow_le
      simpa [Nat.mul_assoc] using h1
    rw [hl]
    exact Nat.le_trans hmul_ne hr
  exact Nat.le_of_mul_le_mul_left hchain (nat_pow_pos hA_pos (sumNat n a))

/-- **Theorem 3.2 (`negentropy_gibbs_lower` — Integer Gibbs Inequality `H(X) ≤ log n`):**
For EVERY `n : Nat` and EVERY count vector `c : Nat → Nat` with total `M = sumNat n c`:
`M ^ M ≤ n ^ M * negEntProd n c`. -/
theorem negentropy_gibbs_lower (n : Nat) (c : Nat → Nat) :
    (sumNat n c) ^ (sumNat n c) ≤ n ^ (sumNat n c) * negEntProd n c := by
  have h := nat_log_sum_ineq n c (fun _ => 1)
  have h1 : prodNat n (fun i => 1 ^ c i) = 1 := by
    have hc : prodNat n (fun i => 1 ^ c i) = prodNat n (fun _ => 1) :=
      prodNat_congr (fun i _ => Nat.one_pow _)
    rw [hc]
    clear h hc
    induction n with
    | zero => rfl
    | succ k ih => simp [prodNat, ih]
  rw [h1, Nat.mul_one, sumNat_const, Nat.mul_one] at h
  exact h

/-- **Theorem 3.3 (`negentropy_subadditivity` — Mutual Information Non-Negativity `H(X, Y) ≤ H(X) + H(Y)`):**
For ANY joint count table `J : Nat → Nat → Nat` on `[0, nx - 1] × [0, ny - 1]` with
`X`-marginal `mX x = ∑_y J x y`, `Y`-marginal `mY y = ∑_x J x y`, and total `M = ∑_x mX x > 0`:
`negEntProd nx mX * negEntProd ny mY ≤ M ^ M * ∏_{x < nx} negEntProd ny (J x)`! -/
theorem negentropy_subadditivity (nx ny : Nat) (J : Nat → Nat → Nat)
    (hM : 0 < sumNat nx (fun x => sumNat ny (fun y => J x y))) :
    let mX := fun x => sumNat ny (fun y => J x y)
    let mY := fun y => sumNat nx (fun x => J x y)
    let M := sumNat nx mX
    negEntProd nx mX * negEntProd ny mY ≤
      M ^ M * prodNat nx (fun x => negEntProd ny (fun y => J x y)) := by
  intro mX mY M
  have hny_pos : 0 < ny := by
    by_cases h0 : ny = 0
    · subst h0
      simp only [sumNat] at hM
      have hz : sumNat nx (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      omega
    · omega
  let a : Nat → Nat := fun idx => J (idx / ny) (idx % ny)
  let b : Nat → Nat := fun idx => mX (idx / ny) * mY (idx % ny)
  have hsum_grid : ∀ (m : Nat) (f : Nat → Nat → Nat),
      sumNat (m * ny) (fun idx => f (idx / ny) (idx % ny)) =
      sumNat m (fun x => sumNat ny (fun y => f x y)) := by
    intro m f
    induction m with
    | zero => simp [sumNat]
    | succ k ih =>
      rw [Nat.succ_mul, sumNat_split (k * ny) ny]
      simp only [sumNat, ih]
      congr 1
      apply sumNat_congr
      intro y hy
      have hd : (k * ny + y) / ny = k := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hny_pos, Nat.div_eq_of_lt hy, Nat.zero_add]
      have hm : (k * ny + y) % ny = y := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hd, hm]
  have hprod_grid : ∀ (m : Nat) (f : Nat → Nat → Nat),
      prodNat (m * ny) (fun idx => f (idx / ny) (idx % ny)) =
      prodNat m (fun x => prodNat ny (fun y => f x y)) := by
    intro m f
    induction m with
    | zero => simp [prodNat]
    | succ k ih =>
      have hpsplit : ∀ p q (g : Nat → Nat),
          prodNat (p + q) g = prodNat p g * prodNat q (fun i => g (p + i)) := by
        intro p q g
        induction q with
        | zero => simp [prodNat]
        | succ t iht => rw [Nat.add_succ]; simp only [prodNat, iht, Nat.mul_assoc]
      rw [Nat.succ_mul, hpsplit (k * ny) ny]
      simp only [prodNat, ih]
      congr 1
      apply prodNat_congr
      intro y hy
      have hd : (k * ny + y) / ny = k := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hny_pos, Nat.div_eq_of_lt hy, Nat.zero_add]
      have hm : (k * ny + y) % ny = y := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hd, hm]
  have hlog := nat_log_sum_ineq (nx * ny) a b
  have hsum_a : sumNat (nx * ny) a = M := hsum_grid nx J
  have hsum_b : sumNat (nx * ny) b = M * M := by
    have h1 := hsum_grid nx (fun x y => mX x * mY y)
    have h2 : sumNat nx (fun x => sumNat ny (fun y => mX x * mY y)) =
        sumNat nx mX * sumNat ny mY := by
      rw [sumNat_congr (fun x _ => sumNat_mul_left ny (mX x) mY), sumNat_mul_right]
    have h3 : sumNat ny mY = M := by
      dsimp only [M, mX, mY]
      exact (sumNat_swap nx ny J).symm
    rw [h1, h2, h3]
  have hprod_pow : ∀ (m : Nat) (c : Nat) (e : Nat → Nat),
      prodNat m (fun i => c ^ (e i)) = c ^ (sumNat m e) := by
    intro m c e
    induction m with
    | zero => simp [prodNat, sumNat]
    | succ k ih => simp only [prodNat, sumNat, ih, Nat.pow_add]
  have hprod_mul : ∀ (m : Nat) (f g : Nat → Nat),
      prodNat m (fun i => f i * g i) = prodNat m f * prodNat m g := by
    intro m f g
    induction m with
    | zero => simp [prodNat]
    | succ k ih => simp only [prodNat, ih]; ac_rfl
  have hprod_ones : ∀ m, prodNat m (fun _ => 1) = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp [prodNat, ih]
  have hprod_swap : ∀ (p q : Nat) (f : Nat → Nat → Nat),
      prodNat p (fun x => prodNat q (fun y => f x y)) =
      prodNat q (fun y => prodNat p (fun x => f x y)) := by
    intro p q f
    induction p with
    | zero =>
      simp only [prodNat]
      exact (hprod_ones q).symm
    | succ k ih => simp only [prodNat, ih, hprod_mul]
  have hprod_b : prodNat (nx * ny) (fun idx => (b idx) ^ (a idx)) =
      negEntProd nx mX * negEntProd ny mY := by
    have h1 := hprod_grid nx (fun x y => (mX x * mY y) ^ (J x y))
    have h2 : prodNat nx (fun x => prodNat ny (fun y => (mX x * mY y) ^ (J x y))) =
        prodNat nx (fun x => prodNat ny (fun y => (mX x) ^ (J x y))) *
        prodNat nx (fun x => prodNat ny (fun y => (mY y) ^ (J x y))) := by
      rw [← hprod_mul]
      apply prodNat_congr; intro x _
      rw [← hprod_mul]
      apply prodNat_congr; intro y _
      exact Nat.mul_pow _ _ _
    have hX : prodNat nx (fun x => prodNat ny (fun y => (mX x) ^ (J x y))) = negEntProd nx mX := by
      unfold negEntProd
      exact prodNat_congr (fun x _ => hprod_pow ny (mX x) (J x))
    have hY : prodNat nx (fun x => prodNat ny (fun y => (mY y) ^ (J x y))) = negEntProd ny mY := by
      rw [hprod_swap]
      unfold negEntProd
      exact prodNat_congr (fun y _ => hprod_pow nx (mY y) (fun x => J x y))
    rw [h1, h2, hX, hY]
  have hprod_a : negEntProd (nx * ny) a = prodNat nx (fun x => negEntProd ny (fun y => J x y)) := by
    unfold negEntProd
    exact hprod_grid nx (fun x y => (J x y) ^ (J x y))
  rw [hsum_a, hsum_b, hprod_b, hprod_a] at hlog
  have hMM : (M * M) ^ M = M ^ M * M ^ M := Nat.mul_pow M M M
  rw [hMM, Nat.mul_assoc] at hlog
  exact Nat.le_of_mul_le_mul_left hlog (nat_pow_pos hM M)

/-- **Theorem 3.4 (`green_peluse_deterministic_fiber_conditioning`):**
Exact pure-integer deterministic fiber conditioning (`∃ y0, H(X | Y = y0) ≤ H(X | Y)`):
For ANY joint table `J` on `[0, nx - 1] × [0, ny - 1]` with `Y`-marginals `mY y = ∑_x J x y`,
fiber negentropies `num y = negEntProd nx (fun x => J x y)`, and total `M = ∑_y mY y > 0`,
there exists an explicit non-empty fiber `y0 < ny` (`0 < mY y0`) such that
`(∏_y num y)^(mY y0) * (mY y0)^(M * mY y0) ≤ (∏_y (mY y)^(mY y))^(mY y0) * (num y0)^M`!
(Zero logarithms, zero reals, zero `Classical.choice`!) -/
theorem green_peluse_deterministic_fiber_conditioning (nx ny : Nat) (J : Nat → Nat → Nat)
    (hM : 0 < sumNat ny (fun y => sumNat nx (fun x => J x y))) :
    let mY := fun y => sumNat nx (fun x => J x y)
    let num := fun y => negEntProd nx (fun x => J x y)
    let M := sumNat ny mY
    ∃ y0, y0 < ny ∧ 0 < mY y0 ∧
      (prodNat ny num) ^ (mY y0) * ((mY y0) ^ (mY y0)) ^ M ≤
      (negEntProd ny mY) ^ (mY y0) * (num y0) ^ M := by
  intro mY num M
  -- Positivity of `num y`: every `k ^ k ≥ 1` (`0^0 = 1`)!
  have hpow_pos : ∀ k, 0 < k ^ k := by
    intro k; cases k with
    | zero => exact Nat.zero_lt_one
    | succ m => exact nat_pow_pos (Nat.succ_pos m) (m + 1)
  have hnum_pos : ∀ y, 0 < num y := by
    intro y; dsimp only [num, negEntProd]
    clear hM
    induction nx with
    | zero => simp [prodNat]
    | succ k ih => simp only [prodNat]; exact Nat.mul_pos ih (hpow_pos _)
  -- Also if `mY y = 0`, then `J x y = 0` for all `x < nx`, so `num y = 1` and `(mY y)^(mY y) = 1`!
  have hzero_fiber : ∀ y, mY y = 0 → num y = 1 := by
    intro y hy0
    have hall0 : ∀ x, x < nx → J x y = 0 := by
      intro x hx
      by_cases h0 : J x y = 0
      · exact h0
      · exfalso
        have hsp := sumNat_split x (nx - x) (fun i => J i y)
        have hlen : x + (nx - x) = nx := by omega
        rw [hlen] at hsp
        have hsp2 := sumNat_split 1 (nx - x - 1) (fun i => J (x + i) y)
        have hlen2 : 1 + (nx - x - 1) = nx - x := by omega
        rw [hlen2] at hsp2
        have hf : sumNat 1 (fun i => J (x + i) y) = J x y := by simp [sumNat]
        dsimp only [mY] at hy0
        rw [hsp, hsp2, hf] at hy0; omega
    dsimp only [num, negEntProd]
    have hc : prodNat nx (fun x => (J x y) ^ (J x y)) = prodNat nx (fun _ => 1) :=
      prodNat_congr (fun x hx => by rw [hall0 x hx])
    have hones : ∀ m, prodNat m (fun _ => 1) = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => simp [prodNat, ih]
    rw [hc, hones nx]
  -- Pick `y0 < ny` with `0 < mY y0` maximizing the normalized ratio `num y / (mY y)^(mY y)` per unit mass `mY y`,
  -- i.e. `∀ y < ny, 0 < mY y → (num y)^(mY y0) * ((mY y0)^(mY y0))^(mY y) ≤ ((mY y)^(mY y))^(mY y0) * (num y0)^(mY y)`.
  let den : Nat → Nat := fun y => (mY y) ^ (mY y)
  have hden_pos : ∀ y, 0 < den y := fun y => hpow_pos (mY y)
  have hmax : ∀ k, 0 < sumNat k mY →
      ∃ y0, y0 < k ∧ 0 < mY y0 ∧
        ∀ y, y < k → (num y) ^ (mY y0) * (den y0) ^ (mY y) ≤ (den y) ^ (mY y0) * (num y0) ^ (mY y) := by
    intro k hk
    induction k with
    | zero => simp [sumNat] at hk
    | succ s ih =>
      simp only [sumNat] at hk
      by_cases hs0 : mY s = 0
      · obtain ⟨y0, hy0, hmy0, hopt⟩ := ih (by omega)
        refine ⟨y0, Nat.lt_succ_of_lt hy0, hmy0, fun y hy => ?_⟩
        by_cases hys : y = s
        · rw [hys, hs0, hzero_fiber s hs0]
          dsimp only [den]; rw [hs0]; simp
        · exact hopt y (by omega)
      · by_cases hprev0 : sumNat s mY = 0
        · refine ⟨s, Nat.lt_succ_self s, by omega, fun y hy => ?_⟩
          by_cases hys : y = s
          · rw [hys]; exact Nat.le_of_eq (Nat.mul_comm _ _)
          · have hmy_zero : mY y = 0 := by
              by_cases h0 : mY y = 0
              · exact h0
              · exfalso
                have hsp := sumNat_split y (s - y) mY
                have hlen : y + (s - y) = s := by omega
                rw [hlen] at hsp
                have hsp2 := sumNat_split 1 (s - y - 1) (fun i => mY (y + i))
                have hlen2 : 1 + (s - y - 1) = s - y := by omega
                rw [hlen2] at hsp2
                have hf : sumNat 1 (fun i => mY (y + i)) = mY y := by simp [sumNat]
                rw [hsp, hsp2, hf] at hprev0; omega
            rw [hmy_zero, hzero_fiber y hmy_zero]
            dsimp only [den]; rw [hmy_zero]; simp
        · obtain ⟨y0, hy0, hmy0, hopt⟩ := ih (by omega)
          by_cases hcmp : (num y0) ^ (mY s) * (den s) ^ (mY y0) ≤ (den y0) ^ (mY s) * (num s) ^ (mY y0)
          · refine ⟨s, Nat.lt_succ_self s, by omega, fun y hy => ?_⟩
            by_cases hys : y = s
            · rw [hys]; exact Nat.le_of_eq (Nat.mul_comm _ _)
            · -- Transitivity of ratio order via multiplying by positive powers!
              have h1 := nat_pow_le_pow_left (hopt y (by omega)) (mY s)
              have h2 := nat_pow_le_pow_left hcmp (mY y)
              have hprod := Nat.mul_le_mul h1 h2
              -- Cancel positive factor `(num y0)^(mY y * mY s) * (den y0)^(mY y * mY s)`!
              have hfac_pos : 0 < (num y0) ^ (mY y * mY s) * (den y0) ^ (mY y * mY s) :=
                Nat.mul_pos (nat_pow_pos (hnum_pos y0) _) (nat_pow_pos (hden_pos y0) _)
              have hL : ((num y) ^ (mY y0) * (den y0) ^ (mY y)) ^ (mY s) *
                  ((num y0) ^ (mY s) * (den s) ^ (mY y0)) ^ (mY y) =
                  ((num y0) ^ (mY y * mY s) * (den y0) ^ (mY y * mY s)) *
                  ((num y) ^ (mY s) * (den s) ^ (mY y)) ^ (mY y0) := by
                simp only [Nat.mul_pow, ← Nat.pow_mul]
                have e1 : mY y0 * mY s = mY s * mY y0 := Nat.mul_comm _ _
                have e2 : mY s * mY y = mY y * mY s := Nat.mul_comm _ _
                have e3 : mY y0 * mY y = mY y * mY y0 := Nat.mul_comm _ _
                rw [e1, e2, e3]; ac_rfl
              have hR : ((den y) ^ (mY y0) * (num y0) ^ (mY y)) ^ (mY s) *
                  ((den y0) ^ (mY s) * (num s) ^ (mY y0)) ^ (mY y) =
                  ((num y0) ^ (mY y * mY s) * (den y0) ^ (mY y * mY s)) *
                  ((den y) ^ (mY s) * (num s) ^ (mY y)) ^ (mY y0) := by
                simp only [Nat.mul_pow, ← Nat.pow_mul]
                have e1 : mY y0 * mY s = mY s * mY y0 := Nat.mul_comm _ _
                have e2 : mY s * mY y = mY y * mY s := Nat.mul_comm _ _
                have e3 : mY y0 * mY y = mY y * mY y0 := Nat.mul_comm _ _
                rw [e1, e2, e3]; ac_rfl
              rw [hL, hR] at hprod
              have hpow_le := Nat.le_of_mul_le_mul_left hprod hfac_pos
              -- Extract `mY y0`-th root (`a^k ≤ b^k` with `k > 0` implies `a ≤ b`)!
              by_cases hok : (num y) ^ (mY s) * (den s) ^ (mY y) ≤ (den y) ^ (mY s) * (num s) ^ (mY y)
              · exact hok
              · exfalso
                have hgt : (den y) ^ (mY s) * (num s) ^ (mY y) < (num y) ^ (mY s) * (den s) ^ (mY y) := by omega
                have hpow_lt : ∀ (a b k : Nat), 0 < k → a < b → a ^ k < b ^ k := by
                  intro a b k hk0 hab
                  induction k with
                  | zero => omega
                  | succ t iht =>
                    cases t with
                    | zero => simpa using hab
                    | succ t' =>
                      rw [Nat.pow_succ, Nat.pow_succ]
                      exact Nat.mul_lt_mul_of_lt_of_lt (iht (Nat.succ_pos t')) hab
                have := hpow_lt _ _ (mY y0) hmy0 hgt
                omega
          · refine ⟨y0, Nat.lt_succ_of_lt hy0, hmy0, fun y hy => ?_⟩
            by_cases hys : y = s
            · rw [hys]
              have hnot : (den y0) ^ (mY s) * (num s) ^ (mY y0) < (num y0) ^ (mY s) * (den s) ^ (mY y0) := by omega
              rw [Nat.mul_comm (num s ^ mY y0) (den y0 ^ mY s), Nat.mul_comm (den s ^ mY y0) (num y0 ^ mY s)]
              omega
            · exact hopt y (by omega)
  obtain ⟨y0, hy0_lt, hmy0_pos, hopt⟩ := hmax ny hM
  refine ⟨y0, hy0_lt, hmy0_pos, ?_⟩
  -- Multiply `hopt y` over all `y < ny`!
  have hprod_all : ∀ k, k ≤ ny →
      (prodNat k num) ^ (mY y0) * (den y0) ^ (sumNat k mY) ≤
      (prodNat k den) ^ (mY y0) * (num y0) ^ (sumNat k mY) := by
    intro k hk
    induction k with
    | zero => simp [prodNat, sumNat]
    | succ s ih =>
      simp only [prodNat, sumNat]
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add, Nat.pow_add]
      have h1 := ih (by omega)
      have h2 := hopt s (by omega)
      have hmul := Nat.mul_le_mul h1 h2
      have hL : prodNat s num ^ mY y0 * den y0 ^ sumNat s mY * (num s ^ mY y0 * den y0 ^ mY s) =
          prodNat s num ^ mY y0 * num s ^ mY y0 * (den y0 ^ sumNat s mY * den y0 ^ mY s) := by ac_rfl
      have hR : prodNat s den ^ mY y0 * num y0 ^ sumNat s mY * (den s ^ mY y0 * num y0 ^ mY s) =
          prodNat s den ^ mY y0 * den s ^ mY y0 * (num y0 ^ sumNat s mY * num y0 ^ mY s) := by ac_rfl
      rw [hL, hR] at hmul
      exact hmul
  exact hprod_all ny (Nat.le_refl ny)

/-- **Theorem 3.5 (`green_peluse_cond_indep_entropy_bound`):**
Exact fiberwise conditional subadditivity over a shared variable `Z ∈ {0, ..., nz - 1}`:
For any 3-way joint distribution `J(z, x, y)` whose `Z`-slices `mZ z > 0` are non-empty,
`∏_z (negEntProd nx (mXZ z) * negEntProd ny (mYZ z)) ≤ negEntProd nz mZ * ∏_z ∏_x negEntProd ny (J z x)`
(i.e. `H(X, Y | Z) ≤ H(X | Z) + H(Y | Z)` in exact integer arithmetic!). -/
theorem green_peluse_cond_indep_entropy_bound (nz nx ny : Nat) (J : Nat → Nat → Nat → Nat)
    (hpos : ∀ z, z < nz → 0 < sumNat nx (fun x => sumNat ny (fun y => J z x y))) :
    let mXZ := fun z x => sumNat ny (fun y => J z x y)
    let mYZ := fun z y => sumNat nx (fun x => J z x y)
    let mZ := fun z => sumNat nx (fun x => mXZ z x)
    prodNat nz (fun z => negEntProd nx (mXZ z) * negEntProd ny (mYZ z)) ≤
      negEntProd nz mZ * prodNat nz (fun z => prodNat nx (fun x => negEntProd ny (fun y => J z x y))) := by
  intro mXZ mYZ mZ
  unfold negEntProd
  have hind : ∀ k, k ≤ nz →
      prodNat k (fun z => negEntProd nx (mXZ z) * negEntProd ny (mYZ z)) ≤
      prodNat k (fun z => (mZ z) ^ (mZ z)) *
      prodNat k (fun z => prodNat nx (fun x => negEntProd ny (fun y => J z x y))) := by
    intro k hk
    induction k with
    | zero => simp [prodNat]
    | succ s ih =>
      simp only [prodNat]
      have h1 := ih (by omega)
      have h2 := negentropy_subadditivity nx ny (J s) (hpos s (by omega))
      have hmul := Nat.mul_le_mul h1 h2
      have hR : prodNat s (fun z => mZ z ^ mZ z) *
          prodNat s (fun z => prodNat nx (fun x => negEntProd ny (fun y => J z x y))) *
          (mZ s ^ mZ s * prodNat nx (fun x => negEntProd ny (fun y => J s x y))) =
          prodNat s (fun z => mZ z ^ mZ z) * mZ s ^ mZ s *
          (prodNat s (fun z => prodNat nx (fun x => negEntProd ny (fun y => J z x y))) *
           prodNat nx (fun x => negEntProd ny (fun y => J s x y))) := by ac_rfl
      rw [hR] at hmul
      exact hmul
  exact hind nz (Nat.le_refl nz)

/-! ### All-Prime `p ≥ 5` Symmetric 3-Cocycle Integration & Char-2/3 Obstructions -/

/-- Additive trilinear symmetric form modulo `p` on an abstract abelian additive type `V`. -/
structure SymTrilinearMod (p : Nat) (V : Type) where
  add : V → V → V
  T : V → V → V → Nat
  sym12 : ∀ a b c, T a b c % p = T b a c % p
  sym23 : ∀ a b c, T a b c % p = T a c b % p
  lin1 : ∀ a1 a2 b c, T (add a1 a2) b c % p = (T a1 b c + T a2 b c) % p

theorem SymTrilinearMod.lin2 {p : Nat} {V : Type} (S : SymTrilinearMod p V) (a b1 b2 c : V) :
    S.T a (S.add b1 b2) c % p = (S.T a b1 c + S.T a b2 c) % p := by
  rw [S.sym12, S.lin1, Nat.add_mod, S.sym12 b1 a c, S.sym12 b2 a c, ← Nat.add_mod]

theorem SymTrilinearMod.lin3 {p : Nat} {V : Type} (S : SymTrilinearMod p V) (a b c1 c2 : V) :
    S.T a b (S.add c1 c2) % p = (S.T a b c1 + S.T a b c2) % p := by
  rw [S.sym23, S.lin2, Nat.add_mod, S.sym23 a c1 b, S.sym23 a c2 b, ← Nat.add_mod]

/-- Exact 3rd finite-difference expansion of the diagonal `D(x) = T(x, x, x)` modulo `p`:
`D(x+a+b+c) + D(x+a) + D(x+b) + D(x+c) ≡ D(x+a+b) + D(x+a+c) + D(x+b+c) + D(x) + 6 * T(a, b, c) (mod p)`. -/
theorem sym_trilinear_diag_third_diff {p : Nat} {V : Type} (S : SymTrilinearMod p V)
    (x a b c : V) :
    let D := fun v => S.T v v v
    let add := S.add
    (D (add (add (add x a) b) c) + D (add x a) + D (add x b) + D (add x c)) % p =
    (D (add (add x a) b) + D (add (add x a) c) + D (add (add x b) c) + D x + 6 * S.T a b c) % p := by
  intro D add
  -- First prove exact 1st difference: `D(u + v) ≡ D(u) + 3*T(u,u,v) + 3*T(u,v,v) + D(v) (mod p)`.
  have hD1 : ∀ u v, D (add u v) % p = (D u + 3 * S.T u u v + 3 * S.T u v v + D v) % p := by
    intro u v
    dsimp only [D]
    have e1 : S.T (add u v) (add u v) (add u v) % p =
        (S.T u (add u v) (add u v) + S.T v (add u v) (add u v)) % p := S.lin1 u v _ _
    have e2 : S.T u (add u v) (add u v) % p =
        (S.T u u (add u v) + S.T u v (add u v)) % p := S.lin2 u u v _
    have e3 : S.T v (add u v) (add u v) % p =
        (S.T v u (add u v) + S.T v v (add u v)) % p := S.lin2 v u v _
    have s_uuv : S.T u v u % p = S.T u u v % p := S.sym23 u v u
    have s_vu1 : S.T v u u % p = S.T u u v % p := by rw [S.sym12, S.sym23]
    have s_vuv : S.T v u v % p = S.T u v v % p := S.sym12 v u v
    have s_vvu : S.T v v u % p = S.T u v v % p := by rw [S.sym23, S.sym12]
    have hmod_add : ∀ x1 x2 y1 y2, x1 % p = y1 % p → x2 % p = y2 % p → (x1 + x2) % p = (y1 + y2) % p := by
      intro x1 x2 y1 y2 h1 h2; rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
    have pA : S.T u u (add u v) % p = (S.T u u u + S.T u u v) % p := S.lin3 u u u v
    have pB : S.T u v (add u v) % p = (S.T u u v + S.T u v v) % p := by
      rw [S.lin3]; exact hmod_add _ _ _ _ s_uuv rfl
    have pC : S.T v u (add u v) % p = (S.T u u v + S.T u v v) % p := by
      rw [S.lin3]; exact hmod_add _ _ _ _ s_vu1 s_vuv
    have pD : S.T v v (add u v) % p = (S.T u v v + S.T v v v) % p := by
      rw [S.lin3]; exact hmod_add _ _ _ _ s_vvu rfl
    have hstep1 : S.T (add u v) (add u v) (add u v) % p =
        ((S.T u u (add u v) + S.T u v (add u v)) + (S.T v u (add u v) + S.T v v (add u v))) % p := by
      rw [e1]; exact hmod_add _ _ _ _ e2 e3
    have hstep2 : ((S.T u u (add u v) + S.T u v (add u v)) + (S.T v u (add u v) + S.T v v (add u v))) % p =
        (((S.T u u u + S.T u u v) + (S.T u u v + S.T u v v)) +
         ((S.T u u v + S.T u v v) + (S.T u v v + S.T v v v))) % p :=
      hmod_add _ _ _ _ (hmod_add _ _ _ _ pA pB) (hmod_add _ _ _ _ pC pD)
    rw [hstep1, hstep2]
    congr 1; omega
  have hQ1 : ∀ u b c, S.T (add u b) (add u b) c % p =
      (S.T u u c + 2 * S.T u b c + S.T b b c) % p := by
    intro u b c
    have hmod_add : ∀ x1 x2 y1 y2, x1 % p = y1 % p → x2 % p = y2 % p → (x1 + x2) % p = (y1 + y2) % p := by
      intro x1 x2 y1 y2 h1 h2; rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
    have hbu : S.T b u c % p = S.T u b c % p := S.sym12 b u c
    have h1 : S.T (add u b) (add u b) c % p =
        ((S.T u u c + S.T u b c) + (S.T b u c + S.T b b c)) % p := by
      rw [S.lin1]; exact hmod_add _ _ _ _ (S.lin2 u u b c) (S.lin2 b u b c)
    have h2 : ((S.T u u c + S.T u b c) + (S.T b u c + S.T b b c)) % p =
        ((S.T u u c + S.T u b c) + (S.T u b c + S.T b b c)) % p :=
      hmod_add _ _ _ _ rfl (hmod_add _ _ _ _ hbu rfl)
    rw [h1, h2]
    congr 1; omega
  -- Helper: 2nd difference `D(u + b + c) + D(u) ≡ D(u + b) + D(u + c) + 6 * T(u, b, c) + 3 * T(b, b, c) + 3 * T(b, c, c)`!
  have hD2 : ∀ u b c,
      (D (add (add u b) c) + D u) % p =
      (D (add u b) + D (add u c) + 6 * S.T u b c + 3 * S.T b b c + 3 * S.T b c c) % p := by
    intro u b c
    have hL : (D (add (add u b) c) + D u) % p =
        (D (add u b) + 3 * (S.T u u c + 2 * S.T u b c + S.T b b c) +
         3 * (S.T u c c + S.T b c c) + D c + D u) % p := by
      rw [Nat.add_mod, hD1 (add u b) c, ← Nat.add_mod]
      have h1 : (3 * S.T (add u b) (add u b) c) % p = (3 * (S.T u u c + 2 * S.T u b c + S.T b b c)) % p := by
        rw [Nat.mul_mod, hQ1 u b c, ← Nat.mul_mod]
      have h2 : (3 * S.T (add u b) c c) % p = (3 * (S.T u c c + S.T b c c)) % p := by
        rw [Nat.mul_mod, S.lin1 u b c c, ← Nat.mul_mod]
      -- Push mods through addition cleanly:
      have hadd_mod_congr : ∀ x1 y1 x2 y2, x1 % p = y1 % p → x2 % p = y2 % p →
          (x1 + x2) % p = (y1 + y2) % p := fun x1 y1 x2 y2 h1 h2 => by
        rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      exact hadd_mod_congr _ _ _ _ (hadd_mod_congr _ _ _ _ (hadd_mod_congr _ _ _ _
        (hadd_mod_congr _ _ _ _ rfl h1) h2) rfl) rfl
    have hR : (D (add u b) + D (add u c) + 6 * S.T u b c + 3 * S.T b b c + 3 * S.T b c c) % p =
        (D (add u b) + (D u + 3 * S.T u u c + 3 * S.T u c c + D c) +
         6 * S.T u b c + 3 * S.T b b c + 3 * S.T b c c) % p := by
      have hadd_mod_congr : ∀ x1 y1 x2 y2, x1 % p = y1 % p → x2 % p = y2 % p →
          (x1 + x2) % p = (y1 + y2) % p := fun x1 y1 x2 y2 h1 h2 => by
        rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      exact hadd_mod_congr _ _ _ _ (hadd_mod_congr _ _ _ _ (hadd_mod_congr _ _ _ _
        (hadd_mod_congr _ _ _ _ rfl (hD1 u c)) rfl) rfl) rfl
    rw [hL, hR]
    congr 1; omega
  -- Now combine `hD2 (add x a) b c` and `hD2 x b c`!
  have h1 := hD2 (add x a) b c
  have h2 := hD2 x b c
  have h6 : (6 * S.T (add x a) b c) % p = (6 * S.T x b c + 6 * S.T a b c) % p := by
    rw [Nat.mul_mod, S.lin1 x a b c, ← Nat.mul_mod, Nat.mul_add]
  have hL_comb : (D (add (add (add x a) b) c) + D (add x a) +
      (D (add x b) + D (add x c) + 6 * S.T x b c + 3 * S.T b b c + 3 * S.T b c c)) % p =
      (D (add (add x a) b) + D (add (add x a) c) + 6 * S.T x b c + 6 * S.T a b c +
       3 * S.T b b c + 3 * S.T b c c + (D (add (add x b) c) + D x)) % p := by
    have hc1 : (D (add (add (add x a) b) c) + D (add x a)) % p =
        (D (add (add x a) b) + D (add (add x a) c) + 6 * S.T x b c + 6 * S.T a b c +
         3 * S.T b b c + 3 * S.T b c c) % p := by
      rw [h1]
      have hadd_mod_congr : ∀ x1 y1 x2 y2, x1 % p = y1 % p → x2 % p = y2 % p →
          (x1 + x2) % p = (y1 + y2) % p := fun x1 y1 x2 y2 ha hb => by
        rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
      have hmid : (D (add (add x a) b) + D (add (add x a) c) + 6 * S.T (add x a) b c +
          3 * S.T b b c + 3 * S.T b c c) % p =
          (D (add (add x a) b) + D (add (add x a) c) + (6 * S.T x b c + 6 * S.T a b c) +
          3 * S.T b b c + 3 * S.T b c c) % p :=
        hadd_mod_congr _ _ _ _ (hadd_mod_congr _ _ _ _
          (hadd_mod_congr _ _ _ _ rfl h6) rfl) rfl
      rw [hmid]; congr 1; omega
    rw [Nat.add_mod, hc1, ← h2, ← Nat.add_mod]
  -- Cancel the common summand `S_comm = 6 * S.T x b c + 3 * S.T b b c + 3 * S.T b c c` modulo `p`!
  let S_comm := 6 * S.T x b c + 3 * S.T b b c + 3 * S.T b c c
  let LHS := D (add (add (add x a) b) c) + D (add x a) + D (add x b) + D (add x c)
  let RHS := D (add (add x a) b) + D (add (add x a) c) + D (add (add x b) c) + D x + 6 * S.T a b c
  have hcancel : (LHS + S_comm) % p = (RHS + S_comm) % p := by
    have hL1 : LHS + S_comm =
        D (add (add (add x a) b) c) + D (add x a) +
        (D (add x b) + D (add x c) + 6 * S.T x b c + 3 * S.T b b c + 3 * S.T b c c) := by
      dsimp only [LHS, S_comm]; omega
    have hR1 : RHS + S_comm =
        D (add (add x a) b) + D (add (add x a) c) + 6 * S.T x b c + 6 * S.T a b c +
        3 * S.T b b c + 3 * S.T b c c + (D (add (add x b) c) + D x) := by
      dsimp only [RHS, S_comm]; omega
    rw [hL1, hR1]
    exact hL_comb
  -- Cancel `+ S_comm` modulo `p`:
  by_cases hp0 : p = 0
  · subst hp0; simp at hcancel; omega
  · have hp_pos : 0 < p := by omega
    have hl_lt : LHS % p < p := Nat.mod_lt LHS hp_pos
    have hr_lt : RHS % p < p := Nat.mod_lt RHS hp_pos
    have hs_lt : S_comm % p < p := Nat.mod_lt S_comm hp_pos
    rw [Nat.add_mod LHS S_comm p, Nat.add_mod RHS S_comm p] at hcancel
    -- If `(a + s) % p = (b + s) % p` with `a, b, s < p`, then `a = b`!
    have hmod_cancel : ∀ a b s, a < p → b < p → s < p → (a + s) % p = (b + s) % p → a = b := by
      intro a b s ha hb hs heq
      have hge_mod : ∀ u, p ≤ u → u < 2 * p → u % p = u - p := by
        intro u hu1 hu2
        conv => lhs; rw [show u = (u - p) + 1 * p by omega]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : a + s < p
      · by_cases h2 : b + s < p
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
        · rw [Nat.mod_eq_of_lt h1, hge_mod (b + s) (by omega) (by omega)] at heq; omega
      · by_cases h2 : b + s < p
        · rw [hge_mod (a + s) (by omega) (by omega), Nat.mod_eq_of_lt h2] at heq; omega
        · rw [hge_mod (a + s) (by omega) (by omega), hge_mod (b + s) (by omega) (by omega)] at heq; omega
    exact hmod_cancel (LHS % p) (RHS % p) (S_comm % p) hl_lt hr_lt hs_lt hcancel

/-- **Theorem 3.6 (`green_peluse_symmetric_3cocycle_integrates_all_p_ge_5`):**
For EVERY prime `p ≥ 5` and EVERY symmetric trilinear form `S : SymTrilinearMod p V`,
there exists a global classical cubic potential `P : V → Nat` (`P(x) = 6^{-1} T(x, x, x) mod p`)
whose 3rd discrete derivative equals `T(a, b, c) mod p` identically across all `x, a, b, c : V`! -/
theorem green_peluse_symmetric_3cocycle_integrates_all_p_ge_5 {p : Nat} {V : Type}
    (hp : IsPrime p) (h5 : 5 ≤ p) (S : SymTrilinearMod p V) :
    ∃ P : V → Nat, ∀ x a b c : V,
      let add := S.add
      (P (add (add (add x a) b) c) + P (add x a) + P (add x b) + P (add x c)) % p =
      (P (add (add x a) b) + P (add (add x a) c) + P (add (add x b) c) + P x + S.T a b c) % p := by
  obtain ⟨inv6, _, hinv6⟩ := inv6_mod_prime_ge_5 hp h5
  let P : V → Nat := fun v => (inv6 * S.T v v v) % p
  refine ⟨P, fun x a b c => ?_⟩
  let add := S.add
  have hdiag := sym_trilinear_diag_third_diff S x a b c
  have hmul : (inv6 * (S.T (add (add (add x a) b) c) (add (add (add x a) b) c) (add (add (add x a) b) c) +
      S.T (add x a) (add x a) (add x a) + S.T (add x b) (add x b) (add x b) +
      S.T (add x c) (add x c) (add x c))) % p =
      (inv6 * (S.T (add (add x a) b) (add (add x a) b) (add (add x a) b) +
      S.T (add (add x a) c) (add (add x a) c) (add (add x a) c) +
      S.T (add (add x b) c) (add (add x b) c) (add (add x b) c) +
      S.T x x x + 6 * S.T a b c)) % p := by
    rw [Nat.mul_mod, hdiag, ← Nat.mul_mod]
  have hmod_add : ∀ x1 x2 y1 y2, x1 % p = y1 % p → x2 % p = y2 % p → (x1 + x2) % p = (y1 + y2) % p := by
    intro x1 x2 y1 y2 h1 h2; rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
  have hmod_push4 : ∀ u1 u2 u3 u4,
      (u1 % p + u2 % p + u3 % p + u4 % p) % p = (u1 + u2 + u3 + u4) % p := by
    intro u1 u2 u3 u4
    exact hmod_add _ _ _ _ (hmod_add _ _ _ _ (hmod_add _ _ _ _ (Nat.mod_mod u1 p) (Nat.mod_mod u2 p))
      (Nat.mod_mod u3 p)) (Nat.mod_mod u4 p)
  have hmod_push5 : ∀ u1 u2 u3 u4 u5,
      (u1 % p + u2 % p + u3 % p + u4 % p + u5) % p = (u1 + u2 + u3 + u4 + u5) % p := by
    intro u1 u2 u3 u4 u5
    rw [Nat.add_mod, hmod_push4, ← Nat.add_mod]
  have h6t : (inv6 * (6 * S.T a b c)) % p = S.T a b c % p := by
    have hassoc : inv6 * (6 * S.T a b c) = (6 * inv6) * S.T a b c := by ac_rfl
    rw [hassoc, Nat.mul_mod, hinv6, Nat.one_mul, Nat.mod_mod]
  dsimp only [P]
  rw [hmod_push4, hmod_push5]
  have hL : inv6 * S.T (add (add (add x a) b) c) (add (add (add x a) b) c) (add (add (add x a) b) c) +
      inv6 * S.T (add x a) (add x a) (add x a) + inv6 * S.T (add x b) (add x b) (add x b) +
      inv6 * S.T (add x c) (add x c) (add x c) =
      inv6 * (S.T (add (add (add x a) b) c) (add (add (add x a) b) c) (add (add (add x a) b) c) +
      S.T (add x a) (add x a) (add x a) + S.T (add x b) (add x b) (add x b) +
      S.T (add x c) (add x c) (add x c)) := by
    simp only [Nat.mul_add]
  have hR : (inv6 * S.T (add (add x a) b) (add (add x a) b) (add (add x a) b) +
      inv6 * S.T (add (add x a) c) (add (add x a) c) (add (add x a) c) +
      inv6 * S.T (add (add x b) c) (add (add x b) c) (add (add x b) c) +
      inv6 * S.T x x x + S.T a b c) % p =
      (inv6 * (S.T (add (add x a) b) (add (add x a) b) (add (add x a) b) +
      S.T (add (add x a) c) (add (add x a) c) (add (add x a) c) +
      S.T (add (add x b) c) (add (add x b) c) (add (add x b) c) +
      S.T x x x + 6 * S.T a b c)) % p := by
    rw [Nat.add_mod _ (S.T a b c), ← h6t, ← Nat.add_mod]
    congr 1
    simp only [Nat.mul_add]
  rw [hL, hR]
  exact hmul

/-- Classical univariate cubic polynomial `c0 + c1*x + c2*x^2 + c3*x^3 (mod p)`. -/
def evalCubic (p c0 c1 c2 c3 x : Nat) : Nat :=
  (c0 + c1 * x + c2 * x * x + c3 * x * x * x) % p

/-- **Theorem 3.7 (`char2_classical_cubic_obstruction` — Zero-Axiom Sharp `p = 2` Obstruction):**
Over `F_2`, EVERY classical cubic polynomial `P` satisfies `Δ_1 Δ_1 Δ_1 P(0) ≡ 0 (mod 2)` identically,
so NO classical cubic polynomial over `F_2` integrates the nonzero symmetric 3-cocycle
`T(a, b, c) = a * b * c (mod 2)` (`T(1, 1, 1) = 1`). Proved by kernel reduction (zero axioms). -/
theorem char2_classical_cubic_obstruction :
    ∀ c0 c1 c2 c3 : Fin 2,
      let P := evalCubic 2 c0.1 c1.1 c2.1 c3.1
      (P ((0 + 1 + 1 + 1) % 2) + P ((0 + 1) % 2) + P ((0 + 1) % 2) + P ((0 + 1) % 2)) % 2 =
      (P ((0 + 1 + 1) % 2) + P ((0 + 1 + 1) % 2) + P ((0 + 1 + 1) % 2) + P 0) % 2 ∧
      (P ((0 + 1 + 1 + 1) % 2) + P ((0 + 1) % 2) + P ((0 + 1) % 2) + P ((0 + 1) % 2)) % 2 ≠
      (P ((0 + 1 + 1) % 2) + P ((0 + 1 + 1) % 2) + P ((0 + 1 + 1) % 2) + P 0 + 1) % 2 := by
  decide

/-- **Theorem 3.8 (`char3_classical_cubic_obstruction` — Zero-Axiom Sharp `p = 3` Obstruction):**
Over `F_3`, EVERY classical cubic polynomial `P` satisfies `Δ_1 Δ_1 Δ_1 P(0) = 6 * c3 ≡ 0 (mod 3)`,
so NO classical cubic polynomial over `F_3` integrates the nonzero symmetric 3-cocycle
`T(a, b, c) = a * b * c (mod 3)` (`T(1, 1, 1) = 1`). Proved by kernel reduction (zero axioms). -/
theorem char3_classical_cubic_obstruction :
    ∀ c0 c1 c2 c3 : Fin 3,
      let P := evalCubic 3 c0.1 c1.1 c2.1 c3.1
      (P ((0 + 1 + 1 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3)) % 3 =
      (P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P 0) % 3 ∧
      (P ((0 + 1 + 1 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3) + P ((0 + 1) % 3)) % 3 ≠
      (P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P ((0 + 1 + 1) % 3) + P 0 + 1) % 3 := by
  decide

/-- **Theorem 3.9 (`green_peluse_single_atom_codim_bound`):**
Exact single-atom codimension consequence of an entropy deficit:
If a subset `S` of a universe of size `p^n` has size `|S| * p^C ≥ p^n` (codimension `≤ C`),
and every fiber `z` of a projection onto `p^r` atoms has size `≤ K`, then `p^n ≤ p^(C + r) * K`. -/
theorem green_peluse_single_atom_codim_bound {p n C r K S_sz : Nat}
    (hcodim : p ^ n ≤ S_sz * p ^ C)
    (hfib : S_sz ≤ p ^ r * K) :
    p ^ n ≤ p ^ (C + r) * K := by
  have h1 := Nat.mul_le_mul_right (p ^ C) hfib
  have h2 := Nat.le_trans hcodim h1
  have hre : p ^ r * K * p ^ C = p ^ (C + r) * K := by
    rw [Nat.pow_add]; ac_rfl
  rw [hre] at h2
  exact h2

/-- **Theorem 3.10 (`green_peluse_u4_polynomial_inverse_reduction` — `REDUCTION_ONLY`):**
Explicit kernel-checked conditional reduction (`REDUCTION_ONLY` — open upstream
formalization of the full `arXiv:2612.13906` Marton/BSG/symmetry arguments remains
unformalized and is explicitly separated here!):
Given a prime `p ≥ 5` and an upstream hypothesis `H_Sym3Cocycle` producing a symmetric
trilinear 3-cocycle `S` on `V` together with a correlation transfer `H_CorrFromPotential`,
our proved Theorem 3.6 discharges the classical cubic potential `P : V → Nat` automatically. -/
theorem green_peluse_u4_polynomial_inverse_reduction {p : Nat} {V : Type}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (H_Sym3Cocycle : SymTrilinearMod p V)
    (TargetCorr : (V → Nat) → Prop)
    (H_CorrFromPotential : ∀ P : V → Nat,
      (∀ x a b c : V,
        let add := H_Sym3Cocycle.add
        (P (add (add (add x a) b) c) + P (add x a) + P (add x b) + P (add x c)) % p =
        (P (add (add x a) b) + P (add (add x a) c) + P (add (add x b) c) + P x + H_Sym3Cocycle.T a b c) % p) →
      TargetCorr P) :
    ∃ P : V → Nat, TargetCorr P := by
  obtain ⟨P, hP⟩ := green_peluse_symmetric_3cocycle_integrates_all_p_ge_5 hp h5 H_Sym3Cocycle
  exact ⟨P, H_CorrFromPotential P hP⟩

end GreenPeluse
end Wave9Crowns
