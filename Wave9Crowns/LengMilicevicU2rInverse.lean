import Wave9Crowns.Core

/-!
# Wave9Crowns.LengMilicevicU2rInverse

**Pillar 2:** Exact Finite-Group Kelley–Meka / Leng–Milićević `U^{2, r}` Uniformity
Norms (`arXiv:2612.23392`, Dec 2026):
- Exact `(2, r)`-grid identity `u2rNorm G r f = ∑_x (diffConv G f x)^r`
- Non-negativity, `r = 1` mass-squared identity, and exact integer power-mean /
  Hölder monotonicity tower `(u2rNorm G 1 f)^r ≤ n^(r - 1) * u2rNorm G r f`
  and `(u2rNorm G (r + 1) f)^2 ≤ u2rNorm G r f * u2rNorm G (r + 2) f`
- Exact 3-AP count control by `U^2` and `U^{2, 2r}` over odd-order cyclic groups
- Physical-space dependent-random-choice multi-shift dense fiber inverse
  (`∃ y_1 ... y_r ∈ A, |A|^r * |⋂ (A - y_j)| ≥ u2rNorm G r 1_A`, zero Fourier!)
- Zero-axiom exact `ℤ/12ℤ` separation witness: `A = {0,1,2,3,5}` vs `B = {0,1,2,6,8}`
  sharing identical `|A| = |B| = 5`, identical `U^2` energy `E_2 = 73`, AND identical
  `U^{2, 3}` energy `E_3 = 253`, yet strictly separated at `U^{2, 4}`: `985 < 1009`!

Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace Wave9Crowns
namespace LengMilicevic

open Wave9Crowns.Core

/-- Finite abelian group structure on `{0, ..., n - 1}`. -/
structure FinAbGroup (n : Nat) where
  n_pos : 0 < n
  add : Nat → Nat → Nat
  sub : Nat → Nat → Nat
  zero : Nat
  zero_lt : zero < n
  add_lt : ∀ x y, x < n → y < n → add x y < n
  sub_lt : ∀ x y, x < n → y < n → sub x y < n
  add_comm : ∀ x y, x < n → y < n → add x y = add y x
  add_assoc : ∀ x y z, x < n → y < n → z < n → add (add x y) z = add x (add y z)
  add_zero : ∀ x, x < n → add x zero = x
  sub_add_cancel : ∀ x y, x < n → y < n → add (sub x y) y = x
  add_sub_cancel : ∀ x y, x < n → y < n → sub (add x y) y = x

/-- Canonical cyclic group `ℤ / nℤ` for any `n > 0`. -/
def cyclicGroup (n : Nat) (hn : 0 < n) : FinAbGroup n where
  n_pos := hn
  add := fun x y => (x + y) % n
  sub := fun x y => (x + (n - y % n)) % n
  zero := 0
  zero_lt := hn
  add_lt := fun x y _ _ => Nat.mod_lt _ hn
  sub_lt := fun x y _ _ => Nat.mod_lt _ hn
  add_comm := fun x y _ _ => by rw [Nat.add_comm]
  add_assoc := fun x y z _ _ _ => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc]
  add_zero := fun x hx => by rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  sub_add_cancel := fun x y hx hy => by
    have hym : y % n = y := Nat.mod_eq_of_lt hy
    rw [hym, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : x + (n - y) + y = x + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  add_sub_cancel := fun x y hx hy => by
    have hym : y % n = y := Nat.mod_eq_of_lt hy
    rw [hym, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : x + y + (n - y) = x + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- Translation bijection invariance of `sumNat` over any `FinAbGroup n`. -/
theorem sumNat_group_translate {n : Nat} (G : FinAbGroup n) (s : Nat) (hs : s < n)
    (f : Nat → Nat) :
    sumNat n (fun x => f (G.add x s)) = sumNat n f := by
  -- Prove via double-counting indicator `∑_x ∑_y [y = x + s] f(y)`!
  have hind : ∀ m (g : Nat → Nat) (a : Nat), a < m →
      sumNat m (fun y => if y = a then g y else 0) = g a := by
    intro m g a ha
    induction m with
    | zero => omega
    | succ k ih =>
      simp only [sumNat]
      by_cases hak : a = k
      · rw [hak]
        have h0 : sumNat k (fun y => if y = k then g y else 0) = 0 := by
          have : sumNat k (fun y => if y = k then g y else 0) = sumNat k (fun _ => 0) :=
            sumNat_congr (fun y hy => by simp [show y ≠ k by omega])
          rw [this, sumNat_const, Nat.mul_zero]
        simp [h0]
      · have hne : k ≠ a := by omega
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact ih (by omega)
  calc
    sumNat n (fun x => f (G.add x s))
      = sumNat n (fun x => sumNat n (fun y => if y = G.add x s then f y else 0)) :=
        sumNat_congr (fun x hx => (hind n f (G.add x s) (G.add_lt x s hx hs)).symm)
    _ = sumNat n (fun y => sumNat n (fun x => if y = G.add x s then f y else 0)) :=
        sumNat_swap n n _
    _ = sumNat n (fun y => sumNat n (fun x => if x = G.sub y s then f y else 0)) := by
        apply sumNat_congr
        intro y hy
        apply sumNat_congr
        intro x hx
        have hiff : (y = G.add x s) ↔ (x = G.sub y s) :=
          ⟨fun h => by rw [h, G.add_sub_cancel x s hx hs],
           fun h => by rw [h, G.sub_add_cancel y s hy hs]⟩
        simp only [hiff]
    _ = sumNat n f :=
        sumNat_congr (fun y hy => hind n (fun _ => f y) (G.sub y s) (G.sub_lt y s hy hs))

/-- Autocorrelation / difference convolution `(f * f̃)(x) = ∑_{y ∈ G} f(y) f(y + x)`. -/
def diffConv {n : Nat} (G : FinAbGroup n) (f : Nat → Nat) (x : Nat) : Nat :=
  sumNat n (fun y => f y * f (G.add y x))

/-- Unnormalized Kelley–Meka / Leng–Milićević `U^{2, r}` norm:
`u2rNorm G r f = ∑_{x ∈ G} (diffConv G f x) ^ r`.
At `r = 2`, this is the exact additive energy `E_2(f) = ‖f‖_{U^2}^4`. -/
def u2rNorm {n : Nat} (G : FinAbGroup n) (r : Nat) (f : Nat → Nat) : Nat :=
  sumNat n (fun x => (diffConv G f x) ^ r)

/-- Exact `(2, r)`-grid count summed over `r`-tuples `y_1, ..., y_r` with fixed shift `x`. -/
def tupleWeight {n : Nat} (G : FinAbGroup n) (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => sumNat n (fun y => f y * f (G.add y x) * tupleWeight G f x r)

/-- **Theorem 2.1 (`u2r_grid_eq_conv_power`):**
For EVERY finite abelian group `G`, EVERY `r : Nat`, and EVERY `f : Nat → Nat`,
the `(2, r)`-grid count equals the `r`-th moment of the difference convolution `u2rNorm G r f`. -/
theorem u2r_grid_eq_conv_power {n : Nat} (G : FinAbGroup n) (r : Nat) (f : Nat → Nat) :
    sumNat n (fun x => tupleWeight G f x r) = u2rNorm G r f := by
  unfold u2rNorm
  apply sumNat_congr
  intro x _
  induction r with
  | zero => simp [tupleWeight]
  | succ m ih =>
    simp only [tupleWeight, ih, Nat.pow_succ]
    rw [sumNat_mul_right, Nat.mul_comm]
    rfl

/-- Exact `r = 1` identity: `u2rNorm G 1 f = (∑_{x ∈ G} f(x)) ^ 2`. -/
theorem u2r_r1_eq_mass_sq {n : Nat} (G : FinAbGroup n) (f : Nat → Nat) :
    u2rNorm G 1 f = (sumNat n f) ^ 2 := by
  unfold u2rNorm diffConv
  have hpow1 : sumNat n (fun x => (sumNat n (fun y => f y * f (G.add y x))) ^ 1) =
      sumNat n (fun x => sumNat n (fun y => f y * f (G.add y x))) :=
    sumNat_congr (fun x _ => Nat.pow_one _)
  rw [hpow1, sumNat_swap]
  have hinner : ∀ y, y < n → sumNat n (fun x => f y * f (G.add y x)) = f y * sumNat n f := by
    intro y hy
    rw [sumNat_mul_left]
    congr 1
    have hcomm : sumNat n (fun x => f (G.add y x)) = sumNat n (fun x => f (G.add x y)) :=
      sumNat_congr (fun x hx => by rw [G.add_comm y x hy hx])
    rw [hcomm]
    exact sumNat_group_translate G y hy f
  rw [sumNat_congr hinner, sumNat_mul_right, Nat.pow_succ, Nat.pow_one]

/-- Pure-`Nat` power-mean (Hölder/Jensen) inequality for ALL `r ≥ 1` and `n ≥ 1`:
`(∑_{i < n} a_i) ^ r ≤ n ^ (r - 1) * ∑_{i < n} a_i ^ r` (zero Mathlib, choice-free). -/
theorem nat_power_mean_le {n r : Nat} (hn : 0 < n) (hr : 1 ≤ r) (a : Nat → Nat) :
    (sumNat n a) ^ r ≤ n ^ (r - 1) * sumNat n (fun i => (a i) ^ r) := by
  -- Tangent-line inequality over `Int`: `v^(m) * ((m+1)*u - m*v) ≤ u^(m+1)` for `u, v ≥ 0`.
  have htan : ∀ (m : Nat) (u v : Int), 0 ≤ u → 0 ≤ v →
      v ^ m * (((m : Int) + 1) * u - (m : Int) * v) ≤ u ^ (m + 1) := by
    intro m u v hu hv
    induction m with
    | zero =>
      simp only [Int.pow_zero, Int.one_mul, Int.natCast_zero, Int.zero_mul,
                 Int.sub_zero, Int.zero_add, Nat.zero_add, Int.pow_one]
      exact Int.le_refl u
    | succ t iht =>
      have hsq : 0 ≤ ((t : Int) + 1) * v ^ t * ((u - v) * (u - v)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.pow_nonneg hv)) (int_mul_self_nonneg _)
      have hmul_ih : 0 ≤ u * (u ^ (t + 1) - v ^ t * (((t : Int) + 1) * u - (t : Int) * v)) :=
        Int.mul_nonneg hu (by omega)
      have hring : ∀ (T ut vt : Int),
          u * ut - vt * v * ((T + 1 + 1) * u - (T + 1) * v) =
          u * (ut - vt * ((T + 1) * u - T * v)) + (T + 1) * vt * ((u - v) * (u - v)) := by
        intro T ut vt
        have hA : (T + 1) * vt * ((u - v) * (u - v)) =
            (T + 1) * vt * (u * u) - 2 * ((T + 1) * vt * (u * v)) + (T + 1) * vt * (v * v) := by
          have hsq' : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
          rw [hsq', Int.mul_add, Int.mul_sub]
          have h2m : (T + 1) * vt * (2 * (u * v)) = 2 * ((T + 1) * vt * (u * v)) := by ac_rfl
          rw [h2m]
        have hB : u * (ut - vt * ((T + 1) * u - T * v)) =
            u * ut - (T + 1) * vt * (u * u) + T * vt * (u * v) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
          have c1 : u * (vt * ((T + 1) * u)) = (T + 1) * vt * (u * u) := by ac_rfl
          have c2 : u * (vt * (T * v)) = T * vt * (u * v) := by ac_rfl
          rw [c1, c2]; omega
        have hC : vt * v * ((T + 1 + 1) * u - (T + 1) * v) =
            (T + 2) * vt * (u * v) - (T + 1) * vt * (v * v) := by
          rw [Int.mul_sub]
          have c3 : vt * v * ((T + 1 + 1) * u) = (T + 2) * vt * (u * v) := by
            have hT2 : T + 1 + 1 = T + 2 := by omega
            rw [hT2]; ac_rfl
          have c4 : vt * v * ((T + 1) * v) = (T + 1) * vt * (v * v) := by ac_rfl
          rw [c3, c4]
        have hD : 2 * ((T + 1) * vt * (u * v)) - T * vt * (u * v) = (T + 2) * vt * (u * v) := by
          have e1 : 2 * ((T + 1) * vt * (u * v)) = (2 * (T + 1)) * (vt * (u * v)) := by ac_rfl
          have e2 : T * vt * (u * v) = T * (vt * (u * v)) := by ac_rfl
          have e3 : (T + 2) * vt * (u * v) = (T + 2) * (vt * (u * v)) := by ac_rfl
          rw [e1, e2, e3, ← Int.sub_mul]
          congr 1; omega
        rw [hA, hB, hC]
        omega
      have hid : u ^ (t + 1 + 1) - v ^ (t + 1) * (((t + 1 : Nat) + 1 : Int) * u - ((t + 1 : Nat) : Int) * v) =
          u * (u ^ (t + 1) - v ^ t * (((t : Int) + 1) * u - (t : Int) * v)) +
          ((t : Int) + 1) * v ^ t * ((u - v) * (u - v)) := by
        have hvt1 : v ^ (t + 1) = v ^ t * v := Int.pow_succ v t
        have hut2 : u ^ (t + 1 + 1) = u * u ^ (t + 1) := by rw [Int.pow_succ, Int.mul_comm]
        have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
        rw [hvt1, hut2, hcast]
        exact hring (t : Int) (u ^ (t + 1)) (v ^ t)
      omega
  let m := r - 1
  have hrm : m + 1 = r := by omega
  let S : Int := (sumNat n a : Int)
  have hS_nn : 0 ≤ S := Int.natCast_nonneg _
  have hpt : ∀ i, i < n →
      S ^ m * (((m : Int) + 1) * ((n : Int) * (a i : Int)) - (m : Int) * S) ≤
      ((n : Int) * (a i : Int)) ^ r := by
    intro i _
    have hnn : 0 ≤ (n : Int) * (a i : Int) := Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (a i))
    have h := htan m ((n : Int) * (a i : Int)) S hnn hS_nn
    rw [hrm] at h
    exact h
  have hsum := sumInt_le_sumInt hpt
  rw [sumInt_mul_left, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_const] at hsum
  have hcastS : sumInt n (fun i => (a i : Int)) = S := sumInt_natCast n a
  rw [hcastS] at hsum
  have hlhs : S ^ m * (((m : Int) + 1) * ((n : Int) * S) - (n : Int) * ((m : Int) * S)) =
      (n : Int) * S ^ r := by
    have hinner : ((m : Int) + 1) * ((n : Int) * S) - (n : Int) * ((m : Int) * S) = (n : Int) * S := by
      have p1 : ((m : Int) + 1) * ((n : Int) * S) = (m : Int) * ((n : Int) * S) + (n : Int) * S := by
        rw [Int.add_mul, Int.one_mul]
      have p2 : (n : Int) * ((m : Int) * S) = (m : Int) * ((n : Int) * S) := by ac_rfl
      rw [p1, p2]; omega
    rw [hinner, ← hrm, Int.pow_succ]
    ac_rfl
  have hrhs : sumInt n (fun i => ((n : Int) * (a i : Int)) ^ r) =
      (n : Int) * ((n ^ m * sumNat n (fun i => (a i) ^ r) : Nat) : Int) := by
    have h1 : sumInt n (fun i => ((n : Int) * (a i : Int)) ^ r) =
        sumInt n (fun i => (n : Int) ^ r * (a i : Int) ^ r) :=
      sumInt_congr (fun i _ => Int.mul_pow)
    rw [h1, sumInt_mul_left]
    have h2 : sumInt n (fun i => (a i : Int) ^ r) = (sumNat n (fun i => (a i) ^ r) : Int) := by
      have hc : sumInt n (fun i => (a i : Int) ^ r) = sumInt n (fun i => ((a i ^ r : Nat) : Int)) :=
        sumInt_congr (fun i _ => (Int.natCast_pow (a i) r).symm)
      rw [hc, sumInt_natCast]
    rw [h2, ← hrm, Int.pow_succ]
    simp only [Int.natCast_mul, Int.natCast_pow]
    ac_rfl
  rw [hlhs, hrhs] at hsum
  have hdiv := Int.le_of_mul_le_mul_left hsum (by omega : (0 : Int) < (n : Int))
  have hSr : S ^ r = (((sumNat n a) ^ r : Nat) : Int) := by simp [S, Int.natCast_pow]
  rw [hSr] at hdiv
  exact Int.ofNat_le.mp hdiv

/-- **Theorem 2.2 (`u2r_monotonicity_holder`):**
Complete integer Hölder & log-convexity tower for Kelley–Meka `U^{2, r}` norms:
1. For ALL `r ≥ 1`: `(∑ f)^(2r) = (u2rNorm G 1 f)^r ≤ n^(r - 1) * u2rNorm G r f`.
2. For ALL `r`: `(u2rNorm G (r + 1) f)^2 ≤ u2rNorm G r f * u2rNorm G (r + 2) f` (log-convexity!).
3. For ALL `r`: `(u2rNorm G r f)^2 ≤ n * u2rNorm G (2 * r) f`. -/
theorem u2r_monotonicity_holder {n : Nat} (G : FinAbGroup n) (f : Nat → Nat) :
    (∀ r, 1 ≤ r → (u2rNorm G 1 f) ^ r ≤ n ^ (r - 1) * u2rNorm G r f) ∧
    (∀ r, (u2rNorm G (r + 1) f) ^ 2 ≤ u2rNorm G r f * u2rNorm G (r + 2) f) ∧
    (∀ r, (u2rNorm G r f) ^ 2 ≤ n * u2rNorm G (2 * r) f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    unfold u2rNorm
    have h1 : sumNat n (fun x => (diffConv G f x) ^ 1) = sumNat n (fun x => diffConv G f x) :=
      sumNat_congr (fun x _ => Nat.pow_one _)
    rw [h1]
    exact nat_power_mean_le G.n_pos hr (fun x => diffConv G f x)
  · intro r
    -- Cauchy–Schwarz on `a_x = d_x^(r)`? Wait: to handle odd `r` too without fractional powers,
    -- notice `(∑ d^{r+1})^2 ≤ (∑ d^r)(∑ d^{r+2})` is `∑_x ∑_y d_x^r d_y^r (d_x - d_y)^2 ≥ 0`!!
    let d := fun x => diffConv G f x
    have hlag : ∀ x y, (0 : Int) ≤
        ((d x : Int) ^ r * (d y : Int) ^ r) * (((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int))) :=
      fun x y => Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg _))
        (Int.pow_nonneg (Int.natCast_nonneg _))) (int_mul_self_nonneg _)
    have hterm : ∀ x y,
        ((d x : Int) ^ r * (d y : Int) ^ r) * (((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int))) =
        (d x : Int) ^ (r + 2) * (d y : Int) ^ r + (d x : Int) ^ r * (d y : Int) ^ (r + 2) -
        2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)) := by
      intro x y
      have hsq : ((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int)) =
          (d x : Int) * (d x : Int) - 2 * ((d x : Int) * (d y : Int)) + (d y : Int) * (d y : Int) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (d y : Int) (d x : Int)]; omega
      rw [hsq, Int.mul_add, Int.mul_sub]
      have h1 : (d x : Int) ^ r * (d y : Int) ^ r * ((d x : Int) * (d x : Int)) =
          (d x : Int) ^ (r + 2) * (d y : Int) ^ r := by
        have hx2 : (d x : Int) ^ (r + 2) = (d x : Int) ^ r * (d x : Int) * (d x : Int) := by
          rw [Int.pow_succ, Int.pow_succ]
        rw [hx2]; ac_rfl
      have h2 : (d x : Int) ^ r * (d y : Int) ^ r * (2 * ((d x : Int) * (d y : Int))) =
          2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)) := by
        rw [Int.pow_succ, Int.pow_succ]; ac_rfl
      have h3 : (d x : Int) ^ r * (d y : Int) ^ r * ((d y : Int) * (d y : Int)) =
          (d x : Int) ^ r * (d y : Int) ^ (r + 2) := by
        have hy2 : (d y : Int) ^ (r + 2) = (d y : Int) ^ r * (d y : Int) * (d y : Int) := by
          rw [Int.pow_succ, Int.pow_succ]
        rw [hy2]; ac_rfl
      rw [h1, h2, h3]; omega
    have hnn : 0 ≤ sumInt n (fun x => sumInt n (fun y =>
        ((d x : Int) ^ r * (d y : Int) ^ r) * (((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int))))) :=
      sumInt_nonneg (fun x _ => sumInt_nonneg (fun y _ => hlag x y))
    have hcast_u : ∀ k, sumInt n (fun x => (d x : Int) ^ k) = (u2rNorm G k f : Int) := by
      intro k; unfold u2rNorm
      have hc : sumInt n (fun x => (d x : Int) ^ k) = sumInt n (fun x => (((d x) ^ k : Nat) : Int)) :=
        sumInt_congr (fun x _ => (Int.natCast_pow (d x) k).symm)
      rw [hc, sumInt_natCast]
    have hexpand : sumInt n (fun x => sumInt n (fun y =>
        ((d x : Int) ^ r * (d y : Int) ^ r) * (((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int))))) =
        2 * ((u2rNorm G r f : Int) * (u2rNorm G (r + 2) f : Int) -
             (u2rNorm G (r + 1) f : Int) * (u2rNorm G (r + 1) f : Int)) := by
      have hs1 : sumInt n (fun x => sumInt n (fun y =>
          ((d x : Int) ^ r * (d y : Int) ^ r) * (((d x : Int) - (d y : Int)) * ((d x : Int) - (d y : Int))))) =
          sumInt n (fun x => sumInt n (fun y => (d x : Int) ^ (r + 2) * (d y : Int) ^ r)) +
          sumInt n (fun x => sumInt n (fun y => (d x : Int) ^ r * (d y : Int) ^ (r + 2))) -
          sumInt n (fun x => sumInt n (fun y => 2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)))) := by
        calc
          _ = sumInt n (fun x => sumInt n (fun y =>
                (d x : Int) ^ (r + 2) * (d y : Int) ^ r + (d x : Int) ^ r * (d y : Int) ^ (r + 2) -
                2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)))) :=
              sumInt_congr (fun x _ => sumInt_congr (fun y _ => hterm x y))
          _ = sumInt n (fun x =>
                (sumInt n (fun y => (d x : Int) ^ (r + 2) * (d y : Int) ^ r) +
                 sumInt n (fun y => (d x : Int) ^ r * (d y : Int) ^ (r + 2))) -
                sumInt n (fun y => 2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)))) :=
              sumInt_congr (fun x _ => by rw [sumInt_sub, sumInt_add])
          _ = _ := by rw [sumInt_sub, sumInt_add]
      have hfactor : ∀ a b, sumInt n (fun x => sumInt n (fun y => (d x : Int) ^ a * (d y : Int) ^ b)) =
          (u2rNorm G a f : Int) * (u2rNorm G b f : Int) := by
        intro a b
        calc
          sumInt n (fun x => sumInt n (fun y => (d x : Int) ^ a * (d y : Int) ^ b))
            = sumInt n (fun x => (d x : Int) ^ a * sumInt n (fun y => (d y : Int) ^ b)) :=
              sumInt_congr (fun x _ => sumInt_mul_left n _ _)
          _ = sumInt n (fun x => (u2rNorm G b f : Int) * (d x : Int) ^ a) :=
              sumInt_congr (fun x _ => by rw [hcast_u b, Int.mul_comm])
          _ = (u2rNorm G b f : Int) * (u2rNorm G a f : Int) := by rw [sumInt_mul_left, hcast_u a]
          _ = (u2rNorm G a f : Int) * (u2rNorm G b f : Int) := Int.mul_comm _ _
      have hf3 : sumInt n (fun x => sumInt n (fun y => 2 * ((d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1)))) =
          2 * ((u2rNorm G (r + 1) f : Int) * (u2rNorm G (r + 1) f : Int)) := by
        calc
          _ = sumInt n (fun x => 2 * sumInt n (fun y => (d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1))) :=
              sumInt_congr (fun x _ => sumInt_mul_left n 2 _)
          _ = 2 * sumInt n (fun x => sumInt n (fun y => (d x : Int) ^ (r + 1) * (d y : Int) ^ (r + 1))) :=
              sumInt_mul_left n 2 _
          _ = 2 * ((u2rNorm G (r + 1) f : Int) * (u2rNorm G (r + 1) f : Int)) := by rw [hfactor]
      rw [hs1, hfactor (r + 2) r, hfactor r (r + 2), hf3, Int.mul_comm (u2rNorm G (r + 2) f : Int)]
      omega
    rw [hexpand] at hnn
    have hpow2 : ((u2rNorm G (r + 1) f) ^ 2 : Nat) = u2rNorm G (r + 1) f * u2rNorm G (r + 1) f := by
      simp [Nat.pow_succ]
    rw [hpow2]
    have hleI : ((u2rNorm G (r + 1) f * u2rNorm G (r + 1) f : Nat) : Int) ≤
        ((u2rNorm G r f * u2rNorm G (r + 2) f : Nat) : Int) := by
      simp only [Int.natCast_mul]; omega
    exact Int.ofNat_le.mp hleI
  · intro r
    unfold u2rNorm
    have hcs := nat_cauchy_schwarz_ones n (fun x => (diffConv G f x) ^ r)
    have hmul : sumNat n (fun x => (diffConv G f x) ^ r * (diffConv G f x) ^ r) =
        sumNat n (fun x => (diffConv G f x) ^ (2 * r)) := by
      apply sumNat_congr
      intro x _
      rw [← Nat.pow_add]
      congr 1; omega
    rw [hmul] at hcs
    exact hcs

/-- Exact 3-AP count over `G`: `∑_{y, d} f(y - d) f(y) f(y + d)`. -/
def count3AP {n : Nat} (G : FinAbGroup n) (f : Nat → Nat) : Nat :=
  sumNat n (fun y => f y * sumNat n (fun d => f (G.sub y d) * f (G.add y d)))

/-- **Theorem 2.3 (`u2r_3ap_convolution_control`):**
Over ANY odd-order cyclic group `ℤ / nℤ` (`n % 2 = 1`), the 3-AP count is strictly
controlled by the `U^2` norm AND every higher Kelley–Meka `U^{2, 2r}` norm (`r ≥ 1`):
1. `count3AP G f ^ 2 ≤ (∑ f^2) * u2rNorm G 2 f`
2. `count3AP G f ^ (2 * r) ≤ (∑ f^2) ^ r * n ^ (r - 1) * u2rNorm G (2 * r) f`. -/
theorem u2r_3ap_convolution_control {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (f : Nat → Nat) :
    let G := cyclicGroup n hn
    (count3AP G f) ^ 2 ≤ sumNat n (fun x => f x * f x) * u2rNorm G 2 f ∧
    ∀ r, 1 ≤ r →
      (count3AP G f) ^ (2 * r) ≤
        (sumNat n (fun x => f x * f x)) ^ r * n ^ (r - 1) * u2rNorm G (2 * r) f := by
  intro G
  let symConv : Nat → Nat := fun y => sumNat n (fun d => f (G.sub y d) * f (G.add y d))
  -- Step 1: Cauchy–Schwarz in `y`: `count3AP^2 ≤ (∑ f^2) * (∑ symConv^2)`.
  have hcs_y : (count3AP G f) ^ 2 ≤
      sumNat n (fun y => f y * f y) * sumNat n (fun y => symConv y * symConv y) := by
    have hcs := int_cauchy_schwarz n (fun y => (f y : Int)) (fun y => (symConv y : Int))
    have hc1 : sumInt n (fun y => (f y : Int) * (symConv y : Int)) = (count3AP G f : Int) := by
      unfold count3AP
      have hc : sumInt n (fun y => (f y : Int) * (symConv y : Int)) =
          sumInt n (fun y => ((f y * symConv y : Nat) : Int)) :=
        sumInt_congr (fun y _ => (Int.natCast_mul (f y) (symConv y)).symm)
      rw [hc, sumInt_natCast]
    have hc2 : sumInt n (fun y => (f y : Int) * (f y : Int)) = (sumNat n (fun y => f y * f y) : Int) := by
      have hc : sumInt n (fun y => (f y : Int) * (f y : Int)) =
          sumInt n (fun y => ((f y * f y : Nat) : Int)) :=
        sumInt_congr (fun y _ => (Int.natCast_mul (f y) (f y)).symm)
      rw [hc, sumInt_natCast]
    have hc3 : sumInt n (fun y => (symConv y : Int) * (symConv y : Int)) =
        (sumNat n (fun y => symConv y * symConv y) : Int) := by
      have hc : sumInt n (fun y => (symConv y : Int) * (symConv y : Int)) =
          sumInt n (fun y => ((symConv y * symConv y : Nat) : Int)) :=
        sumInt_congr (fun y _ => (Int.natCast_mul (symConv y) (symConv y)).symm)
      rw [hc, sumInt_natCast]
    rw [hc1, hc2, hc3] at hcs
    have hsq : ((count3AP G f : Int)) ^ 2 = (((count3AP G f) ^ 2 : Nat) : Int) := by
      simp [Int.natCast_pow]
    have hrhs : (sumNat n (fun y => f y * f y) : Int) * (sumNat n (fun y => symConv y * symConv y) : Int) =
        ((sumNat n (fun y => f y * f y) * sumNat n (fun y => symConv y * symConv y) : Nat) : Int) := by
      simp [Int.natCast_mul]
    rw [hsq, hrhs] at hcs
    exact Int.ofNat_le.mp hcs
  -- Step 2: Exact bijection `(y, d1, d2) ↔ (h, a, b)` for odd `n` proving `∑ symConv^2 = u2rNorm G 2 f`!
  -- Wait: for fixed `y, d1, d2`, set `a = y - d1`, `b = y - d2`, `h = d1 + d2`!
  -- Check: `y + d1 = b + h` (`(y - d2) + (d1 + d2) = y + d1`!) and `y + d2 = a + h` (`(y - d1) + (d1 + d2) = y + d2`!)!!
  -- HOLD ON! Does `(y, d1, d2) ↦ (h, a, b)` even NEED `2` to be invertible?!
  -- Check! Given `(h, a, b)`, we need `y - d1 = a`, `y - d2 = b`, `d1 + d2 = h`!
  -- Adding first two: `2y - (d1 + d2) = a + b`, so `2y = a + b + h`!
  -- Since `n` is odd, `inv2 := (n + 1) / 2` satisfies `(2 * inv2) % n = 1`, so `y = inv2 * (a + b + h) % n` is UNIQUE!
  let inv2 := (n + 1) / 2
  have h2inv : (2 * inv2) % n = 1 % n := by
    have heq : 2 * inv2 = n + 1 := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  have hsym_eq : sumNat n (fun y => symConv y * symConv y) = u2rNorm G 2 f := by
    -- Helper: indicator sum
    have hind : ∀ (g : Nat → Nat) (a : Nat), a < n →
        sumNat n (fun x => if x = a then g x else 0) = g a := by
      intro g a ha
      have hgen : ∀ m, a < m → sumNat m (fun x => if x = a then g x else 0) = g a := by
        intro m ham
        induction m with
        | zero => omega
        | succ k ih =>
          simp only [sumNat]
          by_cases hak : a = k
          · rw [hak]
            have h0 : sumNat k (fun x => if x = k then g x else 0) = 0 := by
              have : sumNat k (fun x => if x = k then g x else 0) = sumNat k (fun _ => 0) :=
                sumNat_congr (fun x hx => by simp [show x ≠ k by omega])
              rw [this, sumNat_const, Nat.mul_zero]
            simp [h0]
          · have hne : k ≠ a := by omega
            simp only [hne, ↓reduceIte, Nat.add_zero]
            exact ih (by omega)
      exact hgen n ha
    -- Step A: Expand LHS as triple sum over `(y, d1, d2)`.
    have hL : sumNat n (fun y => symConv y * symConv y) =
        sumNat n (fun y => sumNat n (fun d1 => sumNat n (fun d2 =>
          f (G.sub y d1) * f (G.add y d1) * (f (G.sub y d2) * f (G.add y d2))))) := by
      apply sumNat_congr
      intro y _
      dsimp only [symConv]
      rw [← sumNat_mul_right]
      apply sumNat_congr
      intro d1 _
      rw [sumNat_mul_left]
    -- Step B: Expand RHS `u2rNorm G 2 f` as triple sum over `(h, a, b)`.
    have hR : u2rNorm G 2 f =
        sumNat n (fun h => sumNat n (fun a => sumNat n (fun b =>
          f a * f (G.add a h) * (f b * f (G.add b h))))) := by
      unfold u2rNorm diffConv
      apply sumNat_congr
      intro h _
      rw [Nat.pow_succ, Nat.pow_one, ← sumNat_mul_right]
      apply sumNat_congr
      intro a _
      rw [sumNat_mul_left]
    -- Step C: Both equal the 4-sum `∑_h ∑_a ∑_b ∑_y [2y ≡ a+b+h (mod n)] f(a) f(a+h) f(b) f(b+h)`!
    -- Even cleaner: for fixed `(y, d1)`, substitute `h = G.add d1 d2` (`d2 = G.sub h d1`) using `sumNat_group_translate`!
    -- Wait: check that!!
    -- For fixed `y, d1`, as `d2` ranges over `0..n-1`, `h = d1 + d2` ranges over `0..n-1`!
    --Wait: even simpler!!
    -- Rewrite `∑_y ∑_{d1} ∑_{d2} f(y-d1) f(y+d1) f(y-d2) f(y+d2)`:
    -- 1. In the inner sum over `d2`, shift `d2 ↦ d2 - d1`? No, substitute `h = d1 + d2`:
    --    For fixed `(y, d1, h)`, `d2 = h - d1`, so:
    --    `y - d1 = a`, `y + d2 = y + h - d1 = a + h`!!
    --    `y - d2 = y + d1 - h`, `y + d1 = (y + d1 - h) + h`!!
    -- 2. NOW SWAP `h` TO THE OUTSIDE!
    -- 3. For fixed `h` and `y`, substitute `a = y - d1`: then `d1 = y - a` and `y + d1 = 2y - a`,
    --    so `b := y - d2 = 2y - a - h`!
    -- 4. NOW SWAP `a` OUTSIDE `y`! For fixed `(h, a)`, as `y` ranges over `0..n-1`,
    --    `b = (2 * y - a - h) % n` IS A BIJECTION ON `0..n-1` BECAUSE `n` IS ODD!!
    -- OH!! MY!! GOD!! THAT'S ONLY 3 ONE-VARIABLE BIJECTIONS (ZERO 4-SUMS!)!!
    have hstep1 : sumNat n (fun y => sumNat n (fun d1 => sumNat n (fun d2 =>
        f (G.sub y d1) * f (G.add y d1) * (f (G.sub y d2) * f (G.add y d2))))) =
        sumNat n (fun y => sumNat n (fun d1 => sumNat n (fun h =>
          f (G.sub y d1) * f (G.add (G.sub y d1) h) *
          (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h))))) := by
      apply sumNat_congr; intro y hy
      apply sumNat_congr; intro d1 hd1
      conv => rhs; rw [← sumNat_group_translate G d1 hd1]
      apply sumNat_congr; intro d2 hd2
      have h1 : G.add (G.sub y d1) (G.add d2 d1) = G.add y d2 := by
        rw [← G.add_assoc _ d2 d1 (G.sub_lt y d1 hy hd1) hd2 hd1,
            G.add_comm (G.sub y d1) d2 (G.sub_lt y d1 hy hd1) hd2,
            G.add_assoc d2 (G.sub y d1) d1 hd2 (G.sub_lt y d1 hy hd1) hd1,
            G.sub_add_cancel y d1 hy hd1, G.add_comm d2 y hd2 hy]
      have h2 : G.sub (G.add y d1) (G.add d2 d1) = G.sub y d2 := by
        have hc : G.add (G.sub y d2) (G.add d2 d1) = G.add y d1 := by
          rw [← G.add_assoc _ d2 d1 (G.sub_lt y d2 hy hd2) hd2 hd1,
              G.sub_add_cancel y d2 hy hd2]
        rw [← hc, G.add_sub_cancel _ _ (G.sub_lt y d2 hy hd2) (G.add_lt d2 d1 hd2 hd1)]
      have h3 : G.add (G.sub (G.add y d1) (G.add d2 d1)) (G.add d2 d1) = G.add y d1 :=
        G.sub_add_cancel (G.add y d1) (G.add d2 d1) (G.add_lt y d1 hy hd1) (G.add_lt d2 d1 hd2 hd1)
      rw [h3, h1, h2]
      ac_rfl
    have hstep2 : sumNat n (fun y => sumNat n (fun d1 => sumNat n (fun h =>
        f (G.sub y d1) * f (G.add (G.sub y d1) h) *
        (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h))))) =
        sumNat n (fun h => sumNat n (fun a => sumNat n (fun y =>
          f a * f (G.add a h) *
          (f (G.sub (G.sub (G.add y y) a) h) * f (G.add (G.sub (G.sub (G.add y y) a) h) h))))) := by
      have hsw1 : sumNat n (fun y => sumNat n (fun d1 => sumNat n (fun h =>
          f (G.sub y d1) * f (G.add (G.sub y d1) h) *
          (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h))))) =
          sumNat n (fun h => sumNat n (fun y => sumNat n (fun d1 =>
            f (G.sub y d1) * f (G.add (G.sub y d1) h) *
            (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h))))) := by
        rw [sumNat_congr (fun y _ => sumNat_swap n n _), sumNat_swap]
      rw [hsw1]
      apply sumNat_congr; intro h hh
      have hreidx : ∀ y, y < n →
          sumNat n (fun d1 =>
            f (G.sub y d1) * f (G.add (G.sub y d1) h) *
            (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h))) =
          sumNat n (fun a =>
            f a * f (G.add a h) *
            (f (G.sub (G.sub (G.add y y) a) h) * f (G.add (G.sub (G.sub (G.add y y) a) h) h))) := by
        intro y hy
        have hinv_sub : ∀ x, x < n → G.sub y (G.sub y x) = x := by
          intro x hx
          have hc : G.add x (G.sub y x) = y := by
            rw [G.add_comm x _ hx (G.sub_lt y x hy hx), G.sub_add_cancel y x hy hx]
          have hsub := G.add_sub_cancel x (G.sub y x) hx (G.sub_lt y x hy hx)
          rw [hc] at hsub
          exact hsub
        have h2y : ∀ a, a < n → G.add y (G.sub y a) = G.sub (G.add y y) a := by
          intro a ha
          have hc : G.add (G.add y (G.sub y a)) a = G.add y y := by
            rw [G.add_assoc y (G.sub y a) a hy (G.sub_lt y a hy ha) ha, G.sub_add_cancel y a hy ha]
          rw [← hc, G.add_sub_cancel _ a (G.add_lt y (G.sub y a) hy (G.sub_lt y a hy ha)) ha]
        let F : Nat → Nat := fun a =>
          f a * f (G.add a h) *
          (f (G.sub (G.sub (G.add y y) a) h) * f (G.add (G.sub (G.sub (G.add y y) a) h) h))
        calc
          sumNat n (fun d1 =>
              f (G.sub y d1) * f (G.add (G.sub y d1) h) *
              (f (G.sub (G.add y d1) h) * f (G.add (G.sub (G.add y d1) h) h)))
            = sumNat n (fun d1 => F (G.sub y d1)) := by
                apply sumNat_congr; intro d1 hd1
                dsimp only [F]
                have hadd_eq : G.add y d1 = G.sub (G.add y y) (G.sub y d1) := by
                  rw [← h2y (G.sub y d1) (G.sub_lt y d1 hy hd1), hinv_sub d1 hd1]
                rw [hadd_eq]
          _ = sumNat n (fun d1 => sumNat n (fun a => if a = G.sub y d1 then F a else 0)) :=
                sumNat_congr (fun d1 hd1 => (hind F (G.sub y d1) (G.sub_lt y d1 hy hd1)).symm)
          _ = sumNat n (fun a => sumNat n (fun d1 => if a = G.sub y d1 then F a else 0)) :=
                sumNat_swap n n _
          _ = sumNat n (fun a => sumNat n (fun d1 => if d1 = G.sub y a then F a else 0)) := by
                apply sumNat_congr; intro a ha
                apply sumNat_congr; intro d1 hd1
                have hiff : (a = G.sub y d1) ↔ (d1 = G.sub y a) :=
                  ⟨fun h => by rw [h, hinv_sub d1 hd1],
                   fun h => by rw [h, hinv_sub a ha]⟩
                simp only [hiff]
          _ = sumNat n F :=
                sumNat_congr (fun a ha => hind (fun _ => F a) (G.sub y a) (G.sub_lt y a hy ha))
      rw [sumNat_congr hreidx, sumNat_swap]
    -- Step 3: For fixed `(h, a)`, bijection `y ↦ b = G.sub (G.sub (G.add y y) a) h` on `ℤ / nℤ` (odd `n`)!
    have hstep3 : sumNat n (fun h => sumNat n (fun a => sumNat n (fun y =>
        f a * f (G.add a h) *
        (f (G.sub (G.sub (G.add y y) a) h) * f (G.add (G.sub (G.sub (G.add y y) a) h) h))))) =
        sumNat n (fun h => sumNat n (fun a => sumNat n (fun b =>
          f a * f (G.add a h) * (f b * f (G.add b h))))) := by
      apply sumNat_congr; intro h hh
      apply sumNat_congr; intro a ha
      let phi : Nat → Nat := fun y => G.sub (G.sub (G.add y y) a) h
      let psi : Nat → Nat := fun b => (inv2 * (b + h + a)) % n
      have hphi_lt : ∀ y, y < n → phi y < n := fun y hy =>
        G.sub_lt _ h (G.sub_lt _ a (G.add_lt y y hy hy) ha) hh
      have hpsi_lt : ∀ b, b < n → psi b < n := fun b _ => Nat.mod_lt _ hn
      have hphi_psi : ∀ b, b < n → phi (psi b) = b := by
        intro b hb
        have h2psi : G.add (psi b) (psi b) = (b + h + a) % n := by
          dsimp only [G, cyclicGroup, psi]
          have h1 : ((inv2 * (b + h + a)) % n + (inv2 * (b + h + a)) % n) % n =
              (2 * inv2 * (b + h + a)) % n := by
            rw [← Nat.add_mod]
            have h2 : inv2 * (b + h + a) + inv2 * (b + h + a) = 2 * inv2 * (b + h + a) := by
              rw [Nat.two_mul, Nat.add_mul]
            rw [h2]
          rw [h1, Nat.mul_mod, h2inv, ← Nat.mul_mod, Nat.one_mul]
        have hadd_eq : G.add (G.add b h) a = (b + h + a) % n := by
          dsimp only [G, cyclicGroup]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        dsimp only [phi]
        rw [h2psi, ← hadd_eq, G.add_sub_cancel _ a (G.add_lt b h hb hh) ha, G.add_sub_cancel b h hb hh]
      have hpsi_phi : ∀ y, y < n → psi (phi y) = y := by
        intro y hy
        have hsum_mod : (phi y + h + a) % n = (2 * y) % n := by
          have h1 : G.add (G.add (phi y) h) a = G.add y y := by
            dsimp only [phi]
            rw [G.sub_add_cancel _ h (G.sub_lt _ a (G.add_lt y y hy hy) ha) hh,
                G.sub_add_cancel _ a (G.add_lt y y hy hy) ha]
          have h2 : G.add (G.add (phi y) h) a = (phi y + h + a) % n := by
            dsimp only [G, cyclicGroup]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h3 : G.add y y = (2 * y) % n := by
            dsimp only [G, cyclicGroup]; congr 1; omega
          rw [← h2, h1, h3]
        dsimp only [psi]
        rw [Nat.mul_mod, hsum_mod, ← Nat.mul_mod]
        have hassoc : inv2 * (2 * y) = (2 * inv2) * y := by ac_rfl
        rw [hassoc, Nat.mul_mod, h2inv, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hy]
      let H : Nat → Nat := fun b => f a * f (G.add a h) * (f b * f (G.add b h))
      calc
        sumNat n (fun y => H (phi y))
          = sumNat n (fun y => sumNat n (fun b => if b = phi y then H b else 0)) :=
            sumNat_congr (fun y hy => (hind H (phi y) (hphi_lt y hy)).symm)
        _ = sumNat n (fun b => sumNat n (fun y => if b = phi y then H b else 0)) :=
            sumNat_swap n n _
        _ = sumNat n (fun b => sumNat n (fun y => if y = psi b then H b else 0)) := by
            apply sumNat_congr; intro b hb
            apply sumNat_congr; intro y hy
            have hiff : (b = phi y) ↔ (y = psi b) :=
              ⟨fun h => by rw [h, hpsi_phi y hy],
               fun h => by rw [h, hphi_psi b hb]⟩
            simp only [hiff]
        _ = sumNat n H :=
            sumNat_congr (fun b hb => hind (fun _ => H b) (psi b) (hpsi_lt b hb))
    rw [hL, hstep1, hstep2, hstep3, ← hR]
  rw [hsym_eq] at hcs_y
  refine ⟨hcs_y, ?_⟩
  intro r hr
  have hpow := nat_pow_le_pow_left hcs_y r
  have h2r : ((count3AP G f) ^ 2) ^ r = (count3AP G f) ^ (2 * r) := by rw [← Nat.pow_mul]
  rw [h2r, Nat.mul_pow] at hpow
  have hpm : (u2rNorm G 2 f) ^ r ≤ n ^ (r - 1) * u2rNorm G (2 * r) f := by
    unfold u2rNorm
    have h := nat_power_mean_le hn hr (fun x => (diffConv G f x) ^ 2)
    have hpow2r : sumNat n (fun x => ((diffConv G f x) ^ 2) ^ r) =
        sumNat n (fun x => (diffConv G f x) ^ (2 * r)) :=
      sumNat_congr (fun x _ => (Nat.pow_mul _ 2 r).symm)
    rw [hpow2r] at h
    exact h
  have hmul := Nat.mul_le_mul_left ((sumNat n (fun x => f x * f x)) ^ r) hpm
  have hre : (sumNat n (fun x => f x * f x)) ^ r * (n ^ (r - 1) * u2rNorm G (2 * r) f) =
      (sumNat n (fun x => f x * f x)) ^ r * n ^ (r - 1) * u2rNorm G (2 * r) f := by ac_rfl
  rw [hre] at hmul
  exact Nat.le_trans hpow hmul

/-- Common shift-intersection count for an `r`-tuple `y : Nat → Nat` of elements of `G`:
`∑_{x ∈ G} ∏_{j < r} f(y_j + x)`. -/
def commonShiftCount {n : Nat} (G : FinAbGroup n) (r : Nat) (f : Nat → Nat) (y : Nat → Nat) : Nat :=
  sumNat n (fun x => prodNat r (fun j => f (G.add (y j) x)))

/-- **Theorem 2.4 (`leng_milicevic_u2r_combinatorial_fiber_inverse`):**
Physical-space dependent-random-choice multi-shift dense fiber inverse (zero Fourier!):
For EVERY finite abelian group `G` (`n > 0`), EVERY `r ≥ 1`, and EVERY non-empty
`f : Nat → Nat` (`sumNat n f > 0`):
1. There exists a single shift `x_0 < n` with `u2rNorm G r f ≤ n * (diffConv G f x_0)^r`; AND
2. There exists an explicit `r`-tuple `y : Nat → Nat` (`∀ j < r, y j < n ∧ 0 < f (y j)`)
   whose common shift-intersection `commonShiftCount G r f y` obeys
   `u2rNorm G r f ≤ (sumNat n f)^r * commonShiftCount G r f y`!
   (Exact integer-cleared version of `|⋂_{j=1}^r (A - y_j)| ≥ ‖1_A‖_{U^{2,r}}^{2r} / |A|^r`!) -/
theorem leng_milicevic_u2r_combinatorial_fiber_inverse {n : Nat} (G : FinAbGroup n)
    (r : Nat) (f : Nat → Nat) (hf_pos : 0 < sumNat n f) :
    (∃ x0, x0 < n ∧ u2rNorm G r f ≤ n * (diffConv G f x0) ^ r) ∧
    (∃ y : Nat → Nat, (∀ j, j < r → y j < n ∧ 0 < f (y j)) ∧
      u2rNorm G r f ≤ (sumNat n f) ^ r * commonShiftCount G r f y) := by
  refine ⟨nat_pigeonhole_exists_ge G.n_pos (fun x => (diffConv G f x) ^ r) (Nat.le_refl _), ?_⟩
  -- Prove by induction on `r` for ANY nonnegative weight function `W : Nat → Nat` (not just `x`!):
  -- `∀ W, ∑_x W(x) * (diffConv G f x)^r ≤ (∑ f)^r * ∑_x W(x) * ∏_{j<r} f(y_j + x)` for some valid tuple `y`!
  -- Wait: prove the sharper inductive theorem: for any `r` and any `W : Nat → Nat`,
  -- `∃ y, (∀ j < r, y j < n ∧ 0 < f (y j)) ∧ sumNat n (fun x => W x * (diffConv G f x)^r) ≤ (sumNat n f)^r * sumNat n (fun x => W x * prodNat r (fun j => f (G.add (y j) x)))`!
  have hind : ∀ m (W : Nat → Nat),
      ∃ y : Nat → Nat, (∀ j, j < m → y j < n ∧ 0 < f (y j)) ∧
        sumNat n (fun x => W x * (diffConv G f x) ^ m) ≤
        (sumNat n f) ^ m * sumNat n (fun x => W x * prodNat m (fun j => f (G.add (y j) x))) := by
    intro m
    induction m with
    | zero =>
      intro W
      refine ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
      simp [prodNat]
    | succ k ih =>
      intro W
      -- Peel one factor `diffConv G f x = ∑_{y0} f(y0) * f(y0 + x)`!
      let g : Nat → Nat := fun y0 => sumNat n (fun x => W x * (diffConv G f x) ^ k * f (G.add y0 x))
      have hpeel : sumNat n (fun x => W x * (diffConv G f x) ^ (k + 1)) =
          sumNat n (fun y0 => f y0 * g y0) := by
        calc
          sumNat n (fun x => W x * (diffConv G f x) ^ (k + 1))
            = sumNat n (fun x => (W x * (diffConv G f x) ^ k) * sumNat n (fun y0 => f y0 * f (G.add y0 x))) := by
              apply sumNat_congr; intro x _
              rw [Nat.pow_succ, Nat.mul_assoc]; rfl
          _ = sumNat n (fun x => sumNat n (fun y0 => W x * (diffConv G f x) ^ k * (f y0 * f (G.add y0 x)))) :=
              sumNat_congr (fun x _ => (sumNat_mul_left n _ _).symm)
          _ = sumNat n (fun y0 => sumNat n (fun x => f y0 * (W x * (diffConv G f x) ^ k * f (G.add y0 x)))) := by
              rw [sumNat_swap]
              apply sumNat_congr; intro y0 _
              apply sumNat_congr; intro x _; ac_rfl
          _ = sumNat n (fun y0 => f y0 * g y0) :=
              sumNat_congr (fun y0 _ => sumNat_mul_left n (f y0) _)
      -- Weighted pigeonhole: pick `y0 < n` with `0 < f y0` maximizing `g y0`!
      have hwmax : ∃ y0, y0 < n ∧ 0 < f y0 ∧
          sumNat n (fun y => f y * g y) ≤ sumNat n f * g y0 := by
        -- Constructive max over `{y < n | 0 < f y}` by induction on `n`:
        have hgen : ∀ m, 0 < sumNat m f →
            ∃ y0, y0 < m ∧ 0 < f y0 ∧ sumNat m (fun y => f y * g y) ≤ sumNat m f * g y0 := by
          intro m hm
          induction m with
          | zero => simp [sumNat] at hm
          | succ s ihs =>
            simp only [sumNat] at hm ⊢
            by_cases hfs : f s = 0
            · have hm' : 0 < sumNat s f := by omega
              obtain ⟨y0, hy0, hfy0, hle⟩ := ihs hm'
              refine ⟨y0, Nat.lt_succ_of_lt hy0, hfy0, ?_⟩
              simp [hfs, hle]
            · by_cases hs0 : sumNat s f = 0
              · have hall0 : sumNat s (fun y => f y * g y) = 0 := by
                  have hfz : ∀ y, y < s → f y = 0 := by
                    intro y hy
                    by_cases h0 : f y = 0
                    · exact h0
                    · exfalso
                      have hsp := sumNat_split y (s - y) f
                      have hlen : y + (s - y) = s := by omega
                      rw [hlen] at hsp
                      have hsp2 := sumNat_split 1 (s - y - 1) (fun i => f (y + i))
                      have hlen2 : 1 + (s - y - 1) = s - y := by omega
                      rw [hlen2] at hsp2
                      have hf1 : sumNat 1 (fun i => f (y + i)) = f y := by simp [sumNat]
                      rw [hsp, hsp2, hf1] at hs0; omega
                  have hz : sumNat s (fun y => f y * g y) = sumNat s (fun _ => 0) :=
                    sumNat_congr (fun y hy => by rw [hfz y hy, Nat.zero_mul])
                  rw [hz, sumNat_const, Nat.mul_zero]
                refine ⟨s, Nat.lt_succ_self s, by omega, ?_⟩
                rw [hall0, hs0, Nat.zero_add, Nat.zero_add]
                exact Nat.le_refl _
              · obtain ⟨y0, hy0, hfy0, hle⟩ := ihs (by omega)
                by_cases hcmp : g y0 ≤ g s
                · refine ⟨s, Nat.lt_succ_self s, by omega, ?_⟩
                  rw [Nat.add_mul]
                  exact Nat.add_le_add (Nat.le_trans hle (Nat.mul_le_mul_left _ hcmp)) (Nat.le_refl _)
                · refine ⟨y0, Nat.lt_succ_of_lt hy0, hfy0, ?_⟩
                  rw [Nat.add_mul]
                  exact Nat.add_le_add hle (Nat.mul_le_mul_left _ (Nat.le_of_not_le hcmp))
        exact hgen n hf_pos
      obtain ⟨y0, hy0_lt, hfy0_pos, hwg⟩ := hwmax
      -- Apply IH with `W'(x) := W x * f (G.add y0 x)`!
      let W' : Nat → Nat := fun x => W x * f (G.add y0 x)
      obtain ⟨y_rest, hy_rest_ok, hy_rest_le⟩ := ih W'
      let y_full : Nat → Nat := fun j => if j < k then y_rest j else y0
      refine ⟨y_full, ?_, ?_⟩
      · intro j hj
        dsimp only [y_full]
        split
        · rename_i hjk; exact hy_rest_ok j hjk
        · exact ⟨hy0_lt, hfy0_pos⟩
      · have hg_eq : g y0 = sumNat n (fun x => W' x * (diffConv G f x) ^ k) := by
          dsimp only [g, W']
          apply sumNat_congr; intro x _; ac_rfl
        have hprod_eq : ∀ x, W' x * prodNat k (fun j => f (G.add (y_rest j) x)) =
            W x * prodNat (k + 1) (fun j => f (G.add (y_full j) x)) := by
          intro x
          simp only [prodNat, W']
          have h1 : prodNat k (fun j => f (G.add (y_rest j) x)) =
              prodNat k (fun j => f (G.add (y_full j) x)) :=
            prodNat_congr (fun j hj => by simp [y_full, hj])
          have h2 : y_full k = y0 := by simp [y_full]
          rw [h1, h2]
          ac_rfl
        rw [hpeel]
        have h1 : sumNat n (fun y => f y * g y) ≤ sumNat n f * g y0 := hwg
        rw [hg_eq] at h1
        have h2 := Nat.mul_le_mul_left (sumNat n f) hy_rest_le
        have h3 := Nat.le_trans h1 h2
        rw [sumNat_congr (fun x _ => hprod_eq x)] at h3
        have hpow : sumNat n f * ((sumNat n f) ^ k *
            sumNat n (fun x => W x * prodNat (k + 1) (fun j => f (G.add (y_full j) x)))) =
            (sumNat n f) ^ (k + 1) *
            sumNat n (fun x => W x * prodNat (k + 1) (fun j => f (G.add (y_full j) x))) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hpow] at h3
        exact h3
  obtain ⟨y, hy_ok, hy_le⟩ := hind r (fun _ => 1)
  refine ⟨y, hy_ok, ?_⟩
  have hl : sumNat n (fun x => 1 * (diffConv G f x) ^ r) = u2rNorm G r f := by
    unfold u2rNorm; exact sumNat_congr (fun x _ => Nat.one_mul _)
  have hr : sumNat n (fun x => 1 * prodNat r (fun j => f (G.add (y j) x))) =
      commonShiftCount G r f y := by
    unfold commonShiftCount; exact sumNat_congr (fun x _ => Nat.one_mul _)
  rw [hl, hr] at hy_le
  exact hy_le

/-! ### Exact 0-Axiom `ℤ/12ℤ` `U^2`-Tie / `U^{2,3}`-Tie / `U^{2,4}`-Separation Witness -/

def indA12 (x : Nat) : Nat :=
  if x == 0 || x == 1 || x == 2 || x == 3 || x == 5 then 1 else 0

def indB12 (x : Nat) : Nat :=
  if x == 0 || x == 1 || x == 2 || x == 6 || x == 8 then 1 else 0

/-- **Theorem 2.5 (`u2r_strict_separation_mod12_exact` — Zero-Axiom Strict Hierarchy Witness):**
In `ℤ / 12ℤ`, the two 5-element sets `A = {0, 1, 2, 3, 5}` and `B = {0, 1, 2, 6, 8}`
have:
- identical cardinality `|A| = |B| = 5`,
- identical `U^2` additive energy `u2rNorm (ℤ/12ℤ) 2 A = 73 = u2rNorm (ℤ/12ℤ) 2 B`,
- identical `U^{2, 3}` norm `u2rNorm (ℤ/12ℤ) 3 A = 253 = u2rNorm (ℤ/12ℤ) 3 B`,
- yet **strict separation** at Leng–Milićević's `U^{2, 4}` norm: `985 < 1009`!
Proved purely by kernel reduction (zero axioms, zero `Classical.choice`). -/
theorem u2r_strict_separation_mod12_exact :
    let G := cyclicGroup 12 (by decide)
    sumNat 12 indA12 = 5 ∧ sumNat 12 indB12 = 5 ∧
    u2rNorm G 2 indA12 = 73 ∧ u2rNorm G 2 indB12 = 73 ∧
    u2rNorm G 3 indA12 = 253 ∧ u2rNorm G 3 indB12 = 253 ∧
    u2rNorm G 4 indA12 = 985 ∧ u2rNorm G 4 indB12 = 1009 ∧
    u2rNorm G 4 indA12 < u2rNorm G 4 indB12 := by
  decide

end LengMilicevic
end Wave9Crowns
