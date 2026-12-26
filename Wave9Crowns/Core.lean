/-!
# Wave9Crowns.Core

Zero-Mathlib pure-integer and finite-combinatorics foundation for the
Wave-9 Five-Pillar Sovereign Suite (`D-Flow`, `Leng–Milićević U^{2,r}`,
`Green–Peluse Entropic U^4`, `Triple-Crown Scope Gates`, and `4c Obstructions`).

All proofs use strictly standard Lean 4.36.0 (`autoImplicit = false`,
`warningAsError = true`, zero `sorry`, zero `native_decide`, zero custom axioms).
-/

namespace Wave9Crowns
namespace Core

/-- Finite sum over `0 .. n - 1` of a `Nat`-valued function. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Finite sum over `0 .. n - 1` of an `Int`-valued function. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Finite product over `0 .. n - 1` of a `Nat`-valued function. -/
def prodNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

theorem sumNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : prodNat n f = prodNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

/-- Exact non-negativity of any integer square (zero-Mathlib, choice-free). -/
theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at hprod
    exact hprod

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih]
    omega

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.add_mul]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumInt_le_sumInt {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumInt_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumInt n f := by
  have h0 : sumInt n (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; simp
  rw [← h0]
  exact sumInt_le_sumInt h

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    symm
    have h0 := sumNat_const n 0
    simpa using h0
  | succ k ih =>
    simp only [sumNat, ih, sumNat_add]

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    symm
    have h0 := sumInt_const n 0
    simpa using h0
  | succ k ih =>
    simp only [sumInt, ih, sumInt_add]

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumNat, ih, Nat.add_assoc]

theorem sumInt_split (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumInt]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumInt, ih, Int.add_assoc]

/-- Cyclic shift invariance of `sumNat` for a `P`-periodic function. -/
theorem sumNat_shift_periodic {P : Nat} (hP : 0 < P) (f : Nat → Nat)
    (hper : ∀ t, f (t + P) = f t) (s : Nat) :
    sumNat P (fun i => f (i + s)) = sumNat P f := by
  induction s with
  | zero =>
    exact sumNat_congr (fun i _ => by simp)
  | succ k ih =>
    rw [← ih]
    have h1 : sumNat (P + 1) (fun i => f (i + k)) =
        sumNat P (fun i => f (i + k)) + f (P + k) := rfl
    have h2 : sumNat (1 + P) (fun i => f (i + k)) =
        sumNat 1 (fun i => f (i + k)) + sumNat P (fun i => f (1 + i + k)) :=
      sumNat_split 1 P (fun i => f (i + k))
    have hlen : P + 1 = 1 + P := Nat.add_comm P 1
    rw [hlen] at h1
    have h12 : sumNat 1 (fun i => f (i + k)) + sumNat P (fun i => f (1 + i + k)) =
        sumNat P (fun i => f (i + k)) + f (P + k) := by rw [← h2, ← h1]
    have hfirst : sumNat 1 (fun i => f (i + k)) = f k := by simp [sumNat]
    have hlast : f (P + k) = f k := by
      have := hper k
      rw [Nat.add_comm] at this
      exact this
    have hshift : sumNat P (fun i => f (1 + i + k)) = sumNat P (fun i => f (i + (k + 1))) :=
      sumNat_congr (fun i _ => by congr 1; omega)
    rw [hfirst, hlast, hshift] at h12
    have _ := hP
    omega

/-- Cyclic shift invariance of `sumInt` for a `P`-periodic function. -/
theorem sumInt_shift_periodic {P : Nat} (f : Nat → Int)
    (hper : ∀ t, f (t + P) = f t) (s : Nat) :
    sumInt P (fun i => f (i + s)) = sumInt P f := by
  induction s with
  | zero => exact sumInt_congr (fun i _ => by simp)
  | succ k ih =>
    rw [← ih]
    have h1 : sumInt (P + 1) (fun i => f (i + k)) =
        sumInt P (fun i => f (i + k)) + f (P + k) := rfl
    have h2 : sumInt (1 + P) (fun i => f (i + k)) =
        sumInt 1 (fun i => f (i + k)) + sumInt P (fun i => f (1 + i + k)) :=
      sumInt_split 1 P (fun i => f (i + k))
    have hlen : P + 1 = 1 + P := Nat.add_comm P 1
    rw [hlen] at h1
    have h12 : sumInt 1 (fun i => f (i + k)) + sumInt P (fun i => f (1 + i + k)) =
        sumInt P (fun i => f (i + k)) + f (P + k) := by rw [← h2, ← h1]
    have hfirst : sumInt 1 (fun i => f (i + k)) = f k := by simp [sumInt]
    have hlast : f (P + k) = f k := by
      have := hper k
      rw [Nat.add_comm] at this
      exact this
    have hshift : sumInt P (fun i => f (1 + i + k)) = sumInt P (fun i => f (i + (k + 1))) :=
      sumInt_congr (fun i _ => by congr 1; omega)
    rw [hfirst, hlast, hshift] at h12
    omega

/-- Exact telescoping identity for `sumInt`. -/
theorem sumInt_telescope (n : Nat) (g : Nat → Int) :
    sumInt n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    omega

/-- Constructive finite maximum index over `0 .. n - 1` for `Nat → Nat`. -/
theorem nat_exists_max_idx {n : Nat} (hn : 0 < n) (f : Nat → Nat) :
    ∃ i0, i0 < n ∧ ∀ j, j < n → f j ≤ f i0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact Nat.le_refl _
    | succ k' =>
      obtain ⟨i0, hi0, hle⟩ := ih (Nat.succ_pos k')
      by_cases hc : f i0 ≤ f (k' + 1)
      · refine ⟨k' + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; exact Nat.le_refl _
        · exact Nat.le_trans (hle j (by omega)) hc
      · refine ⟨i0, Nat.lt_succ_of_lt hi0, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; exact Nat.le_of_not_le hc
        · exact hle j (by omega)

/-- Constructive finite minimum index over `0 .. n - 1` for `Nat → Nat`. -/
theorem nat_exists_min_idx {n : Nat} (hn : 0 < n) (f : Nat → Nat) :
    ∃ i0, i0 < n ∧ ∀ j, j < n → f i0 ≤ f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact Nat.le_refl _
    | succ k' =>
      obtain ⟨i0, hi0, hle⟩ := ih (Nat.succ_pos k')
      by_cases hc : f (k' + 1) ≤ f i0
      · refine ⟨k' + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; exact Nat.le_refl _
        · exact Nat.le_trans hc (hle j (by omega))
      · refine ⟨i0, Nat.lt_succ_of_lt hi0, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; exact Nat.le_of_not_le hc
        · exact hle j (by omega)

/-- Constructive finite maximum index over `0 .. n - 1` for `Nat → Int`. -/
theorem int_exists_max_idx {n : Nat} (hn : 0 < n) (f : Nat → Int) :
    ∃ i0, i0 < n ∧ ∀ j, j < n → f j ≤ f i0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact Int.le_refl _
    | succ k' =>
      obtain ⟨i0, hi0, hle⟩ := ih (Nat.succ_pos k')
      by_cases hc : f i0 ≤ f (k' + 1)
      · refine ⟨k' + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; exact Int.le_refl _
        · exact Int.le_trans (hle j (by omega)) hc
      · refine ⟨i0, Nat.lt_succ_of_lt hi0, fun j hj => ?_⟩
        by_cases hje : j = k' + 1
        · rw [hje]; omega
        · exact hle j (by omega)

/-- Discrete additive pigeonhole (upper): if `sumNat n f ≥ B`, some `i < n` has `n * f i ≥ B`. -/
theorem nat_pigeonhole_exists_ge {n B : Nat} (hn : 0 < n) (f : Nat → Nat)
    (hsum : B ≤ sumNat n f) : ∃ i, i < n ∧ B ≤ n * f i := by
  obtain ⟨i0, hi0, hmax⟩ := nat_exists_max_idx hn f
  have hle : sumNat n f ≤ sumNat n (fun _ => f i0) := sumNat_le_sumNat hmax
  rw [sumNat_const] at hle
  exact ⟨i0, hi0, Nat.le_trans hsum hle⟩

/-- Discrete additive pigeonhole (lower): if `sumNat n f ≤ B`, some `i < n` has `n * f i ≤ B`. -/
theorem nat_pigeonhole_exists_le {n B : Nat} (hn : 0 < n) (f : Nat → Nat)
    (hsum : sumNat n f ≤ B) : ∃ i, i < n ∧ n * f i ≤ B := by
  obtain ⟨i0, hi0, hmin⟩ := nat_exists_min_idx hn f
  have hge : sumNat n (fun _ => f i0) ≤ sumNat n f := sumNat_le_sumNat hmin
  rw [sumNat_const] at hge
  exact ⟨i0, hi0, Nat.le_trans hge hsum⟩

/-- Discrete `Int` pigeonhole (upper): if `sumInt n f ≥ B`, some `i < n` has `n * f i ≥ B`. -/
theorem int_pigeonhole_exists_ge {n : Nat} {B : Int} (hn : 0 < n) (f : Nat → Int)
    (hsum : B ≤ sumInt n f) : ∃ i, i < n ∧ B ≤ (n : Int) * f i := by
  obtain ⟨i0, hi0, hmax⟩ := int_exists_max_idx hn f
  have hle : sumInt n f ≤ sumInt n (fun _ => f i0) := sumInt_le_sumInt hmax
  rw [sumInt_const] at hle
  exact ⟨i0, hi0, Int.le_trans hsum hle⟩

/-- Multiplicative pigeonhole: if `B ≤ prodNat n f`, then `∃ i < n, B ≤ (f i)^n`. -/
theorem nat_mult_pigeonhole_exists_ge {n B : Nat} (hn : 0 < n) (f : Nat → Nat)
    (hprod : B ≤ prodNat n f) : ∃ i, i < n ∧ B ≤ (f i) ^ n := by
  obtain ⟨i0, hi0, hle⟩ := nat_exists_max_idx hn f
  refine ⟨i0, hi0, Nat.le_trans hprod ?_⟩
  have hpow : ∀ m, m ≤ n → prodNat m f ≤ (f i0) ^ m := by
    intro m hm
    induction m with
    | zero => simp [prodNat]
    | succ k ih =>
      simp only [prodNat, Nat.pow_succ]
      exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hm)) (hle k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm))
  exact hpow n (Nat.le_refl n)

/-- Exact integer Cauchy–Schwarz inequality: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem int_cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    (sumInt n (fun i => a i * b i)) ^ 2 ≤
    sumInt n (fun i => a i * a i) * sumInt n (fun i => b i * b i) := by
  -- Lagrange identity: ∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2((∑ a^2)(∑ b^2) - (∑ ab)^2) ≥ 0.
  have hsq : ∀ i j, 0 ≤ (a i * b j - a j * b i) * (a i * b j - a j * b i) := fun i j =>
    int_mul_self_nonneg _
  have hlag_term : ∀ i j,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        (a i * b j) * (a i * b j) - (a i * b j) * (a j * b i) -
        ((a j * b i) * (a i * b j) - (a j * b i) * (a j * b i)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b j), ← Int.mul_assoc]
    have h3 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b i), ← Int.mul_assoc]
    have h4 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b j) (a j), Int.mul_comm (b j) (b i),
          ← Int.mul_assoc, Int.mul_assoc (a i) (a j), Int.mul_left_comm (a j) (b i), ← Int.mul_assoc]
    have h5 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      rw [Int.mul_comm, h4]
    rw [h1, h2, h3, h4, h5]
    omega
  have hnonneg : 0 ≤ sumInt n (fun i => sumInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumInt_nonneg (fun i _ => sumInt_nonneg (fun j _ => hsq i j))
  have hsum_eq : sumInt n (fun i => sumInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) -
           sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
    have hstep1 : sumInt n (fun i => sumInt n (fun j =>
        (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) +
        sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) -
        sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) := by
      calc
        sumInt n (fun i => sumInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)))
          = sumInt n (fun i => sumInt n (fun j =>
              ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
              2 * ((a i * b i) * (a j * b j)))) :=
            sumInt_congr (fun i _ => sumInt_congr (fun j _ => hlag_term i j))
        _ = sumInt n (fun i =>
              (sumInt n (fun j => (a i * a i) * (b j * b j)) +
               sumInt n (fun j => (a j * a j) * (b i * b i))) -
              sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) :=
            sumInt_congr (fun i _ => by rw [sumInt_sub, sumInt_add])
        _ = _ := by rw [sumInt_sub, sumInt_add]
    have hprod1 : sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) =
        sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      calc
        sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j)))
          = sumInt n (fun i => (a i * a i) * sumInt n (fun j => b j * b j)) :=
            sumInt_congr (fun i _ => sumInt_mul_left n (a i * a i) (fun j => b j * b j))
        _ = sumInt n (fun i => sumInt n (fun j => b j * b j) * (a i * a i)) :=
            sumInt_congr (fun i _ => Int.mul_comm _ _)
        _ = sumInt n (fun j => b j * b j) * sumInt n (fun i => a i * a i) :=
            sumInt_mul_left n _ _
        _ = sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := Int.mul_comm _ _
    have hprod2 : sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) =
        sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      rw [sumInt_swap]
      exact hprod1
    have hprod3 : sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
        2 * (sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
      calc
        sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j))))
          = sumInt n (fun i => 2 * sumInt n (fun j => (a i * b i) * (a j * b j))) :=
            sumInt_congr (fun i _ => sumInt_mul_left n 2 _)
        _ = 2 * sumInt n (fun i => sumInt n (fun j => (a i * b i) * (a j * b j))) :=
            sumInt_mul_left n 2 _
        _ = 2 * sumInt n (fun i => (a i * b i) * sumInt n (fun j => a j * b j)) := by
            congr 1; exact sumInt_congr (fun i _ => sumInt_mul_left n (a i * b i) _)
        _ = 2 * sumInt n (fun i => sumInt n (fun j => a j * b j) * (a i * b i)) := by
            congr 1; exact sumInt_congr (fun i _ => Int.mul_comm _ _)
        _ = 2 * (sumInt n (fun j => a j * b j) * sumInt n (fun i => a i * b i)) := by
            rw [sumInt_mul_left]
        _ = 2 * (sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
            rw [Int.mul_comm (sumInt n (fun j => a j * b j))]
    rw [hstep1, hprod1, hprod2, hprod3]
    omega
  rw [hsum_eq] at hnonneg
  have hpow2 : (sumInt n (fun i => a i * b i)) ^ 2 =
      sumInt n (fun i => a i * b i) * sumInt n (fun i => a i * b i) := by
    simp [Int.pow_succ]
  rw [hpow2]
  omega

/-- Exact `Nat` Cauchy–Schwarz specialized to constant `b = 1`: `(∑ a_i)^2 ≤ n * ∑ a_i^2`. -/
theorem nat_cauchy_schwarz_ones (n : Nat) (a : Nat → Nat) :
    (sumNat n a) ^ 2 ≤ n * sumNat n (fun i => a i * a i) := by
  have hcs := int_cauchy_schwarz n (fun i => (a i : Int)) (fun _ => 1)
  have hcast1 : ∀ m, (sumNat m a : Int) = sumInt m (fun i => (a i : Int) * 1) := by
    intro m; induction m with
    | zero => simp [sumNat, sumInt]
    | succ k ih => simp [sumNat, sumInt, ih]
  have hcast2 : ∀ m, (sumNat m (fun i => a i * a i) : Int) =
      sumInt m (fun i => (a i : Int) * (a i : Int)) := by
    intro m; induction m with
    | zero => simp [sumNat, sumInt]
    | succ k ih => simp [sumNat, sumInt, ih]
  have hcast3 : sumInt n (fun _ => (1 : Int) * 1) = (n : Int) := by
    have := sumInt_const n 1
    simpa using this
  rw [← hcast1 n, ← hcast2 n, hcast3, Int.mul_comm] at hcs
  have hsq : ((sumNat n a : Int)) ^ 2 = (((sumNat n a) ^ 2 : Nat) : Int) := by
    simp [Int.pow_succ, Nat.pow_succ]
  have hrhs : (n : Int) * (sumNat n (fun i => a i * a i) : Int) =
      ((n * sumNat n (fun i => a i * a i) : Nat) : Int) := by simp
  rw [hsq, hrhs] at hcs
  exact Int.ofNat_le.mp hcs

/-- Integer Bernoulli inequality: `1 + k * d ≤ (1 + d) ^ k` for `Nat`. -/
theorem nat_bernoulli (d k : Nat) : 1 + k * d ≤ (1 + d) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have h1 : (1 + m * d) * (1 + d) ≤ (1 + d) ^ m * (1 + d) :=
      Nat.mul_le_mul_right (1 + d) ih
    have h2 : 1 + (m + 1) * d ≤ (1 + m * d) * (1 + d) := by
      have : (1 + m * d) * (1 + d) = 1 + (m + 1) * d + m * d * d := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        simp only [Nat.mul_one, Nat.succ_mul]
        omega
      omega
    exact Nat.le_trans h2 h1

/-- Pure `Nat` elementary prime predicate (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Smallest divisor `≥ 2` of `n` starting search at `d`. -/
def leastDivFrom (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if d ∣ n then d else leastDivFrom n (d + 1) fuel

/-- Smallest prime factor of `k` (well-defined for `k ≥ 2`). -/
def spf (k : Nat) : Nat := leastDivFrom k 2 k

theorem leastDivFrom_dvd {n d fuel : Nat} : leastDivFrom n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    simp only [leastDivFrom]
    split
    · assumption
    · exact ih

theorem leastDivFrom_ge {n d fuel : Nat} (hd : d ≤ n) : d ≤ leastDivFrom n d fuel := by
  induction fuel generalizing d with
  | zero => exact hd
  | succ f ih =>
    simp only [leastDivFrom]
    split
    · exact Nat.le_refl d
    · by_cases hdn : d + 1 ≤ n
      · exact Nat.le_trans (Nat.le_succ d) (ih hdn)
      · have hdeq : d = n := by omega
        subst hdeq
        exact absurd (Nat.dvd_refl d) (by assumption)

theorem leastDivFrom_le_of_dvd {n d fuel m : Nat} (hd : d ≤ m) (hm : m < d + fuel)
    (hdvd : m ∣ n) : leastDivFrom n d fuel ≤ m := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    simp only [leastDivFrom]
    split
    · exact hd
    · rename_i hnd
      have hne : d ≠ m := fun heq => hnd (heq ▸ hdvd)
      exact ih (by omega) (by omega)

theorem spf_dvd (k : Nat) : spf k ∣ k := leastDivFrom_dvd

theorem spf_ge_two {k : Nat} (hk : 2 ≤ k) : 2 ≤ spf k :=
  leastDivFrom_ge hk

theorem spf_le_self {k : Nat} (hk : 2 ≤ k) : spf k ≤ k :=
  leastDivFrom_le_of_dvd hk (by omega) (Nat.dvd_refl k)

theorem spf_le_of_dvd {k d : Nat} (hd2 : 2 ≤ d) (hdk : d ≤ k) (hdvd : d ∣ k) :
    spf k ≤ d :=
  leastDivFrom_le_of_dvd hd2 (by omega) hdvd

theorem spf_isPrime {k : Nat} (hk : 2 ≤ k) : IsPrime (spf k) := by
  refine ⟨spf_ge_two hk, fun d hd => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : spf k = 0 := Nat.zero_dvd.mp hd
    have h2 := spf_ge_two hk
    omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hd2 : 2 ≤ d := by omega
    have hds : d ≤ spf k := Nat.le_of_dvd (by have := spf_ge_two hk; omega) hd
    have hdk : d ∣ k := Nat.dvd_trans hd (spf_dvd k)
    have hdl : spf k ≤ d := spf_le_of_dvd hd2 (Nat.le_trans hds (spf_le_self hk)) hdk
    omega

/-- Any `1 ≤ d < spf k` is coprime to `k`. -/
theorem coprime_of_lt_spf {k d : Nat} (hk : 2 ≤ k) (hd1 : 1 ≤ d) (hd : d < spf k) :
    Nat.gcd d k = 1 := by
  let g := Nat.gcd d k
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d k
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right d k
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d (by omega)
  have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) hg_dvd_d
  by_cases hg1 : g = 1
  · exact hg1
  · have hg2 : 2 ≤ g := by omega
    have hsp : spf k ≤ g := spf_le_of_dvd hg2 (Nat.le_trans hg_le_d (Nat.le_trans (Nat.le_of_lt hd) (spf_le_self hk))) hg_dvd_k
    omega

/-- If `IsPrime p` and `1 ≤ d < p`, then `Nat.gcd d p = 1`. -/
theorem prime_coprime_of_lt {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hdp : d < p) :
    Nat.gcd d p = 1 := by
  have hg_dvd_p : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  have hg_dvd_d : Nat.gcd d p ∣ d := Nat.gcd_dvd_left d p
  have hg_le_d : Nat.gcd d p ≤ d := Nat.le_of_dvd (by omega) hg_dvd_d
  rcases hp.2 (Nat.gcd d p) hg_dvd_p with h1 | h2
  · exact h1
  · omega

/-- Constructive extended Euclidean algorithm returning Bezout coefficients `(u, v)`. -/
def extGcd (a : Nat) : Nat → Int × Int
  | 0 => (1, 0)
  | b' + 1 =>
    let res := extGcd (b' + 1) (a % (b' + 1))
    (res.2, res.1 - ((a / (b' + 1) : Nat) : Int) * res.2)
termination_by b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b')

theorem extGcd_spec (a : Nat) : ∀ b : Nat,
    (Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2
  | 0 => by simp [extGcd]
  | b' + 1 => by
    unfold extGcd
    let b := b' + 1
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd, ih]
    have hdiv : a % b + b * (a / b) = a := Nat.mod_add_div a b
    have hdivI : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
      omega
    rw [hdivI]
    let r1 := (extGcd b (a % b)).1
    let r2 := (extGcd b (a % b)).2
    let q : Int := ((a / b : Nat) : Int)
    show (b : Int) * r1 + ((a : Int) - (b : Int) * q) * r2 =
        (a : Int) * r2 + (b : Int) * (r1 - q * r2)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc (b : Int) q r2]
    omega
termination_by b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b')

/-- Constructive modular inverse when `Nat.gcd a m = 1` and `m ≥ 2`. -/
theorem mod_inv_exists_of_coprime {a m : Nat} (hm : 2 ≤ m) (hg : Nat.gcd a m = 1) :
    ∃ inv, inv < m ∧ (a * inv) % m = 1 := by
  have hbez := extGcd_spec a m
  rw [hg] at hbez
  let u : Int := (extGcd a m).1
  let v : Int := (extGcd a m).2
  let invInt : Int := u % (m : Int)
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hinv_nn : 0 ≤ invInt := Int.emod_nonneg u (by omega)
  have hinv_lt : invInt < (m : Int) := Int.emod_lt_of_pos u hm_pos
  refine ⟨invInt.toNat, by omega, ?_⟩
  have hcast : (invInt.toNat : Int) = invInt := Int.toNat_of_nonneg hinv_nn
  have hmod : ((a : Int) * invInt) % (m : Int) = 1 := by
    have hu : ((a : Int) * invInt) % (m : Int) = ((a : Int) * u) % (m : Int) := by
      simp only [invInt, Int.mul_emod, Int.emod_emod]
    rw [hu]
    have h1 : (a : Int) * u = 1 + (-v) * (m : Int) := by
      have hvm : (-v) * (m : Int) = -((m : Int) * v) := by
        rw [Int.neg_mul, Int.mul_comm]
      have hbez' : (1 : Int) = (a : Int) * u + (m : Int) * v := hbez
      omega
    rw [h1, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnat : (((a * invInt.toNat) % m : Nat) : Int) = ((a : Int) * invInt) % (m : Int) := by
    rw [← hcast]
    simp [Int.natCast_emod, Int.natCast_mul]
  rw [hmod] at hnat
  omega

/-- For every prime `p ≥ 5`, `6` has an explicit inverse modulo `p`. -/
theorem inv6_mod_prime_ge_5 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∃ inv6, inv6 < p ∧ (6 * inv6) % p = 1 := by
  have hg2 : Nat.gcd 2 p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
  have hg3 : Nat.gcd 3 p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
  have hg6 : Nat.gcd 6 p = 1 := by
    have h2d : ¬(2 ∣ p) := by
      intro hd; rcases hp.2 2 hd with h | h <;> omega
    have h3d : ¬(3 ∣ p) := by
      intro hd; rcases hp.2 3 hd with h | h <;> omega
    have hg_dvd_6 : Nat.gcd 6 p ∣ 6 := Nat.gcd_dvd_left 6 p
    have hg_dvd_p : Nat.gcd 6 p ∣ p := Nat.gcd_dvd_right 6 p
    have hg_le : Nat.gcd 6 p ≤ 6 := Nat.le_of_dvd (by omega) hg_dvd_6
    rcases hp.2 (Nat.gcd 6 p) hg_dvd_p with h1 | h2
    · exact h1
    · have : p ≤ 6 := by omega
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · omega
      · exact absurd (⟨3, by omega⟩ : 2 ∣ 6) h2d
  exact mod_inv_exists_of_coprime (by omega) hg6

/-- Strict positivity helper: if `0 < a`, then `0 < a ^ k`. -/
theorem nat_pow_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

/-- Monotonicity of `Nat.pow` in the base. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

/-- Monotonicity of `Nat.pow` in the exponent (for `1 ≤ a`). -/
theorem nat_pow_le_pow_right {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

/-- Zero-log weighted Gibbs / AM-GM core for positive integer counts:
for `a, b > 0`, `b * a ^ b` vs `a * b ^ a` — specifically the exact
two-point inequality `(a + b)^(a + b)` vs `a^a * b^b * 2^(a + b)` (via binomial / AM-GM).
Here we prove the exact `Nat` generalized AM-GM: for `n ≥ 1` and any `f : Nat → Nat`,
`n ^ n * prodNat n f ≤ (sumNat n f) ^ n`! -/
theorem nat_am_gm_prod_le_sum_pow (n : Nat) (f : Nat → Nat) :
    n ^ n * prodNat n f ≤ (sumNat n f) ^ n := by
  -- Proof by strong induction on `n` using elementary integer Bernoulli `(1 + d)^k ≥ 1 + k*d`
  -- via the exact step lemma: for `S, x, k`: `(k + 1)^(k+1) * x * S^k ≤ k^k * (S + x)^(k+1)`.
  have hstep : ∀ (k S x : Nat), (k + 1) ^ (k + 1) * x * S ^ k ≤ k ^ k * (S + x) ^ (k + 1) := by
    intro k S x
    cases k with
    | zero => simp
    | succ m =>
      let n0 := m + 1
      have htan : ∀ (r : Nat) (u v : Int), 0 ≤ u → 0 ≤ v →
          v ^ r * ((r + 1 : Int) * u - (r : Int) * v) ≤ u ^ (r + 1) := by
        intro r u v hu hv
        induction r with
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
      have hu : 0 ≤ (n0 : Int) * ((S : Int) + (x : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg n0) (by omega)
      have hv : 0 ≤ ((n0 : Int) + 1) * (S : Int) :=
        Int.mul_nonneg (by omega) (Int.natCast_nonneg S)
      have hinst' := htan n0 ((n0 : Int) * ((S : Int) + (x : Int))) (((n0 : Int) + 1) * (S : Int)) hu hv
      have hdiff : ((n0 : Int) + 1) * ((n0 : Int) * ((S : Int) + (x : Int))) -
          (n0 : Int) * (((n0 : Int) + 1) * (S : Int)) =
          (n0 : Int) * ((n0 : Int) + 1) * (x : Int) := by
        rw [Int.mul_add, Int.mul_add]
        have p1 : ((n0 : Int) + 1) * ((n0 : Int) * (S : Int)) =
            (n0 : Int) * (((n0 : Int) + 1) * (S : Int)) := by ac_rfl
        have p2 : ((n0 : Int) + 1) * ((n0 : Int) * (x : Int)) =
            (n0 : Int) * ((n0 : Int) + 1) * (x : Int) := by ac_rfl
        rw [p1, p2]
        omega
      rw [hdiff] at hinst'
      have hpv : (((n0 : Int) + 1) * (S : Int)) ^ n0 = ((n0 : Int) + 1) ^ n0 * (S : Int) ^ n0 :=
        Int.mul_pow
      have hpu : ((n0 : Int) * ((S : Int) + (x : Int))) ^ (n0 + 1) =
          (n0 : Int) ^ (n0 + 1) * ((S : Int) + (x : Int)) ^ (n0 + 1) :=
        Int.mul_pow
      rw [hpv, hpu] at hinst'
      have hlhs : ((n0 : Int) + 1) ^ n0 * (S : Int) ^ n0 * ((n0 : Int) * ((n0 : Int) + 1) * (x : Int)) =
          (n0 : Int) * (((n0 + 1 : Nat) ^ (n0 + 1) * x * S ^ n0 : Nat) : Int) := by
        have hc : ((n0 : Int) + 1) ^ (n0 + 1) = ((n0 : Int) + 1) ^ n0 * ((n0 : Int) + 1) :=
          Int.pow_succ _ _
        have hcast1 : (((n0 + 1 : Nat) : Int)) = (n0 : Int) + 1 := by omega
        simp only [Int.natCast_mul, Int.natCast_pow, hcast1, hc]
        ac_rfl
      have hrhs : (n0 : Int) ^ (n0 + 1) * ((S : Int) + (x : Int)) ^ (n0 + 1) =
          (n0 : Int) * ((n0 ^ n0 * (S + x) ^ (n0 + 1) : Nat) : Int) := by
        have hc : (n0 : Int) ^ (n0 + 1) = (n0 : Int) * (n0 : Int) ^ n0 := by
          rw [Int.pow_succ, Int.mul_comm]
        simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add, hc, Int.mul_assoc]
      rw [hlhs, hrhs] at hinst'
      have hn0_pos : (0 : Int) < (n0 : Int) := by omega
      have hdiv := Int.le_of_mul_le_mul_left hinst' hn0_pos
      exact Int.ofNat_le.mp hdiv
  induction n with
  | zero => simp [prodNat, sumNat]
  | succ k ih =>
    simp only [prodNat, sumNat]
    let S := sumNat k f
    let P := prodNat k f
    let x := f k
    by_cases hk : k = 0
    · subst hk; simp [sumNat, prodNat]
    · have hkpos : 0 < k ^ k := nat_pow_pos (by omega) k
      have h1 : k ^ k * ((k + 1) ^ (k + 1) * (P * x)) =
          (k + 1) ^ (k + 1) * x * (k ^ k * P) := by ac_rfl
      have h2 : (k + 1) ^ (k + 1) * x * (k ^ k * P) ≤ (k + 1) ^ (k + 1) * x * S ^ k :=
        Nat.mul_le_mul_left _ ih
      have h3 := hstep k S x
      have h4 : k ^ k * ((k + 1) ^ (k + 1) * (P * x)) ≤ k ^ k * (S + x) ^ (k + 1) := by
        rw [h1]; exact Nat.le_trans h2 h3
      exact Nat.le_of_mul_le_mul_left h4 hkpos

/-- Reusable cast from `sumNat` to `sumInt`. -/
theorem sumInt_natCast (n : Nat) (f : Nat → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => simp [sumInt, sumNat]
  | succ k ih => simp [sumInt, sumNat, ih]

/-- Strict monotonicity of `B ^ a < B ^ b` when `2 ≤ B` and `a < b`. -/
theorem pow_lt_pow_of_lt {B a b : Nat} (hB : 2 ≤ B) (hab : a < b) : B ^ a < B ^ b := by
  have h1 : a + 1 ≤ b := hab
  have h2 : B ^ a * B ≤ B ^ b := by
    rw [← Nat.pow_succ]
    exact nat_pow_le_pow_right (by omega) h1
  have hpos : 0 < B ^ a := nat_pow_pos (by omega) a
  have h2a : B ^ a * 2 ≤ B ^ a * B := Nat.mul_le_mul_left _ hB
  omega

/-- Structurally recursive binary-splitting range check over `[lo, lo + 2^d)` (depth `d`, kernel-reducible by `decide`). -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

theorem allPow2_sound (d lo : Nat) (p : Nat → Bool) :
    allPow2 d lo p = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → p i = true := by
  induction d generalizing lo with
  | zero =>
    intro h i h1 h2
    have hi : i = lo := by simp at h2; omega
    rw [hi]; exact h
  | succ k ih =>
    intro h i h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < lo + 2 ^ k
    · exact ih lo h.1 i h1 hlt
    · exact ih (lo + 2 ^ k) h.2 i (by omega) (by omega)

/-- Structurally recursive binary-squaring exponentiation (depth `fuel`, kernel-reducible by `decide`!). -/
def fastPowFuel : Nat → Nat → Nat → Nat
  | 0, a, e => a ^ e
  | fuel + 1, a, e =>
    if e == 0 then 1
    else
      let half := fastPowFuel fuel a (e / 2)
      if e % 2 == 0 then half * half else a * (half * half)

theorem fastPowFuel_eq_pow (fuel a e : Nat) : fastPowFuel fuel a e = a ^ e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ f ih =>
    simp only [fastPowFuel]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := by
        cases e with
        | zero => exact absurd rfl he0
        | succ _ => rfl
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih (e / 2)]
      have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      by_cases hev : e % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        rw [← Nat.pow_add]
        congr 1; omega
      · have hrem : e % 2 = 1 := by omega
        have hbmod : (e % 2 == 0) = false := by rw [hrem]; rfl
        rw [hbmod]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Nat.pow_add, Nat.mul_comm a, ← Nat.pow_succ]
        congr 1; omega

end Core
end Wave9Crowns
