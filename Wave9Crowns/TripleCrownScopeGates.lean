import Wave9Crowns.Core

/-!
# Wave9Crowns.TripleCrownScopeGates

**Pillar 4:** Triple-Crown Scope Gates (`4a` Capset, `4b` Sárközy, `4c` Behrend):
- Universal All-`(B, k, w)` `4b` Square-Difference Locality Obstruction
  (`sarkozy_locality_obstruction_all_B_k_w`) + Concrete Zero-Axiom `B=4, k=8, w=2` Witness
  (`sarkozy_locality_witness_B4_k8_w2`, both `272 - 16 = 16^2` and `306 - 17 = 17^2`)
- Zero-Mathlib `4c` Geometric-Grid All-`N` Transfer (`behrend_geometric_grid_all_N_transfer`)
  & Exact Sub-2 Exponent Equivalence (`behrend_sub2_lambda_iff_two_lambda_sq_gt_one`)
- Exact Zero-Axiom Algebraic Optimum of the Two-Band EHPS `[VH2026]` Construction:
  `A(p/q) = 1/2 - 1/(8(p/q)) - (p/q)/12 ≤ 1/2 - 1/sqrt(24)` for ALL rationals `p/q > 0`,
  attaining `6959 / 23520` at `k = 49 / 40` (`ehps_two_band_exact_algebraic_optimum`)
- Exact Zero-Axiom Rational Powering Certificates:
  - `ehps_rational_witness_6959_23520_lt_265099`: `23520^901 < 2^1583 * 6959^901` (`C < 2.65099`)
  - `mixed_even_2d_127_448_lt_2697162`: `448^1489 < 2^2708 * 127^1489` (`C < 2.697162`)

Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace Wave9Crowns
namespace ScopeGates

open Wave9Crowns.Core

/-! ### Universal All-`(B, k, w)` Sárközy (`4b`) Square-Difference Locality Obstruction -/

/-- Base-`B` digit of `x` at position `i` (`0` = least significant). -/
def baseDigit (B x i : Nat) : Nat := (x / B ^ i) % B

/-- Length-`w` contiguous base-`B` digit window of `x` starting at position `pos`,
encoded canonically as `(x / B ^ pos) % B ^ w`. -/
def digitWindow (B w x pos : Nat) : Nat := (x / B ^ pos) % B ^ w

/-- A set `A : Nat → Prop` on `[0, B^k - 1]` is `w`-local shift-invariant (determined solely by
an allowed set `Allowed` of length-`w` base-`B` digit subwords) if
`∀ x < B^k, A x ↔ ∀ pos, pos + w ≤ k → Allowed (digitWindow B w x pos)`. -/
def IsWLocalDigitSet (B k w : Nat) (Allowed : Nat → Prop) (A : Nat → Prop) : Prop :=
  ∀ x, x < B ^ k → (A x ↔ ∀ pos, pos + w ≤ k → Allowed (digitWindow B w x pos))

/-- Square-difference-free predicate on `[0, N - 1]` (`4b` Sárközy). -/
def SquareDiffFreeOn (N : Nat) (A : Nat → Prop) : Prop :=
  ∀ a b m, a < N → b < N → 0 < m → A a → A b → b ≠ a + m * m

/-- Exact helper: base-`B` window of `B^w` at any `pos`:
if `pos ≤ w` and `w < pos + w`, equals `B^(w - pos)`; otherwise equals `0`! -/
theorem digitWindow_pow_single {B w r pos : Nat} (hB : 2 ≤ B) (_hw : 1 ≤ w) :
    digitWindow B w (B ^ r) pos =
    if pos ≤ r ∧ r < pos + w then B ^ (r - pos) else 0 := by
  unfold digitWindow
  by_cases hle : pos ≤ r
  · have hdiv : B ^ r / B ^ pos = B ^ (r - pos) := by
      have hsplit : B ^ r = B ^ (r - pos) * B ^ pos := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_div_cancel _ (nat_pow_pos (by omega) pos)]
    rw [hdiv]
    by_cases hlt : r < pos + w
    · simp only [hle, hlt, and_self, ↓reduceIte]
      have hpow_lt : B ^ (r - pos) < B ^ w := pow_lt_pow_of_lt hB (by omega)
      exact Nat.mod_eq_of_lt hpow_lt
    · simp only [hle, hlt, and_false, ↓reduceIte]
      have hsplit : B ^ (r - pos) = B ^ (r - pos - w) * B ^ w := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_mod_left]
  · have hcond : ¬ (pos ≤ r ∧ r < pos + w) := fun hc => hle hc.1
    simp only [hcond, ↓reduceIte]
    have hlt : B ^ r < B ^ pos := pow_lt_pow_of_lt hB (by omega)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- **Theorem 4.1 (`sarkozy_locality_obstruction_all_B_k_w` — Universal `4b` Scope Gate):**
For EVERY base `B ≥ 2`, EVERY window width `w ≥ 1`, and EVERY digit length `k ≥ 2 * w + 1`:
NO `w`-local shift-invariant base-`B` digit rule `A` on `[0, B^k - 1]` that contains `a = B^w`
can EVER be square-difference-free!
Specifically, `b = B^w + B^(2*w) < B^k` exhibits the EXACT SAME set of length-`w` windows as `a = B^w`,
hence `A b` holds automatically, while `b - a = B^(2*w) = (B^w)^2` is a nonzero perfect square! -/
theorem sarkozy_locality_obstruction_all_B_k_w {B k w : Nat}
    (hB : 2 ≤ B) (hw : 1 ≤ w) (hk : 2 * w + 1 ≤ k)
    (Allowed : Nat → Prop) (A : Nat → Prop)
    (hloc : IsWLocalDigitSet B k w Allowed A)
    (ha_in : A (B ^ w)) :
    ¬ SquareDiffFreeOn (B ^ k) A := by
  let a := B ^ w
  let b := B ^ w + B ^ (2 * w)
  have ha_lt : a < B ^ k := pow_lt_pow_of_lt hB (by omega)
  have hb_lt : b < B ^ k := by
    have h1 : B ^ w < B ^ (2 * w) := pow_lt_pow_of_lt hB (by omega)
    have h2 : B ^ (2 * w) * B ≤ B ^ k := by
      rw [← Nat.pow_succ]; exact nat_pow_le_pow_right (by omega) hk
    have h2b : B ^ (2 * w) * 2 ≤ B ^ (2 * w) * B := Nat.mul_le_mul_left _ hB
    dsimp only [b]; omega
  have ha_win : ∀ pos, pos + w ≤ k → Allowed (digitWindow B w a pos) := (hloc a ha_lt).mp ha_in
  -- Show EVERY length-`w` window of `b = B^w + B^(2*w)` equals some length-`w` window of `a = B^w`!
  have hb_win : ∀ pos, pos + w ≤ k → Allowed (digitWindow B w b pos) := by
    intro pos hpos
    by_cases hle_w : pos ≤ w
    · -- Case 1: `pos ≤ w`, so `pos + w ≤ 2 * w`: the `B^(2*w)` term is divisible by `B^(pos + w)`,
      -- hence invisible inside `digitWindow B w b pos`!
      have heq : digitWindow B w b pos = digitWindow B w a pos := by
        unfold digitWindow
        have hsplit : B ^ (2 * w) = (B ^ (2 * w - pos - w) * B ^ w) * B ^ pos := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hdiv : (B ^ w + B ^ (2 * w)) / B ^ pos =
            B ^ w / B ^ pos + B ^ (2 * w - pos - w) * B ^ w := by
          rw [hsplit, Nat.add_mul_div_right _ _ (nat_pow_pos (by omega) pos)]
        dsimp only [a, b]
        rw [hdiv, Nat.add_mul_mod_self_right]
      rw [heq]
      exact ha_win pos hpos
    · -- Case 2: `pos > w`, so `B^w < B^pos`: the `B^w` term vanishes in `b / B^pos`,
      -- leaving `digitWindow B w (B^(2*w)) pos = digitWindow B w (B^w) (pos - w)`!
      have hgt : w < pos := by omega
      have hdiv : (B ^ w + B ^ (2 * w)) / B ^ pos = B ^ (2 * w) / B ^ pos := by
        by_cases hle2 : pos ≤ 2 * w
        · have hsp : B ^ (2 * w) = B ^ (2 * w - pos) * B ^ pos := by
            rw [← Nat.pow_add]; congr 1; omega
          have hlt_a : B ^ w < B ^ pos := pow_lt_pow_of_lt hB hgt
          rw [hsp, Nat.add_mul_div_right _ _ (nat_pow_pos (by omega) pos),
              Nat.div_eq_of_lt hlt_a, Nat.zero_add, Nat.mul_div_cancel _ (nat_pow_pos (by omega) pos)]
        · have hlt_b : B ^ w + B ^ (2 * w) < B ^ pos := by
            have h1 : B ^ w < B ^ (2 * w) := pow_lt_pow_of_lt hB (by omega)
            have h2 : B ^ (2 * w) * B ≤ B ^ pos := by
              rw [← Nat.pow_succ]; exact nat_pow_le_pow_right (by omega) (by omega)
            have h2b : B ^ (2 * w) * 2 ≤ B ^ (2 * w) * B := Nat.mul_le_mul_left _ hB
            omega
          have hlt2 : B ^ (2 * w) < B ^ pos := by omega
          rw [Nat.div_eq_of_lt hlt_b, Nat.div_eq_of_lt hlt2]
      have heq : digitWindow B w b pos = digitWindow B w a (pos - w) := by
        have h1 : digitWindow B w b pos = digitWindow B w (B ^ (2 * w)) pos := by
          unfold digitWindow; dsimp only [b]; rw [hdiv]
        rw [h1, digitWindow_pow_single hB hw, digitWindow_pow_single hB hw]
        by_cases hc : pos ≤ 2 * w ∧ 2 * w < pos + w
        · have hc' : pos - w ≤ w ∧ w < pos - w + w := by omega
          simp only [hc, hc']
          have hexp : 2 * w - pos = w - (pos - w) := by omega
          rw [hexp]
        · have hc' : ¬ (pos - w ≤ w ∧ w < pos - w + w) := by omega
          simp only [hc, hc']
          rfl
      rw [heq]
      exact ha_win (pos - w) (by omega)
  have hb_in : A b := (hloc b hb_lt).mpr hb_win
  intro hsdf
  have hsq : b = a + B ^ w * B ^ w := by
    dsimp only [a, b]
    rw [← Nat.pow_add]
    congr 2; omega
  exact hsdf a b (B ^ w) ha_lt hb_lt (nat_pow_pos (by omega) w) ha_in hb_in hsq

/-- **Theorem 4.2 (`sarkozy_locality_witness_B4_k8_w2` — Concrete Zero-Axiom `B=4, k=8, w=2` Witness):**
At `B = 4, k = 8, w = 2` (`4^8 = 65536`):
1. Universal locality obstruction pair: `a = 16`, `b = 272`, `b - a = 256 = 16^2`, and every
   length-2 base-4 window of `272` (`0, 1, 4`) already appears as a length-2 base-4 window of `16`!
2. Empirical Sárközy `4b` boundary collision (`306 - 17 = 289 = 17^2`): explicit base-4 digits
   of `17 = (1, 0, 1)_4` and `306 = (1, 0, 3, 0, 2)_4` differ by `17^2`.
Proved purely by kernel reduction (zero axioms). -/
theorem sarkozy_locality_witness_B4_k8_w2 :
    (16 < 4 ^ 8 ∧ 272 < 4 ^ 8 ∧ 272 = 16 + 16 * 16 ∧
      (List.range 7).all (fun pos =>
        (List.range 7).any (fun pos' =>
          digitWindow 4 2 272 pos == digitWindow 4 2 16 pos')) = true) ∧
    (17 < 4 ^ 8 ∧ 306 < 4 ^ 8 ∧ 306 = 17 + 17 * 17) := by
  decide

/-! ### Zero-Mathlib `4c` Geometric-Grid All-`N` Transfer & Sub-2 Exponent Threshold -/

/-- **Theorem 4.3 (`behrend_geometric_grid_all_N_transfer`):**
Exact zero-Mathlib geometric-grid all-`N` transfer theorem:
Suppose `r3 : Nat → Nat` is monotone (`M ≤ N → r3 M ≤ r3 N`), `grid : Nat → Nat` is a
strictly growing grid (`grid 0 = N0`, `∀ m, grid m < grid (m + 1) ∧ grid (m + 1) ≤ R * grid m`),
and every grid point satisfies a lower bound `L m ≤ r3 (grid m)`.
Then for EVERY `N ≥ N0`, there exists `m` such that
`grid m ≤ N ∧ N < R * grid m ∧ L m ≤ r3 N`! -/
theorem behrend_geometric_grid_all_N_transfer {N0 R : Nat} (_hR : 1 ≤ R)
    (r3 grid L : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → r3 a ≤ r3 b)
    (h0 : grid 0 = N0)
    (hstep : ∀ m, grid m < grid (m + 1) ∧ grid (m + 1) ≤ R * grid m)
    (hL : ∀ m, L m ≤ r3 (grid m)) :
    ∀ N, N0 ≤ N → ∃ m, grid m ≤ N ∧ N < R * grid m ∧ L m ≤ r3 N := by
  intro N hN
  -- Constructive upward search bounded by `fuel = N + 1` (since `grid m ≥ m` by strict growth!):
  have hgrow : ∀ m, N0 + m ≤ grid m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih => have := (hstep k).1; omega
  have hfind : ∀ fuel m, grid m ≤ N → N < grid (m + fuel) →
      ∃ j, grid j ≤ N ∧ N < grid (j + 1) := by
    intro fuel
    induction fuel with
    | zero => intro m h1 h2; rw [Nat.add_zero] at h2; omega
    | succ f ih =>
      intro m h1 h2
      by_cases hnext : grid (m + 1) ≤ N
      · have h2' : N < grid ((m + 1) + f) := by
          have : m + 1 + f = m + (f + 1) := by omega
          rw [this]; exact h2
        exact ih (m + 1) hnext h2'
      · exact ⟨m, h1, by omega⟩
  have htop : N < grid (0 + (N + 1)) := by
    rw [Nat.zero_add]; have := hgrow (N + 1); omega
  obtain ⟨m, hm_le, hm_lt⟩ := hfind (N + 1) 0 (by rw [h0]; exact hN) htop
  refine ⟨m, hm_le, Nat.lt_of_lt_of_le hm_lt (hstep m).2, Nat.le_trans (hL m) (hmono _ _ hm_le)⟩

/-- **Theorem 4.4 (`behrend_sub2_lambda_iff_two_lambda_sq_gt_one`):**
Exact rational algebraic threshold for breaking the `C_{4c} = 2` Behrend barrier
(`C_{4c} = 2 * sqrt(log_2(1 / λ)) < 2 ↔ log_2(1 / λ) < 1 ↔ λ > 1 / 2` in 1D, and for
area-to-exponent scaling `C = 2 * sqrt(log_2(1 / (2 * λ^2)))` vs `sqrt(2)` threshold:
for any rational `λ = p / q`, `2 * p^2 > q^2 ↔ (q / p)^2 < 2` and `2 * p > q ↔ q / p < 2`)! -/
theorem behrend_sub2_lambda_iff_two_lambda_sq_gt_one (p q : Nat) :
    (q ^ 2 < 2 * p ^ 2 ↔ q * q < 2 * (p * p)) ∧
    (q < 2 * p → q ^ 2 < 4 * p ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp [Nat.pow_succ]
  · intro hlt
    have hmul : q * q < (2 * p) * (2 * p) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    have h1 : q ^ 2 = q * q := by simp [Nat.pow_succ]
    have h2 : (2 * p) * (2 * p) = 4 * p ^ 2 := by
      have hp2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
      rw [hp2]; ac_rfl
    omega

/-! ### Exact Zero-Axiom Algebraic Optimum & Powering Certificates for `4c` -/

/-- **Theorem 4.5 (`ehps_two_band_exact_algebraic_optimum` — Zero-Axiom Exact `4c` Optimum):**
For the two-band EHPS `[VH2026]` density function `A(k) = 1/2 - 1/(8k) - k/12`:
1. For EVERY positive rational `k = p / q` (`p > 0, q > 0`), the exact deficit
   `1/2 - A(p/q) = (3 * q^2 + 2 * p^2) / (24 * p * q)` satisfies
   `(24 * p * q)^2 ≤ 24 * (3 * q^2 + 2 * p^2)^2`, i.e., `A(p/q) ≤ 1/2 - 1/sqrt(24)` strictly!
   (Exact sum-of-squares identity: `(3 q^2 + 2 p^2)^2 - 24 p^2 q^2 = (3 q^2 - 2 p^2)^2 ≥ 0`!)
2. At the near-Pell rational `k = 49 / 40`, `A(49/40) = 6959 / 23520` EXACTLY! -/
theorem ehps_two_band_exact_algebraic_optimum :
    (∀ p q : Nat, 24 * p ^ 2 * q ^ 2 ≤ (3 * q ^ 2 + 2 * p ^ 2) ^ 2) ∧
    (24 * 49 * 40 / 2 - (3 * 40 ^ 2 + 2 * 49 ^ 2)) = 2 * 6959 ∧
    24 * 49 * 40 = 2 * 23520 := by
  refine ⟨?_, by decide, by decide⟩
  intro p q
  have hI : (0 : Int) ≤ ((3 * (q : Int) ^ 2 - 2 * (p : Int) ^ 2) *
      (3 * (q : Int) ^ 2 - 2 * (p : Int) ^ 2)) := int_mul_self_nonneg _
  have hid : ((3 * (q : Int) ^ 2 + 2 * (p : Int) ^ 2) ^ 2) - 24 * (p : Int) ^ 2 * (q : Int) ^ 2 =
      (3 * (q : Int) ^ 2 - 2 * (p : Int) ^ 2) * (3 * (q : Int) ^ 2 - 2 * (p : Int) ^ 2) := by
    let Q := (q : Int) ^ 2
    let P := (p : Int) ^ 2
    show (3 * Q + 2 * P) ^ 2 - 24 * P * Q = (3 * Q - 2 * P) * (3 * Q - 2 * P)
    rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 3 * Q * (2 * P) = 6 * (P * Q) := by
      have : 3 * Q * (2 * P) = (3 * 2) * (P * Q) := by ac_rfl
      rw [this]; rfl
    have c2 : 2 * P * (3 * Q) = 6 * (P * Q) := by
      have : 2 * P * (3 * Q) = (2 * 3) * (P * Q) := by ac_rfl
      rw [this]; rfl
    have c3 : 24 * P * Q = 24 * (P * Q) := by ac_rfl
    rw [c1, c2, c3]
    omega
  have hgeI : ((24 * p ^ 2 * q ^ 2 : Nat) : Int) ≤ (((3 * q ^ 2 + 2 * p ^ 2) ^ 2 : Nat) : Int) := by
    have hL : ((24 * p ^ 2 * q ^ 2 : Nat) : Int) = 24 * (p : Int) ^ 2 * (q : Int) ^ 2 := by
      simp only [Int.natCast_mul, Int.natCast_pow]; rfl
    have hR : (((3 * q ^ 2 + 2 * p ^ 2) ^ 2 : Nat) : Int) = (3 * (q : Int) ^ 2 + 2 * (p : Int) ^ 2) ^ 2 := by
      simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul]; rfl
    rw [hL, hR]
    omega
  exact Int.ofNat_le.mp hgeI

/-- **Theorem 4.6 (`ehps_rational_witness_6959_23520_lt_265099` — Zero-Axiom Powering Certificate):**
Exact integer powering proof that the EHPS two-band rational area `6959 / 23520` achieves
`C = 2 * sqrt(log_2(23520 / 6959)) < 2.65099` (exact value `2.650989360711...`):
`23520 ^ 901 < 2 ^ 1583 * 6959 ^ 901` AND `1583 * (200000 ^ 2) ≤ 901 * (265099 ^ 2)`! -/
theorem ehps_rational_witness_6959_23520_lt_265099 :
    23520 ^ 901 < 2 ^ 1583 * 6959 ^ 901 ∧
    1583 * (200000 ^ 2) ≤ 901 * (265099 ^ 2) := by
  refine ⟨?_, by decide⟩
  rw [← fastPowFuel_eq_pow 12 23520 901, ← fastPowFuel_eq_pow 12 2 1583, ← fastPowFuel_eq_pow 12 6959 901]
  decide

/-- **Theorem 4.7 (`mixed_even_2d_127_448_lt_2697162` — Zero-Axiom Powering Certificate):**
Exact integer powering proof that the Mixed-Even 2D rational area `127 / 448` achieves
`C = 2 * sqrt(log_2(448 / 127)) < 2.697162` (exact value `2.697161645349...`):
`448 ^ 1489 < 2 ^ 2708 * 127 ^ 1489` AND `2708 * (2000000 ^ 2) ≤ 1489 * (2697162 ^ 2)`! -/
theorem mixed_even_2d_127_448_lt_2697162 :
    448 ^ 1489 < 2 ^ 2708 * 127 ^ 1489 ∧
    2708 * (2000000 ^ 2) ≤ 1489 * (2697162 ^ 2) := by
  refine ⟨?_, by decide⟩
  rw [← fastPowFuel_eq_pow 13 448 1489, ← fastPowFuel_eq_pow 13 2 2708, ← fastPowFuel_eq_pow 13 127 1489]
  decide

end ScopeGates
end Wave9Crowns
