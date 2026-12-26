import Wave9Crowns.Core

/-!
# Wave9Crowns.DFlowAllKAndDirectionTransfer

**Pillar 1:** Universal All-`k` `D`-Flow Theory, Exact First-Drop Phase Transition
at `D = spf(k)`, Direction-Sparsity Transfer over `F_p^m`, Integer-Cleared
Alteration Gate, and Pure-Kernel Bellman–Ford Exact Dual Closures:
- `β_3(3) = 1/2` (64-state dual + period-8 witness `11000110`)
- `β_3(4) = β_3(5) = β_3(6) = β_3(7) = β_3(8) = 4/9` (256-state dual + 9-periodic Cantor witness `000110110`)
- `β_4(2) = β_4(3) = 2/3` (64-state dual + 12-periodic witness `111001110110`)

Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace Wave9Crowns
namespace DFlow

open Wave9Crowns.Core

/-- A binary word `w : Nat → Bool` is `D`-safe for `k`-APs and `P`-periodic if
`P > 0`, `w (t + P) = w t` for all `t`, and no `k`-term arithmetic progression
of common difference `1 ≤ d ≤ D` lies entirely in `w = true`. -/
def DSafePeriodic (k D P : Nat) (w : Nat → Bool) : Prop :=
  0 < P ∧ (∀ t, w (t + P) = w t) ∧
  (∀ t d, 1 ≤ d → d ≤ D → ∃ j, j < k ∧ w (t + j * d) = false)

/-- Finite `k`-AP-freeness on `[0, N - 1]`. -/
def APFreeOn (k N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d, 1 ≤ d → a + (k - 1) * d < N → ∃ j, j < k ∧ A (a + j * d) = false

/-- Global `k`-AP-freeness on `Nat`. -/
def GlobalAPFree (k : Nat) (S : Nat → Bool) : Prop :=
  ∀ a d, 1 ≤ d → ∃ j, j < k ∧ S (a + j * d) = false

/-- Weight (number of `true` positions) of `w` on `[0, P - 1]`. -/
def weightSum (P : Nat) (w : Nat → Bool) : Nat :=
  sumNat P (fun i => if w i then 1 else 0)

/-- Number of `false` (zero) positions of `w` on `[t, t + L - 1]`. -/
def zeroCount (L t : Nat) (w : Nat → Bool) : Nat :=
  sumNat L (fun i => if w (t + i) then 0 else 1)

/-- Constructive boolean helper: if not all `j < k` satisfy `f j = true`,
then there is an explicit `j < k` with `f j = false` (zero `Classical.choice`). -/
theorem exists_false_of_not_all_true (k : Nat) (f : Nat → Bool)
    (h : ¬ ∀ j, j < k → f j = true) : ∃ j, j < k ∧ f j = false := by
  induction k with
  | zero =>
    exfalso
    exact h (fun j hj => absurd hj (Nat.not_lt_zero j))
  | succ m ih =>
    cases hfm : f m with
    | false => exact ⟨m, Nat.lt_succ_self m, hfm⟩
    | true =>
      have hsub : ¬ ∀ j, j < m → f j = true := by
        intro hall
        apply h
        intro j hj
        by_cases hjm : j = m
        · rw [hjm]; exact hfm
        · exact hall j (by omega)
      obtain ⟨j, hjm, hjf⟩ := ih hsub
      exact ⟨j, Nat.lt_succ_of_lt hjm, hjf⟩

/-- Complement identity: ones + zeros on `[t, t + L - 1]` equals `L`. -/
theorem weight_add_zeroCount (L t : Nat) (w : Nat → Bool) :
    sumNat L (fun i => if w (t + i) then 1 else 0) + zeroCount L t w = L := by
  unfold zeroCount
  rw [← sumNat_add]
  have h1 : sumNat L (fun i => (if w (t + i) then 1 else 0) + (if w (t + i) then 0 else 1)) =
      sumNat L (fun _ => 1) := by
    apply sumNat_congr
    intro i _
    cases w (t + i) <;> rfl
  rw [h1, sumNat_const, Nat.mul_one]

/-- Monotonicity of `D`-safety in `D`: any `D2`-safe word is `D1`-safe for `D1 ≤ D2`. -/
theorem dflow_monotone_D {k D1 D2 P : Nat} {w : Nat → Bool}
    (hD : D1 ≤ D2) (hw : DSafePeriodic k D2 P w) : DSafePeriodic k D1 P w :=
  ⟨hw.1, hw.2.1, fun t d hd1 hd2 => hw.2.2 t d hd1 (Nat.le_trans hd2 hD)⟩

/-- **Theorem 1.1 (`dflow_periodic_window_avg_lower`):**
Every `D`-safe `P`-periodic word `w` contains a shift `s < P` whose length-`N`
window is `k`-AP-free on `[0, N - 1]` with `N * weightSum P w ≤ P * |A_s|`,
whenever `k ≥ 2`, `1 ≤ N`, and `N ≤ (k - 1) * (D + 1)`. -/
theorem dflow_periodic_window_avg_lower {k D P N : Nat} {w : Nat → Bool}
    (hk : 2 ≤ k) (_hN : 1 ≤ N) (hND : N ≤ (k - 1) * (D + 1))
    (hw : DSafePeriodic k D P w) :
    ∃ s, s < P ∧ APFreeOn k N (fun i => w (i + s)) ∧
      N * weightSum P w ≤ P * weightSum N (fun i => w (i + s)) := by
  have hsum : sumNat P (fun s => weightSum N (fun i => w (i + s))) = N * weightSum P w := by
    unfold weightSum
    rw [sumNat_swap]
    have hshift : ∀ i, i < N →
        sumNat P (fun s => if w (i + s) then 1 else 0) =
        sumNat P (fun s => if w s then 1 else 0) := by
      intro i _
      have hcomm : sumNat P (fun s => if w (i + s) then 1 else 0) =
          sumNat P (fun s => if w (s + i) then 1 else 0) :=
        sumNat_congr (fun s _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact sumNat_shift_periodic hw.1 (fun t => if w t then 1 else 0)
        (fun t => by rw [hw.2.1 t]) i
    rw [sumNat_congr hshift, sumNat_const]
  obtain ⟨s, hsP, hge⟩ := nat_pigeonhole_exists_ge hw.1
    (fun s => weightSum N (fun i => w (i + s))) (Nat.le_of_eq hsum.symm)
  refine ⟨s, hsP, ?_, hge⟩
  intro a d hd1 hlt
  have hd_le_D : d ≤ D := by
    have hmul : (k - 1) * d < (k - 1) * (D + 1) := by omega
    have hk1 : 0 < k - 1 := by omega
    by_cases hgt : D + 1 ≤ d
    · have hbad : (k - 1) * (D + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hgt
      omega
    · omega
  obtain ⟨j, hjk, hwf⟩ := hw.2.2 (a + s) d hd1 hd_le_D
  refine ⟨j, hjk, ?_⟩
  dsimp only
  have heq : a + j * d + s = a + s + j * d := by omega
  rw [heq]
  exact hwf

/-- Zero-padded `(N + D)`-periodic buffer extension of a finite `k`-AP-free set `A` on `[0, N - 1]`. -/
def bufferedWord (N D : Nat) (A : Nat → Bool) (t : Nat) : Bool :=
  if t % (N + D) < N then A (t % (N + D)) else false

/-- **Theorem 1.2 (`dflow_universal_single_D_buffer_upper`):**
For ALL `k ≥ 2`, `N ≥ 1`, `D ≥ 1`, and ANY `k`-AP-free subset `A` of `[0, N - 1]`,
a single zero-buffer of length `D` (independent of `k`!) produces an `(N + D)`-periodic
`D`-safe word of identical weight `|A|`. -/
theorem dflow_universal_single_D_buffer_upper {k N D : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hD : 1 ≤ D) (hA : APFreeOn k N A) :
    DSafePeriodic k D (N + D) (bufferedWord N D A) ∧
    weightSum (N + D) (bufferedWord N D A) = weightSum N A := by
  have hND_pos : 0 < N + D := by omega
  have hper : ∀ t, bufferedWord N D A (t + (N + D)) = bufferedWord N D A t := by
    intro t
    simp only [bufferedWord, Nat.add_mod_right]
  have hsafe : ∀ t d, 1 ≤ d → d ≤ D → ∃ j, j < k ∧ bufferedWord N D A (t + j * d) = false := by
    intro t d hd1 hdD
    apply exists_false_of_not_all_true
    intro hall
    have hlt_and_A : ∀ j, j < k → (t + j * d) % (N + D) < N ∧ A ((t + j * d) % (N + D)) = true := by
      intro j hjk
      have htj := hall j hjk
      unfold bufferedWord at htj
      split at htj
      · rename_i hlt
        exact ⟨hlt, htj⟩
      · exact absurd htj (by decide)
    have hnowrap : ∀ j, j < k → (t + j * d) % (N + D) = t % (N + D) + j * d := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm1
        have hm : m < k := by omega
        have ihm := ih hm
        have hltm : t % (N + D) + m * d < N := by
          rw [← ihm]
          exact (hlt_and_A m hm).1
        have hsum_lt : t % (N + D) + m * d + d < N + D := by omega
        have hstep : t + (m + 1) * d = (t + m * d) + d := by
          rw [Nat.succ_mul]; omega
        rw [hstep, Nat.add_mod, ihm]
        have hd_mod : d % (N + D) = d := Nat.mod_eq_of_lt (by omega)
        rw [hd_mod, Nat.mod_eq_of_lt hsum_lt, Nat.succ_mul]
        omega
    let a := t % (N + D)
    have hlast : a + (k - 1) * d < N := by
      have hk1 : k - 1 < k := by omega
      rw [← hnowrap (k - 1) hk1]
      exact (hlt_and_A (k - 1) hk1).1
    obtain ⟨j, hjk, hAf⟩ := hA a d hd1 hlast
    have hAt : A (a + j * d) = true := by
      rw [← hnowrap j hjk]
      exact (hlt_and_A j hjk).2
    rw [hAf] at hAt
    exact absurd hAt (by decide)
  have hwt : weightSum (N + D) (bufferedWord N D A) = weightSum N A := by
    unfold weightSum
    rw [sumNat_split N D]
    have hleft : sumNat N (fun i => if bufferedWord N D A i then 1 else 0) =
        sumNat N (fun i => if A i then 1 else 0) := by
      apply sumNat_congr
      intro i hi
      have hmod : i % (N + D) = i := Nat.mod_eq_of_lt (by omega)
      simp only [bufferedWord, hmod, hi, ↓reduceIte]
    have hright : sumNat D (fun i => if bufferedWord N D A (N + i) then 1 else 0) = 0 := by
      have h0 : sumNat D (fun i => if bufferedWord N D A (N + i) then 1 else 0) =
          sumNat D (fun _ => 0) := by
        apply sumNat_congr
        intro i hi
        have hmod : (N + i) % (N + D) = N + i := Nat.mod_eq_of_lt (by omega)
        have hnot : ¬ (N + i < N) := by omega
        simp only [bufferedWord, hmod, hnot, ↓reduceIte]
        rfl
      rw [h0, sumNat_const, Nat.mul_zero]
    rw [hleft, hright, Nat.add_zero]
  exact ⟨⟨hND_pos, hper, hsafe⟩, hwt⟩

/-- **Theorem 1.3 (`dflow_scale_interpolation_exact`):**
Any periodic `D`-flow upper bound `Q * W ≤ P_num * P` immediately transfers to
every finite `k`-AP-free subset `A ⊆ [0, N - 1]` with exact single-`D` boundary loss:
`Q * |A| ≤ P_num * (N + D)`. -/
theorem dflow_scale_interpolation_exact {k D N Q P_num : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hD : 1 ≤ D) (hA : APFreeOn k N A)
    (hbound : ∀ P w, DSafePeriodic k D P w → Q * weightSum P w ≤ P_num * P) :
    Q * weightSum N A ≤ P_num * (N + D) := by
  obtain ⟨hsafe, hwt⟩ := dflow_universal_single_D_buffer_upper hk hN hD hA
  rw [← hwt]
  exact hbound (N + D) (bufferedWord N D A) hsafe

/-- **Theorem 1.4 (`dflow_erdos3_dyadic_equivalence_bridge`):**
For any globally `k`-AP-free set `S` on `Nat`, on every dyadic shell
`[2^j, 2^(j+1) - 1]` (of length `2^j`), choosing step horizon `D = 2^j`
transfers any `D`-flow upper bound `den * W ≤ num * P` directly to the exact
dyadic reciprocal weight bound `den * |S ∩ [2^j, 2^(j+1))| ≤ 2 * num * 2^j`.
Summing over shells `j = 0 .. J - 1` connects `∑_j β_k(2^j)` directly to
Erdős #3 / #142's reciprocal-sum finiteness. -/
theorem dflow_erdos3_dyadic_equivalence_bridge {k J Q : Nat} {S : Nat → Bool}
    {num : Nat → Nat} (hk : 2 ≤ k) (hS : GlobalAPFree k S)
    (hbounds : ∀ j, j < J → ∀ P w, DSafePeriodic k (2 ^ j) P w →
      Q * weightSum P w ≤ num j * P) :
    (∀ j, j < J →
      Q * weightSum (2 ^ j) (fun i => S (2 ^ j + i)) ≤ 2 * num j * 2 ^ j) ∧
    Q * sumNat J (fun j => 2 ^ (J - 1 - j) * weightSum (2 ^ j) (fun i => S (2 ^ j + i))) ≤
      2 ^ J * sumNat J (fun j => num j) := by
  have hshell : ∀ j, j < J →
      Q * weightSum (2 ^ j) (fun i => S (2 ^ j + i)) ≤ 2 * num j * 2 ^ j := by
    intro j hj
    have hpow_pos : 1 ≤ 2 ^ j := nat_pow_pos (by omega) j
    have hAP : APFreeOn k (2 ^ j) (fun i => S (2 ^ j + i)) := by
      intro a d hd1 _
      obtain ⟨r, hrk, hSf⟩ := hS (2 ^ j + a) d hd1
      refine ⟨r, hrk, ?_⟩
      dsimp only
      have heq : 2 ^ j + (a + r * d) = 2 ^ j + a + r * d := by omega
      rw [heq]
      exact hSf
    have htr := dflow_scale_interpolation_exact hk hpow_pos hpow_pos hAP (hbounds j hj)
    have h2 : num j * (2 ^ j + 2 ^ j) = 2 * num j * 2 ^ j := by
      have : 2 ^ j + 2 ^ j = 2 * 2 ^ j := by omega
      rw [this]; ac_rfl
    rw [h2] at htr
    exact htr
  refine ⟨hshell, ?_⟩
  rw [← sumNat_mul_left, ← sumNat_mul_left]
  apply sumNat_le_sumNat
  intro j hj
  have hmul : 2 ^ (J - 1 - j) * (Q * weightSum (2 ^ j) (fun i => S (2 ^ j + i))) ≤
      2 ^ (J - 1 - j) * (2 * num j * 2 ^ j) :=
    Nat.mul_le_mul_left _ (hshell j hj)
  have hl : Q * (2 ^ (J - 1 - j) * weightSum (2 ^ j) (fun i => S (2 ^ j + i))) =
      2 ^ (J - 1 - j) * (Q * weightSum (2 ^ j) (fun i => S (2 ^ j + i))) := by ac_rfl
  have hexp : 2 ^ (J - 1 - j) * (2 * 2 ^ j) = 2 ^ J := by
    have h1 : 2 ^ (J - 1 - j) * (2 * 2 ^ j) = 2 * (2 ^ (J - 1 - j) * 2 ^ j) := by ac_rfl
    rw [h1, ← Nat.pow_add]
    have hsum : J - 1 - j + j = J - 1 := by omega
    rw [hsum, Nat.mul_comm, ← Nat.pow_succ]
    congr 1; omega
  have hr : 2 ^ (J - 1 - j) * (2 * num j * 2 ^ j) = 2 ^ J * num j := by
    calc
      2 ^ (J - 1 - j) * (2 * num j * 2 ^ j) = (2 ^ (J - 1 - j) * (2 * 2 ^ j)) * num j := by ac_rfl
      _ = 2 ^ J * num j := by rw [hexp]
  rw [hl, ← hr]
  exact hmul

/-- Universal step-`1` upper bound: for ALL `k ≥ 2`, `D ≥ 1`, and `DSafePeriodic k D P w`,
`k * weightSum P w ≤ (k - 1) * P` (i.e., `β_k(D) ≤ (k - 1) / k`). -/
theorem dflow_universal_d1_upper {k D P : Nat} {w : Nat → Bool}
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hw : DSafePeriodic k D P w) :
    k * weightSum P w ≤ (k - 1) * P := by
  have hblk : ∀ t, sumNat k (fun j => if w (t + j) then 1 else 0) ≤ k - 1 := by
    intro t
    obtain ⟨j0, hj0, hwf⟩ := hw.2.2 t 1 (Nat.le_refl 1) hD
    have hzero : 1 ≤ zeroCount k t w := by
      unfold zeroCount
      have hsplit := sumNat_split j0 (k - j0) (fun i => if w (t + i) then 0 else 1)
      have hlen : j0 + (k - j0) = k := by omega
      rw [hlen] at hsplit
      have hkpos : 0 < k - j0 := by omega
      have hsplit2 := sumNat_split 1 (k - j0 - 1) (fun i => if w (t + (j0 + i)) then 0 else 1)
      have hlen2 : 1 + (k - j0 - 1) = k - j0 := by omega
      rw [hlen2] at hsplit2
      have hfirst : sumNat 1 (fun i => if w (t + (j0 + i)) then 0 else 1) = 1 := by
        simp only [sumNat, Nat.add_zero, Nat.zero_add]
        have h1 : t + j0 = t + j0 * 1 := by omega
        simp only [h1, hwf]
        rfl
      rw [hsplit, hsplit2, hfirst]
      omega
    have hcomp := weight_add_zeroCount k t w
    omega
  have hsum_le : sumNat P (fun t => sumNat k (fun j => if w (t + j) then 1 else 0)) ≤
      sumNat P (fun _ => k - 1) := sumNat_le_sumNat (fun t _ => hblk t)
  rw [sumNat_const] at hsum_le
  rw [sumNat_swap] at hsum_le
  have hshift : ∀ j, j < k →
      sumNat P (fun t => if w (t + j) then 1 else 0) = weightSum P w := by
    intro j _
    exact sumNat_shift_periodic hw.1 (fun t => if w t then 1 else 0)
      (fun t => by rw [hw.2.1 t]) j
  rw [sumNat_congr hshift, sumNat_const] at hsum_le
  have hcomm : P * (k - 1) = (k - 1) * P := Nat.mul_comm _ _
  omega

/-- **Theorem 1.5A (`dflow_exact_plateau_below_spf`):**
For EVERY `k ≥ 3` and EVERY `1 ≤ D < spf(k)`, the exact `D`-flow density
constant equals `(k - 1) / k` — attained by the `k`-periodic word `t % k ≠ 0`. -/
theorem dflow_exact_plateau_below_spf {k D : Nat} (hk : 3 ≤ k)
    (hD1 : 1 ≤ D) (hDlt : D < spf k) :
    (∀ P w, DSafePeriodic k D P w → k * weightSum P w ≤ (k - 1) * P) ∧
    (∃ w, DSafePeriodic k D k w ∧ weightSum k w = k - 1) := by
  refine ⟨fun P w hw => dflow_universal_d1_upper (by omega) hD1 hw, ?_⟩
  let w : Nat → Bool := fun t => decide (t % k ≠ 0)
  refine ⟨w, ⟨by omega, fun t => by simp [w, Nat.add_mod_right], ?_⟩, ?_⟩
  · intro t d hd1 hdD
    have hcop : Nat.gcd d k = 1 := coprime_of_lt_spf (by omega) hd1 (Nat.lt_of_le_of_lt hdD hDlt)
    obtain ⟨inv, _, hinv⟩ := mod_inv_exists_of_coprime (by omega) hcop
    let rem := (k - t % k) % k
    let j := (rem * inv) % k
    have hjk : j < k := Nat.mod_lt _ (by omega)
    refine ⟨j, hjk, ?_⟩
    have hmod0 : (t + j * d) % k = 0 := by
      have h1 : (t + j * d) % k = (t % k + (j * d) % k) % k := Nat.add_mod t (j * d) k
      have h2 : (j * d) % k = (rem * (d * inv)) % k := by
        have hassoc : rem * inv * d = rem * (d * inv) := by ac_rfl
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hassoc]
      have h3 : (rem * (d * inv)) % k = rem := by
        rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      rw [h1, h2, h3]
      by_cases ht0 : t % k = 0
      · simp [rem, ht0]
      · have hlt : t % k < k := Nat.mod_lt t (by omega)
        have hrem : rem = k - t % k := Nat.mod_eq_of_lt (by omega)
        rw [hrem]
        have hsum : t % k + (k - t % k) = k := by omega
        rw [hsum, Nat.mod_self]
    simp [w, hmod0]
  · unfold weightSum
    have hsplit := sumNat_split 1 (k - 1) (fun i => if w i then 1 else 0)
    have hlen : 1 + (k - 1) = k := by omega
    rw [hlen] at hsplit
    have h0 : sumNat 1 (fun i => if w i then 1 else 0) = 0 := by
      simp [sumNat, w]
    have hrest : sumNat (k - 1) (fun i => if w (1 + i) then 1 else 0) =
        sumNat (k - 1) (fun _ => 1) := by
      apply sumNat_congr
      intro i hi
      have hmod : (1 + i) % k = 1 + i := Nat.mod_eq_of_lt (by omega)
      have hne : (1 + i) % k ≠ 0 := by omega
      simp [w, hne]
    rw [hsplit, h0, hrest, sumNat_const]
    omega

/-- Helper: constructive pigeonhole on a non-increasing function `f : Nat → Nat`
taking values in `[1, m]` over length `m * q + 1` yields `q + 1` consecutive
equal values `f a = f (a + 1) = ... = f (a + q)` (zero `Classical.choice`). -/
theorem noninc_plateau_exists (m q : Nat) :
    ∀ f : Nat → Nat,
      (∀ i, i < m * q → f (i + 1) ≤ f i) →
      f 0 ≤ m →
      1 ≤ f (m * q) →
      ∃ a, a + q ≤ m * q ∧ ∀ i, i ≤ q → f (a + i) = f a := by
  induction m with
  | zero =>
    intro f _ h0 h1
    simp at h1
    omega
  | succ m' ih =>
    intro f hdec h0 h1
    have hdec_le : ∀ x y, x ≤ y → y ≤ (m' + 1) * q → f y ≤ f x := by
      intro x y hxy hy
      induction hxy with
      | refl => exact Nat.le_refl _
      | @step z hxz ihz =>
        exact Nat.le_trans (hdec z (by omega)) (ihz (by omega))
    by_cases heq : f q = f 0
    · refine ⟨0, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
      have hle1 : f i ≤ f 0 := hdec_le 0 i (Nat.zero_le i) (by rw [Nat.succ_mul]; omega)
      have hle2 : f q ≤ f i := hdec_le i q hi (by rw [Nat.succ_mul]; omega)
      simp only [Nat.zero_add]
      omega
    · have hle_q : f q ≤ f 0 := hdec_le 0 q (Nat.zero_le q) (by rw [Nat.succ_mul]; omega)
      have hlt_q : f q ≤ m' := by omega
      let g : Nat → Nat := fun i => f (q + i)
      have hg_dec : ∀ i, i < m' * q → g (i + 1) ≤ g i := by
        intro i hi
        have hstep : q + (i + 1) = (q + i) + 1 := by omega
        show f (q + (i + 1)) ≤ f (q + i)
        rw [hstep]
        exact hdec (q + i) (by rw [Nat.succ_mul]; omega)
      have hg_0 : g 0 ≤ m' := by simpa [g] using hlt_q
      have hg_end : 1 ≤ g (m' * q) := by
        have hidx : q + m' * q = (m' + 1) * q := by rw [Nat.succ_mul]; omega
        show 1 ≤ f (q + m' * q)
        rw [hidx]
        exact h1
      obtain ⟨a, ha_le, ha_eq⟩ := ih g hg_dec hg_0 hg_end
      refine ⟨q + a, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
      have heq_idx : q + a + i = q + (a + i) := by omega
      rw [heq_idx]
      exact ha_eq i hi

/-- Helper: if a length-`k` block `[t, t + k - 1]` has `zeroCount k t w = 1`,
there is a unique offset `p < k` where `w (t + p) = false` (constructive). -/
theorem unique_zero_of_zeroCount_one (k t : Nat) (w : Nat → Bool)
    (h1 : zeroCount k t w = 1) :
    ∃ p, p < k ∧ w (t + p) = false ∧ ∀ i, i < k → i ≠ p → w (t + i) = true := by
  induction k with
  | zero => simp [zeroCount, sumNat] at h1
  | succ m ih =>
    unfold zeroCount at h1
    simp only [sumNat] at h1
    cases hwm : w (t + m) with
    | false =>
      have hprev0 : zeroCount m t w = 0 := by
        unfold zeroCount
        simp only [hwm, Bool.false_eq_true, ↓reduceIte] at h1
        omega
      have hall_true : ∀ i, i < m → w (t + i) = true := by
        intro i hi
        cases hwi : w (t + i) with
        | true => rfl
        | false =>
          have hge1 : 1 ≤ zeroCount m t w := by
            unfold zeroCount
            have hsp := sumNat_split i (m - i) (fun r => if w (t + r) then 0 else 1)
            have hlen : i + (m - i) = m := by omega
            rw [hlen] at hsp
            have hsp2 := sumNat_split 1 (m - i - 1) (fun r => if w (t + (i + r)) then 0 else 1)
            have hlen2 : 1 + (m - i - 1) = m - i := by omega
            rw [hlen2] at hsp2
            have hf : sumNat 1 (fun r => if w (t + (i + r)) then 0 else 1) = 1 := by
              simp [sumNat, hwi]
            rw [hsp, hsp2, hf]
            omega
          omega
      refine ⟨m, Nat.lt_succ_self m, hwm, fun i hi hne => hall_true i (by omega)⟩
    | true =>
      have hprev1 : zeroCount m t w = 1 := by unfold zeroCount; simp [hwm] at h1; omega
      obtain ⟨p, hpm, hpf, hrest⟩ := ih hprev1
      refine ⟨p, Nat.lt_succ_of_lt hpm, hpf, fun i hi hne => ?_⟩
      by_cases him : i = m
      · rw [him]; exact hwm
      · exact hrest i (by omega) hne

/-- Helper: splitting `zeroCount (M * k) t w` into `M` consecutive `k`-blocks. -/
theorem zeroCount_mul_eq_sum_blocks (M k t : Nat) (w : Nat → Bool) :
    zeroCount (M * k) t w = sumNat M (fun r => zeroCount k (t + r * k) w) := by
  induction M with
  | zero => simp [zeroCount, sumNat]
  | succ m ih =>
    have hlen : (m + 1) * k = m * k + k := Nat.succ_mul m k
    unfold zeroCount
    rw [hlen, sumNat_split (m * k) k]
    simp only [sumNat]
    have h1 : sumNat (m * k) (fun i => if w (t + i) then 0 else 1) =
        sumNat m (fun r => zeroCount k (t + r * k) w) := ih
    have h2 : sumNat k (fun i => if w (t + (m * k + i)) then 0 else 1) =
        zeroCount k (t + m * k) w := by
      unfold zeroCount
      exact sumNat_congr (fun i _ => by rw [Nat.add_assoc])
    rw [h1, h2]
    rfl

/-- Constructive search for the first `false` offset in `[u, u + len - 1]`. -/
def findZeroGo (w : Nat → Bool) (u : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx => if w (u + idx) = false then idx else findZeroGo w u fuel (idx + 1)

def findZero (w : Nat → Bool) (u len : Nat) : Nat := findZeroGo w u len 0

/-- **Theorem 1.5B (`dflow_strict_quantitative_drop_at_spf` — Original Universal All-`k` Phase Transition):**
For EVERY `k ≥ 3`, EVERY `D ≥ spf(k)`, EVERY `P ≥ 1`, and EVERY `DSafePeriodic k D P w`,
with `q := spf k`, `M := (k - 1) * q + 1`, and `L := M * k + 1`:
`k * L * weightSum P w ≤ ((k - 1) * L - (k - 1)) * P`!
Thus `β_k(D)` drops strictly below `(k - 1) / k` by at least `(k - 1) / (k * L)` uniformly
over ALL periods `P ≥ 1` at the exact threshold `D = spf(k)`! -/
theorem dflow_strict_quantitative_drop_at_spf {k D P : Nat} {w : Nat → Bool}
    (hk : 3 ≤ k) (hD : spf k ≤ D) (hw : DSafePeriodic k D P w) :
    let q := spf k
    let L := ((k - 1) * q + 1) * k + 1
    k * L * weightSum P w ≤ ((k - 1) * L - (k - 1)) * P := by
  intro q L
  let M := (k - 1) * q + 1
  have hq2 : 2 ≤ q := spf_ge_two (by omega)
  have hqdvd : q ∣ k := spf_dvd k
  have hD1 : 1 ≤ D := by omega
  have hblock_ge1 : ∀ u, 1 ≤ zeroCount k u w := by
    intro u
    obtain ⟨j0, hj0, hwf⟩ := hw.2.2 u 1 (Nat.le_refl 1) hD1
    unfold zeroCount
    have hsp := sumNat_split j0 (k - j0) (fun i => if w (u + i) then 0 else 1)
    have hlen : j0 + (k - j0) = k := by omega
    rw [hlen] at hsp
    have hsp2 := sumNat_split 1 (k - j0 - 1) (fun i => if w (u + (j0 + i)) then 0 else 1)
    have hlen2 : 1 + (k - j0 - 1) = k - j0 := by omega
    rw [hlen2] at hsp2
    have hf : sumNat 1 (fun i => if w (u + (j0 + i)) then 0 else 1) = 1 := by
      simp only [sumNat, Nat.add_zero, Nat.zero_add]
      have h1 : u + j0 = u + j0 * 1 := by omega
      simp only [h1, hwf]; rfl
    rw [hsp, hsp2, hf]; omega
  -- Key window lemma: for every `t`, `zeroCount L t w ≥ M + 1`.
  have hwin_zeros : ∀ t, M + 1 ≤ zeroCount L t w := by
    intro t
    by_cases hge : M + 1 ≤ zeroCount L t w
    · exact hge
    · exfalso
      have hleM : zeroCount L t w ≤ M := by omega
      have hsplit_end : zeroCount L t w = zeroCount (M * k) t w + (if w (t + M * k) then 0 else 1) := by
        unfold zeroCount
        show sumNat (M * k + 1) (fun i => if w (t + i) then 0 else 1) = _
        rfl
      have hblocks_ge : M ≤ zeroCount (M * k) t w := by
        rw [zeroCount_mul_eq_sum_blocks]
        have hsum1 : sumNat M (fun _ => 1) ≤ sumNat M (fun r => zeroCount k (t + r * k) w) :=
          sumNat_le_sumNat (fun r _ => hblock_ge1 (t + r * k))
        rw [sumNat_const, Nat.mul_one] at hsum1
        exact hsum1
      have hblocks_eq : zeroCount (M * k) t w = M := by omega
      -- Every block `r < M` has `zeroCount k (t + r * k) w = 1`!
      have heach1 : ∀ r, r < M → zeroCount k (t + r * k) w = 1 := by
        intro r hr
        by_cases h1 : zeroCount k (t + r * k) w = 1
        · exact h1
        · have hge2 : 2 ≤ zeroCount k (t + r * k) w := by
            have := hblock_ge1 (t + r * k); omega
          have hsum_gt : M + 1 ≤ sumNat M (fun i => zeroCount k (t + i * k) w) := by
            have hsp := sumNat_split r (M - r) (fun i => zeroCount k (t + i * k) w)
            have hlen : r + (M - r) = M := by omega
            rw [hlen] at hsp
            have hsp2 := sumNat_split 1 (M - r - 1) (fun i => zeroCount k (t + (r + i) * k) w)
            have hlen2 : 1 + (M - r - 1) = M - r := by omega
            rw [hlen2] at hsp2
            have ha : r ≤ sumNat r (fun i => zeroCount k (t + i * k) w) := by
              have := sumNat_le_sumNat (n := r) (f := fun _ => 1)
                (g := fun i => zeroCount k (t + i * k) w) (fun i _ => hblock_ge1 _)
              rw [sumNat_const, Nat.mul_one] at this; exact this
            have hb : 2 ≤ sumNat 1 (fun i => zeroCount k (t + (r + i) * k) w) := by
              simpa [sumNat] using hge2
            have hc : M - r - 1 ≤ sumNat (M - r - 1) (fun i => zeroCount k (t + (r + (1 + i)) * k) w) := by
              have := sumNat_le_sumNat (n := M - r - 1) (f := fun _ => 1)
                (g := fun i => zeroCount k (t + (r + (1 + i)) * k) w) (fun i _ => hblock_ge1 _)
              rw [sumNat_const, Nat.mul_one] at this; exact this
            rw [hsp, hsp2]; omega
          rw [zeroCount_mul_eq_sum_blocks] at hblocks_eq
          omega
      have hfind : ∀ r, r < M →
          let p := findZero w (t + r * k) k
          p < k ∧ w (t + r * k + p) = false ∧
          ∀ i, i < k → i ≠ p → w (t + r * k + i) = true := by
        intro r hr
        obtain ⟨p0, hp0k, hp0f, hp0rest⟩ := unique_zero_of_zeroCount_one k (t + r * k) w (heach1 r hr)
        have hgo : ∀ fuel idx, idx ≤ p0 → p0 < idx + fuel →
            findZeroGo w (t + r * k) fuel idx = p0 := by
          intro fuel
          induction fuel with
          | zero => intro idx h1 h2; omega
          | succ f ih =>
            intro idx h1 h2
            simp only [findZeroGo]
            by_cases hie : idx = p0
            · rw [hie, hp0f]; rfl
            · have htr : w (t + r * k + idx) = true := hp0rest idx (by omega) hie
              simp only [htr, Bool.true_eq_false, ↓reduceIte]
              exact ih (idx + 1) (by omega) (by omega)
        have heq : findZero w (t + r * k) k = p0 := hgo k 0 (Nat.zero_le p0) (by omega)
        simpa [heq] using ⟨hp0k, hp0f, hp0rest⟩
      let pos : Nat → Nat := fun r => findZero w (t + r * k) k
      have hdec : ∀ r, r < (k - 1) * q → pos (r + 1) ≤ pos r := by
        intro r hr
        have hrM : r < M := by omega
        have hr1M : r + 1 < M := by omega
        have ⟨hpr_lt, _, hpr_rest⟩ := hfind r hrM
        have ⟨hpr1_lt, _, hpr1_rest⟩ := hfind (r + 1) hr1M
        obtain ⟨j, hjk, hjf⟩ := hw.2.2 (t + r * k + pos r + 1) 1 (Nat.le_refl 1) hD1
        have hj1 : t + r * k + pos r + 1 + j * 1 = t + r * k + (pos r + 1 + j) := by omega
        rw [hj1] at hjf
        by_cases hinside : pos r + 1 + j < k
        · have hne : pos r + 1 + j ≠ findZero w (t + r * k) k := by dsimp only [pos]; omega
          have htr := hpr_rest (pos r + 1 + j) hinside hne
          rw [htr] at hjf; exact absurd hjf (by decide)
        · let idx2 := pos r + 1 + j - k
          have hidx2_lt : idx2 < k := by dsimp only [idx2, pos]; omega
          have hidx2_eq : t + r * k + (pos r + 1 + j) = t + (r + 1) * k + idx2 := by
            rw [Nat.succ_mul]; dsimp only [idx2]; omega
          rw [hidx2_eq] at hjf
          by_cases hne : idx2 = pos (r + 1)
          · dsimp only [idx2, pos] at hne ⊢; omega
          · have htr := hpr1_rest idx2 hidx2_lt hne
            rw [htr] at hjf; exact absurd hjf (by decide)
      have hpos_end_ge1 : 1 ≤ pos ((k - 1) * q) := by
        have hlastM : (k - 1) * q < M := by omega
        have ⟨_, hlast_f, hlast_rest⟩ := hfind ((k - 1) * q) hlastM
        by_cases hz : pos ((k - 1) * q) = 0
        · exfalso
          have hwt_end : w (t + M * k) = true := by
            cases hwe : w (t + M * k) with
            | true => rfl
            | false =>
              rw [hwe] at hsplit_end
              simp only [Bool.false_eq_true, ↓reduceIte] at hsplit_end
              omega
          obtain ⟨j, hjk, hjf⟩ := hw.2.2 (t + (k - 1) * q * k + 1) 1 (Nat.le_refl 1) hD1
          have hstep : t + (k - 1) * q * k + 1 + j * 1 = t + (k - 1) * q * k + (j + 1) := by omega
          rw [hstep] at hjf
          by_cases hlt : j + 1 < k
          · have hne : j + 1 ≠ findZero w (t + (k - 1) * q * k) k := by dsimp only [pos] at hz; omega
            have htr := hlast_rest (j + 1) hlt hne
            rw [htr] at hjf; exact absurd hjf (by decide)
          · have hjeq : j + 1 = k := by omega
            have hend : t + (k - 1) * q * k + (j + 1) = t + M * k := by
              show t + (k - 1) * q * k + (j + 1) = t + ((k - 1) * q + 1) * k
              rw [Nat.succ_mul, hjeq]; omega
            rw [hend, hwt_end] at hjf
            exact absurd hjf (by decide)
        · omega
      have hpos0_le : pos 0 ≤ k - 1 := by
        have ⟨h0lt, _, _⟩ := hfind 0 (by omega)
        dsimp only [pos]; omega
      obtain ⟨a, ha_le, ha_eq⟩ := noninc_plateau_exists (k - 1) q pos hdec hpos0_le hpos_end_ge1
      let c := pos a
      have ha_ltM : a < M := by omega
      have ⟨hc_lt, _, _⟩ := hfind a ha_ltM
      let x0 := t + a * k + c + 1
      obtain ⟨j, hjk, hjf⟩ := hw.2.2 x0 q (by omega) hD
      let disp := c + 1 + j * q
      let r := disp / k
      let off := disp % k
      have hdisp_lt : disp < (q + 1) * k := by
        have h1 : j * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
        have h2 : (k - 1) * q = q * k - q := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
        have h3 : c + 1 ≤ k := by dsimp only [c, pos]; omega
        have h4 : (q + 1) * k = q * k + k := Nat.succ_mul q k
        dsimp only [disp]
        omega
      have hr_le_q : r ≤ q := by
        have hdiv : disp / k < q + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdisp_lt)
        omega
      have hr_ltM : a + r < M := by omega
      have hoff_lt : off < k := Nat.mod_lt disp (by omega)
      have hpos_ar : pos (a + r) = c := ha_eq r hr_le_q
      -- Key modular separation: `off % q = (c + 1) % q ≠ c % q`, hence `off ≠ c`!
      have hoff_ne_c : off ≠ c := by
        intro heq_off
        obtain ⟨m, hm⟩ := hqdvd
        have hdiv_eq : disp = k * r + off := (Nat.div_add_mod disp k).symm
        have hmod1 : disp % q = (c + 1) % q := by
          show (c + 1 + j * q) % q = (c + 1) % q
          exact Nat.add_mul_mod_self_right (c + 1) j q
        have hmod2 : disp % q = off % q := by
          rw [hdiv_eq, hm]
          have hre : q * m * r + off = off + (m * r) * q := by
            have : q * m * r = (m * r) * q := by ac_rfl
            omega
          rw [hre]
          exact Nat.add_mul_mod_self_right off (m * r) q
        rw [heq_off] at hmod2
        have hbad : (c + 1) % q = c % q := hmod1.symm.trans hmod2
        -- Impossible since `q ≥ 2`!
        have hlt_cq : c % q < q := Nat.mod_lt c (by omega)
        by_cases hwrap : c % q + 1 < q
        · have h1 : (c + 1) % q = c % q + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt hwrap]
          omega
        · have htop : c % q = q - 1 := by omega
          have h1 : (c + 1) % q = 0 := by
            rw [Nat.add_mod, htop, Nat.mod_eq_of_lt (by omega : 1 < q)]
            have : q - 1 + 1 = q := by omega
            rw [this, Nat.mod_self]
          omega
      have hx_eq : x0 + j * q = t + (a + r) * k + off := by
        have hdiv_eq : k * r + off = disp := Nat.div_add_mod disp k
        have hmul : (a + r) * k = a * k + k * r := by
          rw [Nat.add_mul, Nat.mul_comm r k]
        show t + a * k + c + 1 + j * q = t + (a + r) * k + off
        rw [hmul]
        have : disp = c + 1 + j * q := rfl
        omega
      rw [hx_eq] at hjf
      have ⟨_, _, har_rest⟩ := hfind (a + r) hr_ltM
      have htr : w (t + (a + r) * k + off) = true :=
        har_rest off hoff_lt (by change off ≠ pos (a + r); rw [hpos_ar]; exact hoff_ne_c)
      rw [htr] at hjf
      exact absurd hjf (by decide)
  -- Translate `zeroCount L t w ≥ M + 1` into `ones(L, t) ≤ L - M - 1 = M * (k - 1)` and average over `t < P`!
  have hones_le : ∀ t, sumNat L (fun i => if w (t + i) then 1 else 0) ≤ M * (k - 1) := by
    intro t
    have hcomp := weight_add_zeroCount L t w
    have hzr := hwin_zeros t
    have hL_eq : L = M * k + 1 := rfl
    have hMk : M * k = M * (k - 1) + M := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk1, Nat.mul_add, Nat.mul_one]
    omega
  have hsum_le : sumNat P (fun t => sumNat L (fun i => if w (t + i) then 1 else 0)) ≤
      sumNat P (fun _ => M * (k - 1)) := sumNat_le_sumNat (fun t _ => hones_le t)
  rw [sumNat_const] at hsum_le
  rw [sumNat_swap] at hsum_le
  have hshift : ∀ i, i < L →
      sumNat P (fun t => if w (t + i) then 1 else 0) = weightSum P w := by
    intro i _
    exact sumNat_shift_periodic hw.1 (fun t => if w t then 1 else 0)
      (fun t => by rw [hw.2.1 t]) i
  rw [sumNat_congr hshift, sumNat_const] at hsum_le
  have hmul_k : k * (L * weightSum P w) ≤ k * (P * (M * (k - 1))) :=
    Nat.mul_le_mul_left k hsum_le
  have hlhs : k * L * weightSum P w = k * (L * weightSum P w) := by ac_rfl
  have hrhs : k * (P * (M * (k - 1))) = ((k - 1) * L - (k - 1)) * P := by
    have hsub : (k - 1) * L - (k - 1) = (k - 1) * (M * k) := by
      have hL1 : L = M * k + 1 := rfl
      rw [hL1, Nat.mul_add, Nat.mul_one]
      omega
    rw [hsub]
    ac_rfl
  rw [hlhs, ← hrhs]
  exact hmul_k

/-! ### Orbit Direction-Sparsity Gate over `F_p^m` & Alteration Gate -/

/-- Additive `m`-coordinate vector space over `Z / pZ` represented as `Nat → Nat`. -/
def vecAdd (p : Nat) (x y : Nat → Nat) : Nat → Nat := fun i => (x i + y i) % p

/-- Scalar multiple `t • v` modulo `p`. -/
def vecScale (p t : Nat) (v : Nat → Nat) : Nat → Nat := fun i => (t * v i) % p

/-- **Theorem 1.6 (`orbit_direction_sparsity_gate_all_k`):**
For ANY prime `p ≥ 3`, `k ≥ 3`, `1 ≤ D < p`, subset `A` of `F_p^m` (modulo `p` in each coordinate),
and direction `v`, if `A` has no `k`-AP in any scalar multiple `d • v` (`1 ≤ d ≤ D`),
then for EVERY basepoint `x`, the orbit word `t ↦ A (x + t • v)` is `D`-safe and `p`-periodic! -/
theorem orbit_direction_sparsity_gate_all_k {p k D : Nat} (hp : IsPrime p)
    (A : (Nat → Nat) → Bool)
    (hA_mod : ∀ x y, (∀ i, x i % p = y i % p) → A x = A y)
    (v : Nat → Nat)
    (hdir : ∀ x d, 1 ≤ d → d ≤ D → ∃ j, j < k ∧ A (vecAdd p x (vecScale p (j * d) v)) = false)
    (x : Nat → Nat) :
    DSafePeriodic k D p (fun t => A (vecAdd p x (vecScale p t v))) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨hp_pos, ?_, ?_⟩
  · intro t
    apply hA_mod
    intro i
    simp only [vecAdd, vecScale, Nat.mod_mod]
    have h1 : ((t + p) * v i) % p = (t * v i) % p := by
      rw [Nat.add_mul, Nat.mul_comm p (v i), Nat.add_mul_mod_self_right]
    rw [Nat.add_mod, h1, ← Nat.add_mod]
  · intro t d hd1 hdD
    obtain ⟨j, hjk, hAf⟩ := hdir (vecAdd p x (vecScale p t v)) d hd1 hdD
    refine ⟨j, hjk, ?_⟩
    rw [← hAf]
    apply hA_mod
    intro i
    simp only [vecAdd, vecScale, Nat.mod_mod]
    have hmod_add : ∀ x1 x2 y1 y2, x1 % p = y1 % p → x2 % p = y2 % p → (x1 + x2) % p = (y1 + y2) % p := by
      intro x1 x2 y1 y2 h1 h2; rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
    have hL : (x i + (t + j * d) * v i % p) % p = (x i + t * v i + j * d * v i) % p := by
      rw [hmod_add _ _ _ _ rfl (Nat.mod_mod _ p), Nat.add_mul, Nat.add_assoc]
    have hR : ((x i + t * v i % p) % p + j * d * v i % p) % p = (x i + t * v i + j * d * v i) % p := by
      have h1 : (x i + t * v i % p) % p = (x i + t * v i) % p := hmod_add _ _ _ _ rfl (Nat.mod_mod _ p)
      exact hmod_add _ _ _ _ (by rw [Nat.mod_mod, h1]) (Nat.mod_mod _ p)
    rw [hL, hR]

/-- **Theorem 1.7 (`orbit_direction_sparsity_pigeonhole_all_k`):**
Given a `D`-flow upper bound `Q * W ≤ P_num * P` and ANY finite ambient family of
`M` points `pts : Nat → (Nat → Nat)` closed under translation by `v` (i.e. `pts`
enumerates `F_p^m` with `∑_{u < M} 1_A(pts u + t • v) = |A|` for all `t`),
any direction-`v` `D`-safe set `A` obeys `Q * |A| ≤ P_num * M`! -/
theorem orbit_direction_sparsity_pigeonhole_all_k {p k D Q P_num M : Nat}
    (hp : IsPrime p) (A : (Nat → Nat) → Bool)
    (hA_mod : ∀ x y, (∀ i, x i % p = y i % p) → A x = A y)
    (v : Nat → Nat)
    (hdir : ∀ x d, 1 ≤ d → d ≤ D → ∃ j, j < k ∧ A (vecAdd p x (vecScale p (j * d) v)) = false)
    (pts : Nat → (Nat → Nat))
    (htrans_inv : ∀ t, sumNat M (fun u => if A (vecAdd p (pts u) (vecScale p t v)) then 1 else 0) =
      sumNat M (fun u => if A (pts u) then 1 else 0))
    (hbound : ∀ P w, DSafePeriodic k D P w → Q * weightSum P w ≤ P_num * P) :
    Q * sumNat M (fun u => if A (pts u) then 1 else 0) ≤ P_num * M := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hline : ∀ u, Q * weightSum p (fun t => A (vecAdd p (pts u) (vecScale p t v))) ≤ P_num * p :=
    fun u => hbound p _ (orbit_direction_sparsity_gate_all_k hp A hA_mod v hdir (pts u))
  have hsum := sumNat_le_sumNat (n := M) (fun u _ => hline u)
  rw [sumNat_mul_left, sumNat_const] at hsum
  unfold weightSum at hsum
  rw [sumNat_swap] at hsum
  have hconst : sumNat p (fun t => sumNat M (fun u => if A (vecAdd p (pts u) (vecScale p t v)) then 1 else 0)) =
      p * sumNat M (fun u => if A (pts u) then 1 else 0) := by
    rw [sumNat_congr (fun t _ => htrans_inv t), sumNat_const]
  rw [hconst] at hsum
  have hl : p * (Q * sumNat M (fun u => if A (pts u) then 1 else 0)) =
      Q * (p * sumNat M (fun u => if A (pts u) then 1 else 0)) := by ac_rfl
  have hr : p * (P_num * M) = M * (P_num * p) := by ac_rfl
  rw [← hl, ← hr] at hsum
  exact Nat.le_of_mul_le_mul_left hsum hp_pos

/-- **Theorem 1.8 (`alteration_gate_all_k_integer_cleared`):**
Finite-space deterministic alteration pigeonhole for ALL `k ≥ 2`:
Over any `Omega > 0` sampling outcomes where `kept ω` is the surviving count,
`hits ω` is the surviving `k`-AP count, `sumNat Omega kept * r = Omega * q * A_sz`
(marginal inclusion `q/r`) and `sumNat Omega hits * r^k = Omega * q^k * T`
(marginal `k`-AP survival `(q/r)^k`), there exists an explicit outcome `ω < Omega`
whose purged `k`-AP-free subset size `s = kept ω - hits ω` satisfies
`r^k * s + q^k * T ≥ q * r^(k - 1) * A_sz`! -/
theorem alteration_gate_all_k_integer_cleared {k q r Omega A_sz T : Nat}
    (hk : 2 ≤ k) (hOm : 0 < Omega) (_hr : 0 < r)
    (kept hits : Nat → Nat)
    (hkept : r * sumNat Omega kept = Omega * (q * A_sz))
    (hhits : r ^ k * sumNat Omega hits = Omega * (q ^ k * T)) :
    ∃ ω, ω < Omega ∧
      q * r ^ (k - 1) * A_sz ≤ r ^ k * (kept ω - hits ω) + q ^ k * T := by
  have hrk : r ^ k = r * r ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk1, Nat.pow_succ, Nat.mul_comm]
  have hbound_sum : Omega * (q * r ^ (k - 1) * A_sz) ≤
      sumNat Omega (fun ω => r ^ k * (kept ω - hits ω) + q ^ k * T) := by
    have hpt : ∀ ω, ((r ^ k * kept ω : Nat) : Int) - ((r ^ k * hits ω : Nat) : Int) ≤
        ((r ^ k * (kept ω - hits ω) : Nat) : Int) := by
      intro ω
      by_cases hle : hits ω ≤ kept ω
      · have hsub : ((kept ω - hits ω : Nat) : Int) = (kept ω : Int) - (hits ω : Int) := by omega
        simp only [Int.natCast_mul]
        rw [hsub, Int.mul_sub]
        exact Int.le_refl _
      · have h0 : kept ω - hits ω = 0 := by omega
        rw [h0, Nat.mul_zero]
        have hlt : r ^ k * kept ω ≤ r ^ k * hits ω := Nat.mul_le_mul_left _ (by omega)
        omega
    have hsumI : sumInt Omega (fun ω => ((r ^ k * kept ω : Nat) : Int) - ((r ^ k * hits ω : Nat) : Int)) ≤
        sumInt Omega (fun ω => ((r ^ k * (kept ω - hits ω) : Nat) : Int)) :=
      sumInt_le_sumInt (fun ω _ => hpt ω)
    rw [sumInt_sub, sumInt_natCast, sumInt_natCast, sumInt_natCast] at hsumI
    have hlhs1 : sumNat Omega (fun ω => r ^ k * kept ω) = Omega * (q * r ^ (k - 1) * A_sz) := by
      rw [sumNat_mul_left]
      calc
        r ^ k * sumNat Omega kept = r ^ (k - 1) * (r * sumNat Omega kept) := by rw [hrk]; ac_rfl
        _ = r ^ (k - 1) * (Omega * (q * A_sz)) := by rw [hkept]
        _ = Omega * (q * r ^ (k - 1) * A_sz) := by ac_rfl
    have hlhs2 : sumNat Omega (fun ω => r ^ k * hits ω) = Omega * (q ^ k * T) := by
      rw [sumNat_mul_left, hhits]
    rw [hlhs1, hlhs2] at hsumI
    have hnat : Omega * (q * r ^ (k - 1) * A_sz) ≤
        sumNat Omega (fun ω => r ^ k * (kept ω - hits ω)) + Omega * (q ^ k * T) := by omega
    rw [sumNat_add, sumNat_const]
    exact hnat
  obtain ⟨ω, hω, hge⟩ := nat_pigeonhole_exists_ge hOm
    (fun ω => r ^ k * (kept ω - hits ω) + q ^ k * T) hbound_sum
  exact ⟨ω, hω, Nat.le_of_mul_le_mul_left hge hOm⟩

/-- **Theorem 1.9 (`alteration_gate_k3_sharp_cube_bound`):**
Sharp integer-cleared `k = 3` optimization of the alteration inequality:
If `0 < D`, `0 < τ`, `δ ≤ 3 * D * τ`, and EVERY rational sampling rate `q / r ∈ [0, 1]`
satisfies `q * r^2 * δ ≤ r^3 * β + q^3 * D * τ`, then `4 * δ^3 ≤ 27 * D * τ * β^2`!
Proved purely in `Nat`/`Int` via `Nat.sqrt` approximation and an exact cubic
discriminant identity (zero reals, zero Mathlib, zero `Classical.choice`). -/
theorem alteration_gate_k3_sharp_cube_bound {D τ β δ : Nat}
    (hD : 0 < D) (hτ : 0 < τ) (hreg : δ ≤ 3 * D * τ)
    (halt : ∀ q r, 0 < r → q ≤ r → q * r ^ 2 * δ ≤ r ^ 3 * β + q ^ 3 * (D * τ)) :
    4 * δ ^ 3 ≤ 27 * D * τ * β ^ 2 := by
  by_cases hle : 4 * δ ^ 3 ≤ 27 * D * τ * β ^ 2
  · exact hle
  · exfalso
    let K := D * τ
    have hK : 0 < K := Nat.mul_pos hD hτ
    have hgap : 27 * K * β ^ 2 + 1 ≤ 4 * δ ^ 3 := by
      have : 27 * D * τ * β ^ 2 = 27 * K * β ^ 2 := by dsimp only [K]; ac_rfl
      omega
    have hδ_pos : 0 < δ := by
      by_cases hd0 : δ = 0
      · subst hd0; simp at hgap
      · omega
    let r := 200 * (3 * K + 1) ^ 2 * (δ + 1) + 10
    have hr_pos : 0 < r := by omega
    let q := Nat.sqrt (r ^ 2 * δ / (3 * K))
    have hq_sq_le : q * q ≤ r ^ 2 * δ / (3 * K) := Nat.sqrt_le (r ^ 2 * δ / (3 * K))
    have hq_sq_gt : r ^ 2 * δ / (3 * K) < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
    have hq_le_r : q ≤ r := by
      have h1 : q * q ≤ r * r := by
        have hdiv : r ^ 2 * δ / (3 * K) ≤ r ^ 2 := by
          apply Nat.div_le_of_le_mul
          have hregK : δ ≤ 3 * K := by dsimp only [K]; rw [← Nat.mul_assoc]; exact hreg
          have hmul : r ^ 2 * δ ≤ r ^ 2 * (3 * K) := Nat.mul_le_mul_left _ hregK
          have hcomm : 3 * K * r ^ 2 = r ^ 2 * (3 * K) := Nat.mul_comm _ _
          omega
        have hr2 : r ^ 2 = r * r := by simp [Nat.pow_succ]
        omega
      by_cases hgt : r < q
      · have : r * r < q * q := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
      · omega
    have h3Kq2_le : 3 * K * q ^ 2 ≤ r ^ 2 * δ := by
      have hq2 : q ^ 2 = q * q := by simp [Nat.pow_succ]
      rw [hq2]
      have hmul := Nat.mul_le_mul_left (3 * K) hq_sq_le
      have hdm : 3 * K * (r ^ 2 * δ / (3 * K)) ≤ r ^ 2 * δ := Nat.mul_div_le _ _
      exact Nat.le_trans hmul hdm
    have herr_le : r ^ 2 * δ - 3 * K * q ^ 2 ≤ 3 * K * (2 * r + 2) := by
      have hgt1 : r ^ 2 * δ < 3 * K * ((q + 1) * (q + 1)) := by
        have h1 : r ^ 2 * δ / (3 * K) + 1 ≤ (q + 1) * (q + 1) := hq_sq_gt
        have h2 : r ^ 2 * δ < 3 * K * (r ^ 2 * δ / (3 * K) + 1) := by
          have hdm := Nat.div_add_mod (r ^ 2 * δ) (3 * K)
          have hmlt := Nat.mod_lt (r ^ 2 * δ) (by omega : 0 < 3 * K)
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left (3 * K) h1)
      have hq2 : q ^ 2 = q * q := by simp [Nat.pow_succ]
      have hexp : (q + 1) * (q + 1) = q * q + (2 * q + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [hexp, Nat.mul_add] at hgt1
      have h2q : 2 * q + 1 ≤ 2 * r + 2 := by omega
      have hmul2 : 3 * K * (2 * q + 1) ≤ 3 * K * (2 * r + 2) := Nat.mul_le_mul_left _ h2q
      rw [hq2]
      omega
    have halt_qr := halt q r hr_pos hq_le_r
    have hdiff_le : q * r ^ 2 * δ - q ^ 3 * K ≤ r ^ 3 * β := by
      have : q ^ 3 * K = q ^ 3 * (D * τ) := rfl
      omega
    have hq3_le : q ^ 3 * K ≤ q * r ^ 2 * δ := by
      have h1 : q * (3 * K * q ^ 2) ≤ q * (r ^ 2 * δ) := Nat.mul_le_mul_left q h3Kq2_le
      have h2 : q ^ 3 * K ≤ q * (3 * K * q ^ 2) := by
        have hq3 : q ^ 3 = q * q ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3 : q * (3 * K * q ^ 2) = 3 * (q ^ 3 * K) := by rw [hq3]; ac_rfl
        omega
      have h3 : q * (r ^ 2 * δ) = q * r ^ 2 * δ := by ac_rfl
      omega
    -- Exact algebraic identity: `4*A^3 - 27*B*(qI*(A - qI^2*B))^2 = (A - 3*qI^2*B)^2 * (4*A - 3*qI^2*B)`.
    have hcubic : ∀ (A B : Int) (qI : Int),
        4 * A ^ 3 - 27 * B * (qI * (A - qI ^ 2 * B)) ^ 2 =
        (A - 3 * qI ^ 2 * B) ^ 2 * (4 * A - 3 * qI ^ 2 * B) := by
      intro A B qI
      let X := qI ^ 2 * B
      have hX : 27 * B * (qI * (A - X)) ^ 2 = 27 * X * (A - X) ^ 2 := by
        have h1 : (qI * (A - X)) ^ 2 = qI ^ 2 * (A - X) ^ 2 := Int.mul_pow
        rw [h1]
        show 27 * B * (qI ^ 2 * (A - X) ^ 2) = 27 * (qI ^ 2 * B) * (A - X) ^ 2
        ac_rfl
      have h3X : 3 * qI ^ 2 * B = 3 * X := by dsimp only [X]; ac_rfl
      rw [h3X]
      change 4 * A ^ 3 - 27 * B * (qI * (A - X)) ^ 2 = (A - 3 * X) ^ 2 * (4 * A - 3 * X)
      rw [hX]
      have hA3 : A ^ 3 = A * A * A := by simp [Int.pow_succ]
      have hsq1 : (A - X) ^ 2 = A * A - 2 * (A * X) + X * X := by
        rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm X A]; omega
      have hsq2 : (A - 3 * X) ^ 2 = A * A - 6 * (A * X) + 9 * (X * X) := by
        rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have p1 : A * (3 * X) = 3 * (A * X) := by ac_rfl
        have p2 : 3 * X * A = 3 * (A * X) := by ac_rfl
        have p3 : 3 * X * (3 * X) = 9 * (X * X) := by
          have : 3 * X * (3 * X) = (3 * 3) * (X * X) := by ac_rfl
          rw [this]; rfl
        rw [p1, p2, p3]; omega
      rw [hA3, hsq1, hsq2]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
      have t1 : 27 * X * (A * A) = 27 * (A * A * X) := by ac_rfl
      have t2 : 27 * X * (2 * (A * X)) = 54 * (A * (X * X)) := by
        have : 27 * X * (2 * (A * X)) = (27 * 2) * (A * (X * X)) := by ac_rfl
        rw [this]; rfl
      have t3 : 27 * X * (X * X) = 27 * (X * X * X) := by ac_rfl
      have t4 : A * A * (4 * A) = 4 * (A * A * A) := by ac_rfl
      have t5 : 6 * (A * X) * (4 * A) = 24 * (A * A * X) := by
        have : 6 * (A * X) * (4 * A) = (6 * 4) * (A * A * X) := by ac_rfl
        rw [this]; rfl
      have t6 : 9 * (X * X) * (4 * A) = 36 * (A * (X * X)) := by
        have : 9 * (X * X) * (4 * A) = (9 * 4) * (A * (X * X)) := by ac_rfl
        rw [this]; rfl
      have t7 : A * A * (3 * X) = 3 * (A * A * X) := by ac_rfl
      have t8 : 6 * (A * X) * (3 * X) = 18 * (A * (X * X)) := by
        have : 6 * (A * X) * (3 * X) = (6 * 3) * (A * (X * X)) := by ac_rfl
        rw [this]; rfl
      have t9 : 9 * (X * X) * (3 * X) = 27 * (X * X * X) := by
        have : 9 * (X * X) * (3 * X) = (9 * 3) * (X * X * X) := by ac_rfl
        rw [this]; rfl
      rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
      omega
    have hinst := hcubic ((r ^ 2 * δ : Nat) : Int) (K : Int) (q : Int)
    have hsq_le : (q * r ^ 2 * δ - q ^ 3 * K) ^ 2 ≤ (r ^ 3 * β) ^ 2 :=
      nat_pow_le_pow_left hdiff_le 2
    have h27_le : 27 * K * (q * r ^ 2 * δ - q ^ 3 * K) ^ 2 ≤ 27 * K * β ^ 2 * r ^ 6 := by
      have h1 := Nat.mul_le_mul_left (27 * K) hsq_le
      have h2 : 27 * K * (r ^ 3 * β) ^ 2 = 27 * K * β ^ 2 * r ^ 6 := by
        have hrb : (r ^ 3 * β) ^ 2 = r ^ 6 * β ^ 2 := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
        rw [hrb]; ac_rfl
      omega
    have hgap_r6 : r ^ 6 ≤ 4 * δ ^ 3 * r ^ 6 - 27 * K * (q * r ^ 2 * δ - q ^ 3 * K) ^ 2 := by
      have h1 : (27 * K * β ^ 2 + 1) * r ^ 6 ≤ 4 * δ ^ 3 * r ^ 6 :=
        Nat.mul_le_mul_right (r ^ 6) hgap
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hnat_id : 4 * δ ^ 3 * r ^ 6 - 27 * K * (q * r ^ 2 * δ - q ^ 3 * K) ^ 2 =
        (r ^ 2 * δ - 3 * K * q ^ 2) ^ 2 * (4 * (r ^ 2 * δ) - 3 * K * q ^ 2) := by
      have hc1 : 4 * ((r ^ 2 * δ : Nat) : Int) ^ 3 = ((4 * δ ^ 3 * r ^ 6 : Nat) : Int) := by
        rw [← Int.natCast_pow, Nat.mul_pow, ← Nat.pow_mul]
        have h23 : 2 * 3 = 6 := rfl
        rw [h23]
        have h4 : ((4 * δ ^ 3 * r ^ 6 : Nat) : Int) = 4 * ((δ ^ 3 : Nat) : Int) * ((r ^ 6 : Nat) : Int) := by
          simp only [Int.natCast_mul]; rfl
        rw [h4, Int.natCast_mul]
        ac_rfl
      have hc2 : (q : Int) * (((r ^ 2 * δ : Nat) : Int) - (q : Int) ^ 2 * (K : Int)) =
          ((q * r ^ 2 * δ - q ^ 3 * K : Nat) : Int) := by
        have hsub : ((q * r ^ 2 * δ - q ^ 3 * K : Nat) : Int) =
            ((q * r ^ 2 * δ : Nat) : Int) - ((q ^ 3 * K : Nat) : Int) := by omega
        rw [hsub, Int.mul_sub]
        have hp1 : (q : Int) * ((r ^ 2 * δ : Nat) : Int) = ((q * r ^ 2 * δ : Nat) : Int) := by
          simp [Int.natCast_mul]; ac_rfl
        have hp2 : (q : Int) * ((q : Int) ^ 2 * (K : Int)) = ((q ^ 3 * K : Nat) : Int) := by
          have hq3 : q ^ 3 = q * q ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hq3]; simp [Int.natCast_mul, Int.natCast_pow]; ac_rfl
        rw [hp1, hp2]
      have hc3 : ((r ^ 2 * δ : Nat) : Int) - 3 * (q : Int) ^ 2 * (K : Int) =
          ((r ^ 2 * δ - 3 * K * q ^ 2 : Nat) : Int) := by
        have hsub : ((r ^ 2 * δ - 3 * K * q ^ 2 : Nat) : Int) =
            ((r ^ 2 * δ : Nat) : Int) - ((3 * K * q ^ 2 : Nat) : Int) := by omega
        rw [hsub]; congr 1; simp [Int.natCast_mul, Int.natCast_pow]; ac_rfl
      have hc4 : 4 * ((r ^ 2 * δ : Nat) : Int) - 3 * (q : Int) ^ 2 * (K : Int) =
          ((4 * (r ^ 2 * δ) - 3 * K * q ^ 2 : Nat) : Int) := by
        have hsub : ((4 * (r ^ 2 * δ) - 3 * K * q ^ 2 : Nat) : Int) =
            ((4 * (r ^ 2 * δ) : Nat) : Int) - ((3 * K * q ^ 2 : Nat) : Int) := by omega
        rw [hsub]
        have p1 : ((4 * (r ^ 2 * δ) : Nat) : Int) = 4 * ((r ^ 2 * δ : Nat) : Int) := by
          simp only [Int.natCast_mul]; rfl
        have p2 : ((3 * K * q ^ 2 : Nat) : Int) = 3 * (q : Int) ^ 2 * (K : Int) := by
          simp only [Int.natCast_mul, Int.natCast_pow]; ac_rfl
        rw [p1, p2]
      rw [hc1, hc2, hc3, hc4] at hinst
      have hc5 : 27 * (K : Int) * ((q * r ^ 2 * δ - q ^ 3 * K : Nat) : Int) ^ 2 =
          ((27 * K * (q * r ^ 2 * δ - q ^ 3 * K) ^ 2 : Nat) : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      have hc6 : ((r ^ 2 * δ - 3 * K * q ^ 2 : Nat) : Int) ^ 2 *
          ((4 * (r ^ 2 * δ) - 3 * K * q ^ 2 : Nat) : Int) =
          (((r ^ 2 * δ - 3 * K * q ^ 2) ^ 2 * (4 * (r ^ 2 * δ) - 3 * K * q ^ 2) : Nat) : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      rw [hc5, hc6] at hinst
      omega
    have hfactor1 : (r ^ 2 * δ - 3 * K * q ^ 2) ^ 2 ≤ (3 * K * (3 * r)) ^ 2 := by
      have : 3 * K * (2 * r + 2) ≤ 3 * K * (3 * r) := Nat.mul_le_mul_left _ (by omega)
      exact nat_pow_le_pow_left (Nat.le_trans herr_le this) 2
    have hfactor2 : 4 * (r ^ 2 * δ) - 3 * K * q ^ 2 ≤ 5 * δ * r ^ 2 := by
      have h41 : 4 * (r ^ 2 * δ) ≤ 5 * δ * r ^ 2 := by
        have h1 : 4 * (r ^ 2 * δ) + r ^ 2 * δ = 5 * (r ^ 2 * δ) := by omega
        have h2 : 5 * (r ^ 2 * δ) = 5 * δ * r ^ 2 := by ac_rfl
        omega
      omega
    have hrhs_le : (r ^ 2 * δ - 3 * K * q ^ 2) ^ 2 * (4 * (r ^ 2 * δ) - 3 * K * q ^ 2) ≤
        45 * (3 * K) ^ 2 * δ * r ^ 4 := by
      have hprod := Nat.mul_le_mul hfactor1 hfactor2
      have hsimp : (3 * K * (3 * r)) ^ 2 * (5 * δ * r ^ 2) = 45 * (3 * K) ^ 2 * δ * r ^ 4 := by
        have h1 : (3 * K * (3 * r)) ^ 2 = (3 * K) ^ 2 * (9 * r ^ 2) := by
          rw [Nat.mul_pow (3 * K) (3 * r) 2, Nat.mul_pow 3 r 2]
        have h2 : r ^ 2 * r ^ 2 = r ^ 4 := by rw [← Nat.pow_add]
        rw [h1]
        calc
          (3 * K) ^ 2 * (9 * r ^ 2) * (5 * δ * r ^ 2)
            = (9 * 5) * (3 * K) ^ 2 * δ * (r ^ 2 * r ^ 2) := by ac_rfl
          _ = 45 * (3 * K) ^ 2 * δ * r ^ 4 := by rw [h2]
      omega
    have hr4_lt : 45 * (3 * K) ^ 2 * δ * r ^ 4 < r ^ 6 := by
      have hr6 : r ^ 6 = r ^ 2 * r ^ 4 := by rw [← Nat.pow_add]
      rw [hr6]
      have hcoeff_lt : 45 * (3 * K) ^ 2 * δ < r ^ 2 := by
        have h1 : 45 * (3 * K) ^ 2 * δ < r := by
          have hle1 : (3 * K) ^ 2 ≤ (3 * K + 1) ^ 2 := nat_pow_le_pow_left (by omega) 2
          have hle2 : 45 * (3 * K) ^ 2 * δ ≤ 45 * (3 * K + 1) ^ 2 * (δ + 1) := by
            have ha := Nat.mul_le_mul_left 45 hle1
            exact Nat.mul_le_mul ha (by omega)
          have hr_def : r = 200 * (3 * K + 1) ^ 2 * (δ + 1) + 10 := rfl
          have h45 : 45 * (3 * K + 1) ^ 2 * (δ + 1) ≤ 200 * (3 * K + 1) ^ 2 * (δ + 1) := by
            have := Nat.mul_le_mul_right ((3 * K + 1) ^ 2 * (δ + 1)) (by omega : 45 ≤ 200)
            simpa [Nat.mul_assoc] using this
          omega
        have hr_le_r2 : r ≤ r ^ 2 := by
          have hr2 : r ^ 2 = r * r := by simp [Nat.pow_succ]
          rw [hr2]
          exact Nat.le_mul_of_pos_right r hr_pos
        omega
      exact Nat.mul_lt_mul_of_pos_right hcoeff_lt (nat_pow_pos hr_pos 4)
    rw [hnat_id] at hgap_r6
    omega

/-! ### General Pure-Kernel Bellman–Ford Potential Dual Engine -/

/-- Encode the `L`-bit window `[t, t + L - 1]` of `w` with LSB = newest bit `w (t + L - 1)`. -/
def encodeWindow : Nat → (Nat → Bool) → Nat → Nat
  | 0, _, _ => 0
  | len + 1, w, t => encodeWindow len w t * 2 + (if w (t + len) then 1 else 0)

theorem encodeWindow_lt (L : Nat) (w : Nat → Bool) (t : Nat) :
    encodeWindow L w t < 2 ^ L := by
  induction L with
  | zero => simp [encodeWindow]
  | succ m ih =>
    simp only [encodeWindow, Nat.pow_succ]
    cases w (t + m) <;> simp <;> omega

/-- Bit `r` (0 = newest) of `encodeWindow L w t` equals `w (t + L - 1 - r)`. -/
theorem encodeWindow_testBit (L : Nat) (w : Nat → Bool) (t r : Nat) (hr : r < L) :
    ((encodeWindow L w t / 2 ^ r) % 2 == 1) = w (t + (L - 1 - r)) := by
  induction L generalizing r with
  | zero => omega
  | succ m ih =>
    simp only [encodeWindow]
    cases r with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
      have hidx : m + 1 - 1 = m := by omega
      rw [hidx]
      cases hwm : w (t + m) <;> simp [Nat.mul_comm]
    | succ r' =>
      have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv2 : (encodeWindow m w t * 2 + (if w (t + m) then 1 else 0)) / 2 =
          encodeWindow m w t := by
        cases w (t + m) <;> simp <;> omega
      rw [hdiv2]
      have hsub : m + 1 - 1 - (r' + 1) = m - 1 - r' := by omega
      rw [hsub]
      exact ih r' (by omega)

/-- Exact De Bruijn shift transition for `encodeWindow`. -/
theorem encodeWindow_succ (L : Nat) (w : Nat → Bool) (t : Nat) :
    encodeWindow L w (t + 1) =
    (encodeWindow L w t * 2 + (if w (t + L) then 1 else 0)) % 2 ^ L := by
  induction L with
  | zero => simp [encodeWindow, Nat.mod_one]
  | succ m ih =>
    simp only [encodeWindow]
    have harg : t + 1 + m = t + (m + 1) := by omega
    rw [harg, ih]
    let X := encodeWindow m w t * 2 + (if w (t + m) then 1 else 0)
    let b1 := if w (t + (m + 1)) then 1 else 0
    have hb1 : b1 < 2 := by dsimp only [b1]; cases w (t + (m + 1)) <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    rw [hpow]
    have hdm : 2 ^ m * (X / 2 ^ m) + X % 2 ^ m = X := Nat.div_add_mod X (2 ^ m)
    have hlt : (X % 2 ^ m) * 2 + b1 < 2 ^ m * 2 := by
      have hm : X % 2 ^ m < 2 ^ m := Nat.mod_lt X (nat_pow_pos (by omega) m)
      omega
    have hX2 : X * 2 + b1 = ((X % 2 ^ m) * 2 + b1) + (X / 2 ^ m) * (2 ^ m * 2) := by
      have : X * 2 = (2 ^ m * (X / 2 ^ m) + X % 2 ^ m) * 2 := by rw [hdm]
      rw [this, Nat.add_mul]
      have hacc : 2 ^ m * (X / 2 ^ m) * 2 = (X / 2 ^ m) * (2 ^ m * 2) := by ac_rfl
      omega
    rw [hX2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Periodicity of `encodeWindow` for a `P`-periodic word. -/
theorem encodeWindow_periodic (L P : Nat) (w : Nat → Bool)
    (hper : ∀ t, w (t + P) = w t) (t : Nat) :
    encodeWindow L w (t + P) = encodeWindow L w t := by
  induction L with
  | zero => rfl
  | succ m ih =>
    simp only [encodeWindow, ih]
    have harg : t + P + m = t + m + P := by omega
    rw [harg, hper (t + m)]

/-- Computable check that appending bit `1` to De Bruijn state `s` (LSB = newest)
does not complete a `k`-AP of step `1 ≤ d ≤ D`. -/
def okAppendOne (k D s : Nat) : Bool :=
  (List.range D).all fun d0 =>
    let d := d0 + 1
    (List.range (k - 1)).any fun j0 =>
      let j := j0 + 1
      ((s / 2 ^ (j * d - 1)) % 2 == 0)

/-- Computable check that an `L`-bit De Bruijn state `s` contains no internal `k`-AP of step `1 ≤ d ≤ D`. -/
def stateValid (k D L s : Nat) : Bool :=
  (List.range L).all fun start =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      if start + (k - 1) * d < L then
        (List.range k).any fun j =>
          ((s / 2 ^ (start + j * d)) % 2 == 0)
      else true

/-- Computable Bellman–Ford potential certificate verifier over all `2^L` states
using structurally recursive `allPow2` (depth `L`, instant `decide` even for `256` states!). -/
def bfDualValid (k D L P_num Q : Nat) (psi : Nat → Nat) : Bool :=
  let nStates := 2 ^ L
  allPow2 L 0 fun s =>
    if stateValid k D L s then
      let s0 := (s * 2) % nStates
      let ok0 := decide (psi s0 ≤ P_num + psi s)
      let ok1 :=
        if okAppendOne k D s then
          let s1 := (s * 2 + 1) % nStates
          if stateValid k D L s1 then decide (Q + psi s1 ≤ P_num + psi s) else true
        else true
      ok0 && ok1
    else true

/-- Soundness of `stateValid`: every length-`L` window of a `D`-safe word passes `stateValid`. -/
theorem stateValid_of_dsafe {k D P L : Nat} {w : Nat → Bool}
    (hw : DSafePeriodic k D P w) (t : Nat) :
    stateValid k D L (encodeWindow L w t) = true := by
  unfold stateValid
  rw [List.all_eq_true]
  intro start hstart
  rw [List.mem_range] at hstart
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  dsimp only
  split
  · rename_i hlt
    rw [List.any_eq_true]
    let d := d0 + 1
    let a := t + (L - 1 - (start + (k - 1) * d))
    obtain ⟨j, hjk, hwf⟩ := hw.2.2 a d (by omega) (by omega)
    let j' := k - 1 - j
    have hj'_mem : j' ∈ List.range k := List.mem_range.mpr (by omega)
    refine ⟨j', hj'_mem, ?_⟩
    have hbit_lt : start + j' * d < L := by
      have h1 : j' * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      dsimp only [d] at h1 ⊢
      omega
    have htb := encodeWindow_testBit L w t (start + j' * d) hbit_lt
    have hidx : t + (L - 1 - (start + j' * d)) = a + j * d := by
      have h1 : j' * d + j * d = (k - 1) * d := by
        rw [← Nat.add_mul]; congr 1; omega
      dsimp only [a, d] at h1 ⊢
      omega
    rw [hidx, hwf] at htb
    have hmod2 : (encodeWindow L w t / 2 ^ (start + j' * d)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h0 : (encodeWindow L w t / 2 ^ (start + j' * d)) % 2 = 0 := by
      revert htb hmod2
      cases (encodeWindow L w t / 2 ^ (start + j' * d)) % 2 with
      | zero => intros; rfl
      | succ n =>
        cases n with
        | zero => intro h _; exact absurd h (by decide)
        | succ _ => intro _ hlt2; omega
    show ((encodeWindow L w t / 2 ^ (start + j' * d)) % 2 == 0) = true
    rw [h0]; rfl
  · rfl

/-- Soundness of `okAppendOne`: if `w (t + L) = true` in a `D`-safe word with `L = (k - 1) * D`,
then `okAppendOne k D (encodeWindow L w t) = true`. -/
theorem okAppendOne_of_dsafe {k D P : Nat} {w : Nat → Bool}
    (hk : 2 ≤ k) (hw : DSafePeriodic k D P w) (t : Nat)
    (hnext : w (t + (k - 1) * D) = true) :
    okAppendOne k D (encodeWindow ((k - 1) * D) w t) = true := by
  let L := (k - 1) * D
  unfold okAppendOne
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [List.any_eq_true]
  let d := d0 + 1
  have hkd_le : (k - 1) * d ≤ L := Nat.mul_le_mul_left (k - 1) (by omega)
  let a := t + (L - (k - 1) * d)
  obtain ⟨j, hjk, hwf⟩ := hw.2.2 a d (by omega) (by omega)
  have hj_lt : j < k - 1 := by
    by_cases hje : j = k - 1
    · rw [hje] at hwf
      have htop : a + (k - 1) * d = t + L := by dsimp only [a]; omega
      rw [htop, hnext] at hwf
      exact absurd hwf (by decide)
    · omega
  let j0 := k - 2 - j
  have hj0_mem : j0 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
  refine ⟨j0, hj0_mem, ?_⟩
  let r := (j0 + 1) * d - 1
  have hr_lt : r < L := by
    have h1 : (j0 + 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : 1 ≤ (j0 + 1) * d := Nat.mul_pos (by omega) (by omega)
    omega
  have htb := encodeWindow_testBit L w t r hr_lt
  have hidx : t + (L - 1 - r) = a + j * d := by
    have h1 : (j0 + 1) * d + j * d = (k - 1) * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : 1 ≤ (j0 + 1) * d := Nat.mul_pos (by omega) (by omega)
    dsimp only [a, r]
    omega
  rw [hidx, hwf] at htb
  have hmod2 : (encodeWindow L w t / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h0 : (encodeWindow L w t / 2 ^ r) % 2 = 0 := by
    revert htb hmod2
    cases (encodeWindow L w t / 2 ^ r) % 2 with
    | zero => intros; rfl
    | succ n =>
      cases n with
      | zero => intro h _; exact absurd h (by decide)
      | succ _ => intro _ hlt2; omega
  show ((encodeWindow L w t / 2 ^ r) % 2 == 0) = true
  rw [h0]; rfl

/-- **Theorem 1.10 (`bellman_ford_potential_sound`):**
Master pure-kernel Bellman–Ford dual soundness theorem:
If `bfDualValid k D ((k - 1) * D) P_num Q psi = true`, then EVERY `D`-safe
`P`-periodic word `w` satisfies `Q * weightSum P w ≤ P_num * P`! -/
theorem bellman_ford_potential_sound {k D P_num Q : Nat} (hk : 2 ≤ k)
    (psi : Nat → Nat)
    (hcert : bfDualValid k D ((k - 1) * D) P_num Q psi = true) :
    ∀ P w, DSafePeriodic k D P w → Q * weightSum P w ≤ P_num * P := by
  intro P w hw
  let L := (k - 1) * D
  let st : Nat → Nat := fun t => encodeWindow L w t
  have hstepI : ∀ t,
      (Q : Int) * (if w (t + L) then (1 : Int) else 0) + (psi (st (t + 1)) : Int) - (psi (st t) : Int) ≤
      (P_num : Int) := by
    intro t
    have hst_lt : st t < 2 ^ L := encodeWindow_lt L w t
    have hst_val : stateValid k D L (st t) = true := stateValid_of_dsafe hw t
    have hst1_val : stateValid k D L (st (t + 1)) = true := stateValid_of_dsafe hw (t + 1)
    unfold bfDualValid at hcert
    have hrec := allPow2_sound L 0 _ hcert (st t) (Nat.zero_le _) (by omega)
    dsimp only at hrec
    have hst_val' : stateValid k D ((k - 1) * D) (st t) = true := hst_val
    rw [hst_val'] at hrec
    simp only [↓reduceIte, Bool.and_eq_true] at hrec
    have hsucc := encodeWindow_succ L w t
    cases hwn : w (t + L) with
    | false =>
      have hs0 : st (t + 1) = (st t * 2) % 2 ^ L := by
        show encodeWindow L w (t + 1) = _
        rw [hsucc, hwn]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rfl
      have h0 := of_decide_eq_true hrec.1
      have hs0' : (st t * 2) % 2 ^ ((k - 1) * D) = st (t + 1) := hs0.symm
      rw [hs0'] at h0
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      omega
    | true =>
      have hs1 : st (t + 1) = (st t * 2 + 1) % 2 ^ L := by
        show encodeWindow L w (t + 1) = _
        rw [hsucc, hwn]
        simp only [↓reduceIte]
        rfl
      have hok1 : okAppendOne k D (st t) = true := okAppendOne_of_dsafe hk hw t hwn
      have h1_raw := hrec.2
      rw [hok1] at h1_raw
      simp only [↓reduceIte] at h1_raw
      have hs1' : (st t * 2 + 1) % 2 ^ ((k - 1) * D) = st (t + 1) := hs1.symm
      have hst1_val' : stateValid k D ((k - 1) * D) (st (t + 1)) = true := hst1_val
      rw [hs1', hst1_val'] at h1_raw
      simp only [↓reduceIte] at h1_raw
      have h1 := of_decide_eq_true h1_raw
      simp only [↓reduceIte, Int.mul_one]
      omega
  have hsumI : sumInt P (fun t =>
      (Q : Int) * (if w (t + L) then (1 : Int) else 0) + ((psi (st (t + 1)) : Int) - (psi (st t) : Int))) ≤
      sumInt P (fun _ => (P_num : Int)) := by
    apply sumInt_le_sumInt
    intro t _
    have := hstepI t
    omega
  rw [sumInt_add, sumInt_telescope P (fun t => (psi (st t) : Int)), sumInt_const] at hsumI
  have hstP : st P = st 0 := by
    dsimp only [st]
    rw [← Nat.zero_add P]
    exact encodeWindow_periodic L P w hw.2.1 0
  rw [hstP, Int.sub_self, Int.add_zero] at hsumI
  rw [sumInt_mul_left] at hsumI
  have hshift_w : sumInt P (fun t => if w (t + L) then (1 : Int) else 0) = (weightSum P w : Int) := by
    have hsp := sumInt_shift_periodic (P := P) (fun t => if w t then (1 : Int) else 0)
      (fun t => by rw [hw.2.1 t]) L
    rw [hsp]
    unfold weightSum
    have hc : sumInt P (fun t => if w t then (1 : Int) else 0) =
        sumInt P (fun t => ((if w t then 1 else 0 : Nat) : Int)) :=
      sumInt_congr (fun t _ => by cases w t <;> rfl)
    rw [hc, sumInt_natCast]
  rw [hshift_w] at hsumI
  have hcast1 : (Q : Int) * (weightSum P w : Int) = ((Q * weightSum P w : Nat) : Int) := by
    simp [Int.natCast_mul]
  have hcast2 : (P : Int) * (P_num : Int) = ((P_num * P : Nat) : Int) := by
    simp [Int.natCast_mul, Int.mul_comm]
  rw [hcast1, hcast2] at hsumI
  exact Int.ofNat_le.mp hsumI

/-- Helper to check periodicity and `D`-safety of an explicit periodic boolean list `pat` via `decide`. -/
def periodicFromList (pat : Array Bool) (t : Nat) : Bool :=
  pat.getD (t % pat.size) false

def witnessDSafeCheck (k D : Nat) (pat : Array Bool) : Bool :=
  (0 < pat.size) &&
  (List.range pat.size).all fun t =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      (List.range k).any fun j =>
        !(periodicFromList pat (t + j * d))

theorem witnessDSafe_sound {k D : Nat} {pat : Array Bool}
    (hchk : witnessDSafeCheck k D pat = true) :
    DSafePeriodic k D pat.size (periodicFromList pat) := by
  unfold witnessDSafeCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
             List.any_eq_true, Bool.not_eq_true'] at hchk
  refine ⟨hchk.1, ?_, ?_⟩
  · intro t
    simp only [periodicFromList, Nat.add_mod_right]
  · intro t d hd1 hdD
    have ht_lt : t % pat.size < pat.size := Nat.mod_lt t hchk.1
    obtain ⟨j, hjk, hjf⟩ := hchk.2 (t % pat.size) ht_lt (d - 1) (by omega)
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hd_eq] at hjf
    refine ⟨j, hjk, ?_⟩
    have hmod : (t + j * d) % pat.size = (t % pat.size + j * d) % pat.size := by
      conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [periodicFromList, hmod]
    exact hjf

/-! ### Exact Pure-Kernel Crown Dual Closures (`β_3(3)`, `β_3(4..8)`, `β_4(2..3)`) -/

def psi_k3_D3 : Array Nat :=
  #[3, 2, 3, 1, 3, 2, 2, 0, 3, 2, 3, 1, 3, 1, 0, 0,
    3, 2, 3, 1, 3, 0, 2, 0, 3, 2, 2, 0, 0, 0, 0, 0,
    3, 2, 3, 1, 3, 2, 2, 0, 3, 2, 0, 0, 2, 1, 0, 0,
    3, 2, 3, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def pat_k3_D3 : Array Bool := #[true, true, false, false, false, true, true, false]

theorem bf_cert_k3_D3 : bfDualValid 3 3 6 1 2 (fun s => psi_k3_D3.getD s 0) = true := by
  decide

theorem witness_cert_k3_D3 : witnessDSafeCheck 3 3 pat_k3_D3 = true := by
  decide

/-- **Theorem 1.11 (`beta3_D3_exact_half`):**
Exact closure `β_3(3) = 1/2` (choice-free pure kernel proof):
Every `3`-safe periodic binary word has `2 * W ≤ P`, attained by period-8 `11000110` (`W = 4, P = 8`). -/
theorem beta3_D3_exact_half :
    (∀ P w, DSafePeriodic 3 3 P w → 2 * weightSum P w ≤ P) ∧
    (∃ w, DSafePeriodic 3 3 8 w ∧ weightSum 8 w = 4) := by
  refine ⟨fun P w hw => by
    have h := bellman_ford_potential_sound (k := 3) (D := 3) (P_num := 1) (Q := 2)
      (by omega) (fun s => psi_k3_D3.getD s 0) bf_cert_k3_D3 P w hw
    simpa [Nat.one_mul] using h, ?_⟩
  refine ⟨periodicFromList pat_k3_D3, witnessDSafe_sound witness_cert_k3_D3, by decide⟩

/-- 16×16 two-level table for `psi_k3_D4` (O(16) kernel lookup depth, zero `maxRecDepth` override). -/
def psi_k3_D4_rows : Array (Array Nat) :=
  #[#[16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 14, 5, 14, 5, 0, 0],
    #[16, 11, 15, 6, 16, 0, 9, 0, 16, 9, 9, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 0, 0, 13, 4, 0, 0],
    #[16, 11, 13, 4, 13, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 10, 10, 0, 16, 0, 14, 0, 14, 0, 0, 0],
    #[16, 11, 15, 6, 0, 0, 0, 0, 16, 0, 8, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 8, 8, 0, 16, 0, 0, 0, 8, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 14, 5, 14, 5, 0, 0],
    #[16, 11, 0, 0, 16, 0, 0, 0, 16, 9, 0, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[16, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[16, 11, 15, 6, 16, 10, 10, 0, 16, 0, 12, 0, 12, 0, 0, 0],
    #[16, 11, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def psi_k3_D4_at (s : Nat) : Nat :=
  (psi_k3_D4_rows.getD (s / 16) #[]).getD (s % 16) 0

/-- 9-periodic ternary Cantor word `{3, 4, 6, 7} mod 9` (`000110110`), `D`-safe up to `D = 8`! -/
def pat_k3_cantor9 : Array Bool := #[false, false, false, true, true, false, true, true, false]

/-- Per-state Bellman–Ford check for `(k = 3, D = 4, L = 8, P_num = 4, Q = 9)`. -/
def bfStep_k3_D4 (s : Nat) : Bool :=
  if stateValid 3 4 8 s then
    let s0 := (s * 2) % 256
    let ok0 := decide (psi_k3_D4_at s0 ≤ 4 + psi_k3_D4_at s)
    let ok1 :=
      if okAppendOne 3 4 s then
        let s1 := (s * 2 + 1) % 256
        if stateValid 3 4 8 s1 then decide (9 + psi_k3_D4_at s1 ≤ 4 + psi_k3_D4_at s) else true
      else true
    ok0 && ok1
  else true

theorem bf_cert_k3_D4_q0 : allPow2 6 0 bfStep_k3_D4 = true := by decide
theorem bf_cert_k3_D4_q1 : allPow2 6 64 bfStep_k3_D4 = true := by decide
theorem bf_cert_k3_D4_q2 : allPow2 6 128 bfStep_k3_D4 = true := by decide
theorem bf_cert_k3_D4_q3 : allPow2 6 192 bfStep_k3_D4 = true := by decide

theorem bf_cert_k3_D4 : bfDualValid 3 4 8 4 9 psi_k3_D4_at = true := by
  change ((allPow2 6 0 bfStep_k3_D4 && allPow2 6 64 bfStep_k3_D4) &&
          (allPow2 6 128 bfStep_k3_D4 && allPow2 6 192 bfStep_k3_D4)) = true
  rw [bf_cert_k3_D4_q0, bf_cert_k3_D4_q1, bf_cert_k3_D4_q2, bf_cert_k3_D4_q3]
  rfl

theorem witness_cert_k3_D8 : witnessDSafeCheck 3 8 pat_k3_cantor9 = true := by
  decide

/-- **Theorem 1.12 (`beta3_D4_to_D8_exact_four_ninths` — Five-Step Exact Plateau):**
For EVERY `D ∈ {4, 5, 6, 7, 8}`, `β_3(D) = 4/9` EXACTLY!
Proved simultaneously across all five scales by ONE 256-state Bellman–Ford dual at `D = 4`
plus the `D = 8`-safe 9-periodic Cantor witness `000110110` and `D`-monotonicity! -/
theorem beta3_D4_to_D8_exact_four_ninths {D : Nat} (hD4 : 4 ≤ D) (hD8 : D ≤ 8) :
    (∀ P w, DSafePeriodic 3 D P w → 9 * weightSum P w ≤ 4 * P) ∧
    (∃ w, DSafePeriodic 3 D 9 w ∧ weightSum 9 w = 4) := by
  refine ⟨fun P w hw => ?_, ?_⟩
  · exact bellman_ford_potential_sound (k := 3) (D := 4) (P_num := 4) (Q := 9)
      (by omega) psi_k3_D4_at bf_cert_k3_D4 P w (dflow_monotone_D hD4 hw)
  · exact ⟨periodicFromList pat_k3_cantor9,
      dflow_monotone_D hD8 (witnessDSafe_sound witness_cert_k3_D8), by decide⟩

def psi_k4_D2 : Array Nat :=
  #[4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 2, 4, 3, 3, 0,
    4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 1, 4, 2, 0, 0,
    4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 2, 4, 2, 2, 0,
    4, 3, 4, 2, 4, 3, 3, 0, 4, 3, 4, 1, 0, 0, 0, 0]

def pat_k4_D3 : Array Bool :=
  #[true, true, true, false, false, true, true, true, false, true, true, false]

theorem bf_cert_k4_D2 : bfDualValid 4 2 6 2 3 (fun s => psi_k4_D2.getD s 0) = true := by
  decide

theorem witness_cert_k4_D3 : witnessDSafeCheck 4 3 pat_k4_D3 = true := by
  decide

/-- **Theorem 1.13 (`beta4_D2_and_D3_exact_two_thirds` — First Exact `k = 4` Plateau):**
For BOTH `D = 2` and `D = 3`, `β_4(D) = 2/3` EXACTLY!
Proved by ONE 64-state Bellman–Ford dual at `(k = 4, D = 2)` plus the `D = 3`-safe
12-periodic witness `111001110110` (`W = 8, P = 12`). -/
theorem beta4_D2_and_D3_exact_two_thirds {D : Nat} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    (∀ P w, DSafePeriodic 4 D P w → 3 * weightSum P w ≤ 2 * P) ∧
    (∃ w, DSafePeriodic 4 D 12 w ∧ weightSum 12 w = 8) := by
  refine ⟨fun P w hw => ?_, ?_⟩
  · exact bellman_ford_potential_sound (k := 4) (D := 2) (P_num := 2) (Q := 3)
      (by omega) (fun s => psi_k4_D2.getD s 0) bf_cert_k4_D2 P w (dflow_monotone_D hD2 hw)
  · exact ⟨periodicFromList pat_k4_D3,
      dflow_monotone_D hD3 (witnessDSafe_sound witness_cert_k4_D3), by decide⟩

end DFlow
end Wave9Crowns
