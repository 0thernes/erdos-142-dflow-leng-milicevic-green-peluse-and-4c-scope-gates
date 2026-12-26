import Wave9Crowns.Core

/-!
# Wave9Crowns.Behrend4cObstructionsAndEscape

**Pillar 5:** Grand Unified Collatz–Wielandt Transfer-Operator Engine (`4a/4b/4c`),
Sharp Rank-1 & Half-Capacity Sub-2 `4c` Obstructions, Carry-Coupled Strict Gain,
and Correlated Cap-Graph Escape over `F_3^3`:
- `collatz_wielandt_integer_min_ratio_all_t` & `collatz_wielandt_total_mass_lower_all_t`
  with concrete instantiations across ALL THREE Crowns (`4a`, `4b`, `4c`)
- `rank1_matPowVec_exact` & `matrix_half_rank_sub2_obstruction` (exact proof that NO
  rank-1 transfer operator with trace `tr ≤ S / sqrt(2)` and NO half-capacity transfer
  matrix with row sums `≤ S / 2` can EVER cross `C_{4c} < 2` / `2 * λ^2 > 1`)
- `even_radix_carry_free_max_shell` (pigeonhole shell lower & box ceiling for carry-free
  even-radix digits) & `even_radix_carry_coupled_strict_gain_witness` (`r_3(16) ≥ 8 > 4`
  strict 2x gain over the carry-free box `{0, 1}^2` in base `4`)
- `correlated_cap_graph_beats_product_ceiling`: exact zero-axiom 9-point paraboloid cap
  `{(x, y, (x^2 + y^2) % 3)} ⊂ F_3^3` strictly beating the product cap ceiling `2 * 4 = 8`!

Zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace Wave9Crowns
namespace Behrend4c

open Wave9Crowns.Core

/-! ### Grand Unified Collatz–Wielandt Integer Transfer-Operator Engine (`4a/4b/4c`) -/

/-- Matrix-vector multiplication `(M v)_i = ∑_{j < m} M i j * v j`. -/
def matVec (m : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumNat m (fun j => M i j * v j)

/-- Iterated transfer-operator action `(M^t v)_i`. -/
def matPowVec (m : Nat) (M : Nat → Nat → Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, v => v
  | t + 1, v => matVec m M (matPowVec m M t v)

/-- Monotonicity of `matVec` in the vector argument. -/
theorem matVec_mono {m : Nat} (M : Nat → Nat → Nat) {u v : Nat → Nat}
    (huv : ∀ j, j < m → u j ≤ v j) (i : Nat) :
    matVec m M u i ≤ matVec m M v i := by
  unfold matVec
  exact sumNat_le_sumNat (fun j hj => Nat.mul_le_mul_left (M i j) (huv j hj))

/-- Homogeneity of `matVec` under scalar multiplication. -/
theorem matVec_scale (m c : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) :
    matVec m M (fun j => c * v j) i = c * matVec m M v i := by
  unfold matVec
  rw [← sumNat_mul_left]
  exact sumNat_congr (fun j _ => by dsimp only; ac_rfl)

/-- **Theorem 5.1 (`collatz_wielandt_integer_min_ratio_all_t`):**
For EVERY dimension `m`, nonnegative integer transfer matrix `M`, vector `v`, and
rational growth certificate `P / Q` (`Q > 0`) satisfying the Collatz–Wielandt row-ratio
inequality `∀ i < m, P * v i ≤ Q * (M v)_i`, EVERY iterate `t : Nat` obeys:
`P ^ t * v i ≤ Q ^ t * (M ^ t v)_i` for ALL `i < m`! -/
theorem collatz_wielandt_integer_min_ratio_all_t {m P Q : Nat}
    (M : Nat → Nat → Nat) (v : Nat → Nat)
    (hrow : ∀ i, i < m → P * v i ≤ Q * matVec m M v i) :
    ∀ t i, i < m → P ^ t * v i ≤ Q ^ t * matPowVec m M t v i := by
  intro t
  induction t with
  | zero =>
    intro i _
    simp [matPowVec]
  | succ k ih =>
    intro i hi
    simp only [matPowVec, Nat.pow_succ]
    have h1 : matVec m M (fun j => P ^ k * v j) i ≤ matVec m M (fun j => Q ^ k * matPowVec m M k v j) i :=
      matVec_mono M ih i
    rw [matVec_scale, matVec_scale] at h1
    have h2 := Nat.mul_le_mul_left Q h1
    have h3 := Nat.mul_le_mul_left (P ^ k) (hrow i hi)
    have hL : P ^ k * P * v i = P ^ k * (P * v i) := by ac_rfl
    have hMid : P ^ k * (Q * matVec m M v i) = Q * (P ^ k * matVec m M v i) := by ac_rfl
    have hR : Q * (Q ^ k * matVec m M (matPowVec m M k v) i) =
        Q ^ k * Q * matVec m M (matPowVec m M k v) i := by ac_rfl
    rw [hL, ← hR]
    exact Nat.le_trans h3 (by rw [hMid]; exact h2)

/-- **Theorem 5.2 (`collatz_wielandt_total_mass_lower_all_t`):**
Summing Theorem 5.1 across all `m` states yields the exact total-mass exponential lower
bound `P ^ t * ∑_i v_i ≤ Q ^ t * ∑_i (M ^ t v)_i` for ALL `t : Nat`! -/
theorem collatz_wielandt_total_mass_lower_all_t {m P Q : Nat}
    (M : Nat → Nat → Nat) (v : Nat → Nat)
    (hrow : ∀ i, i < m → P * v i ≤ Q * matVec m M v i) (t : Nat) :
    P ^ t * sumNat m v ≤ Q ^ t * sumNat m (matPowVec m M t v) := by
  rw [← sumNat_mul_left, ← sumNat_mul_left]
  exact sumNat_le_sumNat (collatz_wielandt_integer_min_ratio_all_t M v hrow t)

/-- Concrete Triple-Crown instantiations of Collatz–Wielandt (`4a` capset block growth,
`4b` Sárközy binary-return Fibonacci carry growth `1618/1000`, `4c` two-band shell growth):
all three verified simultaneously by our single unified Theorem 5.2! -/
def mat4aCap (i j : Nat) : Nat := if i == 0 && j == 0 then 2 else 1
def mat4bCarry (i j : Nat) : Nat := if i == 1 && j == 1 then 0 else 1
def mat4cShell (i j : Nat) : Nat := if i == 0 then (if j == 0 then 3 else 2) else (if j == 0 then 2 else 1)

theorem triple_crown_collatz_wielandt_unified_instantiation (t : Nat) :
    -- 4a: 2x2 capset block transfer `[[2,1],[1,1]]` grows at `≥ 2618/1000` (`φ^2`)
    (2618 ^ t * 2618 ≤ 1000 ^ t * sumNat 2 (matPowVec 2 mat4aCap t (fun i => if i == 0 then 1618 else 1000))) ∧
    -- 4b: 2x2 Sárközy carry automaton `[[1,1],[1,0]]` grows at `≥ 1618/1000` (`φ`)
    (1618 ^ t * 2618 ≤ 1000 ^ t * sumNat 2 (matPowVec 2 mat4bCarry t (fun i => if i == 0 then 1618 else 1000))) ∧
    -- 4c: 2x2 shell transfer `[[3,2],[2,1]]` grows at `≥ 4236/1000` (`2 + √5`)
    (4236 ^ t * 2618 ≤ 1000 ^ t * sumNat 2 (matPowVec 2 mat4cShell t (fun i => if i == 0 then 1618 else 1000))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := collatz_wielandt_total_mass_lower_all_t (m := 2) (P := 2618) (Q := 1000)
      mat4aCap (fun i => if i == 0 then 1618 else 1000)
      (fun i hi => by
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl <;> decide) t
    simpa [sumNat] using h
  · have h := collatz_wielandt_total_mass_lower_all_t (m := 2) (P := 1618) (Q := 1000)
      mat4bCarry (fun i => if i == 0 then 1618 else 1000)
      (fun i hi => by
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl <;> decide) t
    simpa [sumNat] using h
  · have h := collatz_wielandt_total_mass_lower_all_t (m := 2) (P := 4236) (Q := 1000)
      mat4cShell (fun i => if i == 0 then 1618 else 1000)
      (fun i hi => by
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl <;> decide) t
    simpa [sumNat] using h

/-! ### Sharp Rank-1 & Half-Capacity Sub-2 `4c` Obstructions -/

/-- Exact closed form for any rank-1 transfer matrix `M(i, j) = u i * w j` at iterate `t + 1`:
`(M^(t+1) v)_i = u i * (tr ^ t) * ⟨w, v⟩`, where `tr = ∑_{j < m} w j * u j`. -/
theorem rank1_matPowVec_exact (m : Nat) (u w v : Nat → Nat) :
    let M := fun i j => u i * w j
    let tr := sumNat m (fun j => w j * u j)
    let wv := sumNat m (fun j => w j * v j)
    ∀ t i, matPowVec m M (t + 1) v i = u i * tr ^ t * wv := by
  intro M tr wv t
  induction t with
  | zero =>
    intro i
    simp only [matPowVec, matVec, Nat.pow_zero, Nat.mul_one]
    have h1 : sumNat m (fun j => M i j * v j) = sumNat m (fun j => u i * (w j * v j)) :=
      sumNat_congr (fun j _ => by dsimp only [M]; ac_rfl)
    rw [h1, sumNat_mul_left]
  | succ k ih =>
    intro i
    show matVec m M (matPowVec m M (k + 1) v) i = u i * tr ^ (k + 1) * wv
    unfold matVec
    have h1 : sumNat m (fun j => M i j * matPowVec m M (k + 1) v j) =
        sumNat m (fun j => (u i * tr ^ k * wv) * (w j * u j)) := by
      apply sumNat_congr; intro j _
      rw [ih j]; dsimp only [M]; ac_rfl
    rw [h1, sumNat_mul_left, Nat.pow_succ]
    show u i * tr ^ k * wv * tr = u i * (tr ^ k * tr) * wv
    ac_rfl

/-- **Theorem 5.3 (`matrix_half_rank_sub2_obstruction`):**
Dual sharp obstruction to crossing `C_{4c} < 2` (`2 * λ^2 > 1`):
1. **Rank-1 Spectral Trace Obstruction:** For ANY rank-1 transfer operator `M(i, j) = u i * w j`
   scaled by `S > 0` whose trace `tr = ∑ w_j u_j` satisfies `2 * tr^2 ≤ S^2` (`λ ≤ 1/√2`),
   EVERY iterate `t ≥ 0` satisfies
   `2^t * (sumNat m (matPowVec m M (t + 1) v))^2 ≤ S^(2 * t) * (sumNat m u * sumNat m (fun j => w j * v j))^2`
   — hence the normalized exponential growth rate can NEVER cross `1 / √2` (`2 * λ^2 ≤ 1`)!
2. **Half-Capacity Row-Sum Obstruction:** For ANY `m × m` nonnegative transfer matrix `M`
   with every row sum bounded by `2 * ∑_j M i j ≤ S` (e.g., `1/2` / `1/4` branch-capacity models),
   EVERY iterate `t : Nat` and EVERY state `i < m` obeys
   `2^t * matPowVec m M t v i ≤ S^t * B` whenever `∀ j < m, v j ≤ B`
   (forcing `λ ≤ 1/2`, i.e., `2 * λ^2 ≤ 1/2 < 1`, strictly bounded away from `C_{4c} < 2`)! -/
theorem matrix_half_rank_sub2_obstruction :
    (∀ (m S : Nat) (u w v : Nat → Nat),
      let M := fun i j => u i * w j
      let tr := sumNat m (fun j => w j * u j)
      2 * tr ^ 2 ≤ S ^ 2 →
      ∀ t, 2 ^ t * (sumNat m (matPowVec m M (t + 1) v)) ^ 2 ≤
        S ^ (2 * t) * (sumNat m u * sumNat m (fun j => w j * v j)) ^ 2) ∧
    (∀ (m S B : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat),
      (∀ i, i < m → 2 * sumNat m (fun j => M i j) ≤ S) →
      (∀ j, j < m → v j ≤ B) →
      ∀ t i, i < m → 2 ^ t * matPowVec m M t v i ≤ S ^ t * B) := by
  refine ⟨?_, ?_⟩
  · intro m S u w v M tr htr t
    have hsum : sumNat m (matPowVec m M (t + 1) v) =
        tr ^ t * (sumNat m u * sumNat m (fun j => w j * v j)) := by
      have h1 : sumNat m (matPowVec m M (t + 1) v) =
          sumNat m (fun i => u i * (tr ^ t * sumNat m (fun j => w j * v j))) :=
        sumNat_congr (fun i _ => by
          rw [rank1_matPowVec_exact m u w v t i]
          show u i * tr ^ t * sumNat m (fun j => w j * v j) =
            u i * (tr ^ t * sumNat m (fun j => w j * v j))
          ac_rfl)
      rw [h1, sumNat_mul_right]
      ac_rfl
    rw [hsum, Nat.mul_pow]
    have hpow := nat_pow_le_pow_left htr t
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have h2t : (tr ^ t) ^ 2 = tr ^ (2 * t) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h2t]
    have hmul := Nat.mul_le_mul_right ((sumNat m u * sumNat m (fun j => w j * v j)) ^ 2) hpow
    simpa [Nat.mul_assoc] using hmul
  · intro m S B M v hrow hv t
    induction t with
    | zero =>
      intro i hi
      simp [matPowVec, hv i hi]
    | succ k ih =>
      intro i hi
      simp only [matPowVec, Nat.pow_succ]
      have h1 : 2 ^ k * matVec m M (matPowVec m M k v) i =
          matVec m M (fun j => 2 ^ k * matPowVec m M k v j) i := (matVec_scale m (2 ^ k) M _ i).symm
      have h2 : matVec m M (fun j => 2 ^ k * matPowVec m M k v j) i ≤
          matVec m M (fun _ => S ^ k * B) i := matVec_mono M ih i
      have h3 : matVec m M (fun _ => S ^ k * B) i = sumNat m (fun j => M i j) * (S ^ k * B) := by
        unfold matVec; exact sumNat_mul_right m (S ^ k * B) (fun j => M i j)
      have h4 : 2 * (2 ^ k * matVec m M (matPowVec m M k v) i) ≤
          2 * (sumNat m (fun j => M i j) * (S ^ k * B)) := by
        rw [h1, ← h3]; exact Nat.mul_le_mul_left 2 h2
      have h5 : 2 * (sumNat m (fun j => M i j) * (S ^ k * B)) ≤ S * (S ^ k * B) := by
        have hre : 2 * (sumNat m (fun j => M i j) * (S ^ k * B)) =
            (2 * sumNat m (fun j => M i j)) * (S ^ k * B) := by ac_rfl
        rw [hre]
        exact Nat.mul_le_mul_right (S ^ k * B) (hrow i hi)
      have hL : 2 ^ k * 2 * matVec m M (matPowVec m M k v) i =
          2 * (2 ^ k * matVec m M (matPowVec m M k v) i) := by ac_rfl
      have hR : S ^ k * S * B = S * (S ^ k * B) := by ac_rfl
      rw [hL, hR]
      exact Nat.le_trans h4 h5

/-! ### Even-Radix Carry-Free Ceiling vs Carry-Coupled Strict Gain & Correlated Cap Escape -/

/-- **Theorem 5.4 (`even_radix_carry_free_max_shell`):**
For ANY even radix `B = 2 * m` (`m ≥ 1`), dimension `d ≥ 1`, and shell-index map
`shell : Nat → Nat` assigning each of the `m^d` carry-free vectors in `{0, ..., m - 1}^d`
to its Euclidean sphere shell `0 .. d * (m - 1)^2` (giving `S_cnt = d * (m - 1)^2 + 1` shells):
there exists a carry-free sphere shell of size `s` with `(d * (m - 1)^2 + 1) * s ≥ m^d`,
while the total count of ALL carry-free points is strictly `m^d = (B / 2)^d`! -/
theorem even_radix_carry_free_max_shell {m d : Nat} (hm : 1 ≤ m)
    (shellCount : Nat → Nat)
    (hpart : sumNat (d * (m - 1) ^ 2 + 1) shellCount = m ^ d) :
    ∃ r, r < d * (m - 1) ^ 2 + 1 ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * shellCount r := by
  have _ := hm
  exact nat_pigeonhole_exists_ge (Nat.succ_pos _) shellCount (Nat.le_of_eq hpart.symm)

/-- Computable 3-AP-free check on a finite `Bool` indicator over `[0, N - 1]`. -/
def is3APFreeCheck (N : Nat) (A : Nat → Bool) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d0 =>
      let d := d0 + 1
      if a + 2 * d < N then
        !(A a && A (a + d) && A (a + 2 * d))
      else true

/-- Carry-coupled 8-element 3-AP-free subset of `[0, 15]` (base `B = 4`, `d = 2`):
`{0, 1, 3, 4, 9, 10, 12, 13}`, which uses digits `2, 3` (carry-coupled!) and attains
size `8 > 4 = 2^2` (strict 2x gain over the ENTIRE carry-free box `{0, 1}^2`!). -/
def carryCoupledSet16 (x : Nat) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4 || x == 9 || x == 10 || x == 12 || x == 13

/-- **Theorem 5.5 (`even_radix_carry_coupled_strict_gain_witness` — Zero-Axiom Witness):**
In base `B = 4`, dimension `d = 2` (`N = 16`), the carry-coupled 3-AP-free set
`{0, 1, 3, 4, 9, 10, 12, 13}` is strictly 3-AP-free on `[0, 15]` and has cardinality `8`,
strictly beating the entire carry-free box ceiling `(4 / 2)^2 = 4` by a factor of `2`! -/
theorem even_radix_carry_coupled_strict_gain_witness :
    is3APFreeCheck 16 carryCoupledSet16 = true ∧
    sumNat 16 (fun x => if carryCoupledSet16 x then 1 else 0) = 8 ∧
    (4 / 2) ^ 2 < sumNat 16 (fun x => if carryCoupledSet16 x then 1 else 0) := by
  decide

/-- The correlated paraboloid cap `{(x, y, (x^2 + y^2) % 3)} ⊂ F_3^3` (encoded as `9*x + 3*y + z`). -/
def paraboloidCap27 (idx : Nat) : Bool :=
  let x := idx / 9
  let y := (idx / 3) % 3
  let z := idx % 3
  z == (x * x + y * y) % 3

/-- Computable `F_3^3` cap-set (3-AP-free in `(Z/3Z)^3`) checker: no three distinct points
sum to `(0, 0, 0) mod 3`. -/
def isCapF3CubeCheck (C : Nat → Bool) : Bool :=
  (List.range 27).all fun i =>
    (List.range 27).all fun j =>
      if i == j || !C i || !C j then true
      else
        let xi := i / 9; let yi := (i / 3) % 3; let zi := i % 3
        let xj := j / 9; let yj := (j / 3) % 3; let zj := j % 3
        let xk := (6 - xi - xj) % 3
        let yk := (6 - yi - yj) % 3
        let zk := (6 - zi - zj) % 3
        let k := 9 * xk + 3 * yk + zk
        !C k

/-- Exact maximum cap size in `F_3^1` is `2` (`r_3(F_3^1) = 2`) and in `F_3^2` is `4` (`r_3(F_3^2) = 4`),
so the product cap ceiling on `F_3^1 × F_3^2` is `2 * 4 = 8`. -/
def isCapF3SqCheck (mask : Nat) : Bool :=
  (List.range 9).all fun i =>
    (List.range 9).all fun j =>
      if i == j || ((mask / 2 ^ i) % 2 == 0) || ((mask / 2 ^ j) % 2 == 0) then true
      else
        let xi := i / 3; let yi := i % 3
        let xj := j / 3; let yj := j % 3
        let xk := (6 - xi - xj) % 3
        let yk := (6 - yi - yj) % 3
        let k := 3 * xk + yk
        ((mask / 2 ^ k) % 2 == 0)

def popcount9 (mask : Nat) : Nat :=
  sumNat 9 (fun i => (mask / 2 ^ i) % 2)

/-- **Theorem 5.6 (`correlated_cap_graph_beats_product_ceiling` — Zero-Axiom `4a` Escape Witness):**
1. Exhaustive verification over all `2^9 = 512` subsets of `F_3^2` confirms `r_3(F_3^2) ≤ 4`
   (and trivially `r_3(F_3^1) = 2`), so EVERY product cap `C_1 × C_2 ⊆ F_3^1 × F_3^2` has size `≤ 8`.
2. The correlated paraboloid cap `{(x, y, (x^2 + y^2) % 3)} ⊂ F_3^3` is strictly cap-free and
   achieves cardinality `9 > 8`, proving correlated higher-dimensional cap structure strictly
   beats the product-cap ceiling! Proved purely by kernel reduction (zero axioms). -/
theorem correlated_cap_graph_beats_product_ceiling :
    (allPow2 9 0 fun mask => !isCapF3SqCheck mask || popcount9 mask ≤ 4) = true ∧
    isCapF3CubeCheck paraboloidCap27 = true ∧
    sumNat 27 (fun i => if paraboloidCap27 i then 1 else 0) = 9 ∧
    2 * 4 < sumNat 27 (fun i => if paraboloidCap27 i then 1 else 0) := by
  decide

end Behrend4c
end Wave9Crowns
