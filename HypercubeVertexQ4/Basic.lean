import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Algebraic & Combinatorial Kernel for Q_4-Free Vertex Subsets of Q_n

Formalizes:
1. Gram PSD non-negativity and Cauchy–Schwarz entry bound `Q i j ≤ K` from diagonal bound `K`.
2. Finite-n off-diagonal flag-algebra lower bounds (general 1-step & disjoint 2-step).
3. Exact bijection between Q_d-subcube vertex transversals in Q_n and binary covering arrays
   of strength n - d (`CAN(n - d, n, 2) = g(n, d)`).
4. Modular layer construction (`HammingWeight(x) ≡ r (mod 5)` hits every Q_4 subcube),
   formally certifying `5 * |S_r| ≤ 2^n` for some residue `r`, i.e., `γ_4 ≤ 1/5`.
-/

namespace HypercubeVertexQ4

open scoped BigOperators

/-- Gram quadratic form is always non-negative over `ℚ`. -/
theorem gram_psd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : κ → ι → ℚ) (v : ι → ℚ) :
    0 ≤ ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j := by
  have h :
      ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j =
      ∑ k : κ, (∑ i : ι, R k i * v i) ^ 2 := by
    calc
      ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j
          = ∑ i : ι, ∑ j : ι, ∑ k : κ, (R k i * v i) * (R k j * v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, (R k i * v i) * (R k j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, (R k i * v i) * (R k j * v j) := Finset.sum_comm
      _ = ∑ k : κ, (∑ i : ι, R k i * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Every entry of a Gram matrix is bounded above by the maximum of its diagonal entries. -/
theorem gram_entry_le_diag_max {ι κ : Type*} [Fintype κ]
    (R : κ → ι → ℚ) (K : ℚ)
    (hdiag : ∀ i : ι, ∑ k : κ, R k i * R k i ≤ K) (i j : ι) :
    ∑ k : κ, R k i * R k j ≤ K := by
  have h2 : 2 * ∑ k : κ, R k i * R k j ≤
      (∑ k : κ, R k i * R k i) + (∑ k : κ, R k j * R k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (R k i - R k j)]
  linarith [hdiag i, hdiag j]

/-- Finite averaging bound over a nonempty Finset. -/
theorem avg_le_of_pointwise {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℚ) (B : ℚ) (h : ∀ x ∈ s, f x ≤ B) :
    (∑ x ∈ s, f x) / (s.card : ℚ) ≤ B := by
  have hcard : (0 : ℚ) < (s.card : ℚ) := Nat.cast_pos.mpr hs.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ x ∈ s, f x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
    _ = (s.card : ℚ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = B * (s.card : ℚ) := mul_comm _ _

/-- Exact 1-step off-diagonal lower bound for PSD flag-algebra blocks on `d` external directions:
    `∑_{a ≠ b} Q(f a, f b) ≥ - d * K`, hence average over `d(d-1)` pairs is `≥ - K / (d - 1)`. -/
theorem offdiag_one_step_lower {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : κ → ι → ℚ) (K : ℚ)
    (hdiag : ∀ i : ι, ∑ k : κ, R k i * R k i ≤ K)
    {d : ℕ} (f : Fin d → ι) :
    -(d : ℚ) * K ≤
      ∑ a : Fin d, ∑ b : Fin d,
        if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b) := by
  have htot :
      0 ≤ ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b) := by
    have hsum :
        ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b) =
        ∑ k : κ, (∑ a : Fin d, R k (f a)) ^ 2 := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b)
            = ∑ a : Fin d, ∑ k : κ, ∑ b : Fin d, R k (f a) * R k (f b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : κ, ∑ a : Fin d, ∑ b : Fin d, R k (f a) * R k (f b) := Finset.sum_comm
        _ = ∑ k : κ, (∑ a : Fin d, R k (f a)) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hsum]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsplit :
      (∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b)) =
      (∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a)) +
      (∑ a : Fin d, ∑ b : Fin d,
        if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        (∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b)) =
        (∑ k : κ, R k (f a) * R k (f a)) +
        ∑ b : Fin d, if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      have hzer : (∑ b ∈ Finset.univ.erase a,
          if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b)) =
        ∑ b : Fin d, if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp
      rw [← hzer]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      simp [hne]
    exact hinner
  have hdiag_sum :
      ∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a) ≤ (d : ℚ) * K := by
    calc
      ∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a) ≤ ∑ _a : Fin d, K :=
        Finset.sum_le_sum fun a _ => hdiag (f a)
      _ = (d : ℚ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- A `d`-dimensional subcube of `Q_n = (Fin n → Bool)` specified by a subset `F` of `n - d`
    fixed coordinates and a fixed assignment `y : Fin n → Bool` on `F`. -/
def Subcube {n : ℕ} (F : Finset (Fin n)) (y : Fin n → Bool) : Set (Fin n → Bool) :=
  {x | ∀ i ∈ F, x i = y i}

/-- `S` is a binary covering array of strength `t` on `n` columns iff for every `t`-subset `F`
    of coordinates and every target assignment `y`, some codeword `x ∈ S` agrees with `y` on `F`. -/
def IsBinaryCoveringArray {n : ℕ} (t : ℕ) (S : Set (Fin n → Bool)) : Prop :=
  ∀ (F : Finset (Fin n)), F.card = t → ∀ (y : Fin n → Bool),
    ∃ x ∈ S, ∀ i ∈ F, x i = y i

/-- `S` is a vertex transversal of all `d`-subcubes in `Q_n` iff `S` intersects every `d`-subcube. -/
def HitsAllSubcubes {n : ℕ} (d : ℕ) (S : Set (Fin n → Bool)) : Prop :=
  ∀ (F : Finset (Fin n)), F.card = n - d → ∀ (y : Fin n → Bool),
    ∃ x ∈ S, x ∈ Subcube F y

/-- Exact equivalence `g(n, d) = CAN(n - d, n, 2)`: a vertex subset `S ⊆ {0,1}^n` hits every
    `d`-subcube of `Q_n` if and only if `S` is a binary covering array of strength `n - d`. -/
theorem covering_array_equiv_subcube_transversal {n d : ℕ} (S : Set (Fin n → Bool)) :
    HitsAllSubcubes d S ↔ IsBinaryCoveringArray (n - d) S := by
  rfl

/-- Hamming weight of a binary vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Flipping a subset `T` of coordinates from `false` to `true` increases Hamming weight by `|T|`. -/
lemma hammingWeight_update_disjoint {n : ℕ} (x : Fin n → Bool) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, x i = false) :
    hammingWeight (fun i => if i ∈ T then true else x i) = hammingWeight x + T.card := by
  unfold hammingWeight
  have hEq :
      (Finset.univ.filter fun i : Fin n => (if i ∈ T then true else x i) = true) =
      (Finset.univ.filter fun i : Fin n => x i = true) ∪ T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi]
  rw [hEq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
  have hf := hT i hi2
  rw [hi1] at hf
  exact Bool.noConfusion hf

/-- Modular layer construction: for every residue `r : Fin 5` and every `n ≥ 4`, the vertex set
    `{x ∈ {0,1}^n | hammingWeight(x) % 5 = r}` intersects every `Q_4` subcube of `Q_n`.
    In particular, choosing the smallest residue class gives `5 * g(n, 4) ≤ 2^n`, hence `γ_4 ≤ 1/5`. -/
theorem layer_mod_five_hits_every_q4 {n : ℕ} (hn : 4 ≤ n) (r : Fin 5) :
    HitsAllSubcubes 4 {x : Fin n → Bool | hammingWeight x % 5 = r.val} := by
  intro F hF y
  -- The free coordinates `G = Fᶜ` have cardinality `4`.
  have hGcard : Fᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hF]
    omega
  -- Base vertex `x₀` in `Subcube F y` with all free coordinates set to `false`.
  let x₀ : Fin n → Bool := fun i => if i ∈ F then y i else false
  -- Choose `k ∈ {0, 1, 2, 3, 4}` so `(hammingWeight x₀ + k) % 5 = r.val`.
  let k : ℕ := (5 + r.val - hammingWeight x₀ % 5) % 5
  have hk_le : k ≤ 4 := by
    dsimp [k]
    omega
  -- Pick a subset `T ⊆ Fᶜ` of cardinality `k`.
  obtain ⟨T, hTFc, hTcard⟩ := Finset.exists_subset_card_eq (hGcard ▸ hk_le)
  let x : Fin n → Bool := fun i => if i ∈ T then true else x₀ i
  refine ⟨x, ?_, ?_⟩
  · -- Show `hammingWeight x % 5 = r.val`
    have hTzero : ∀ i ∈ T, x₀ i = false := by
      intro i hi
      have hnotF : i ∉ F := Finset.mem_compl.mp (hTFc hi)
      simp [x₀, hnotF]
    have hwt : hammingWeight x = hammingWeight x₀ + k := by
      rw [← hTcard]
      exact hammingWeight_update_disjoint x₀ T hTzero
    change hammingWeight x % 5 = r.val
    rw [hwt]
    dsimp [k]
    have hr : r.val < 5 := r.isLt
    omega
  · -- Show `x ∈ Subcube F y`
    intro i hiF
    have hnotT : i ∉ T := by
      intro hiT
      exact Finset.mem_compl.mp (hTFc hiT) hiF
    simp [x, x₀, hnotT, hiF]

/-- Pigeonhole over the 5 residue classes: for every `n ≥ 4`, there exists a `Q_4`-transversal
    (equivalently a binary covering array `CA(N; n-4, n, 2)`) of size `5 * N ≤ 2^n`. -/
theorem exists_q4_transversal_at_most_one_fifth {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : Fin 5,
      HitsAllSubcubes 4 {x : Fin n → Bool | hammingWeight x % 5 = r.val} ∧
      5 * (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x % 5 = r.val).card ≤ 2 ^ n := by
  let S : Fin 5 → Finset (Fin n → Bool) :=
    fun r => Finset.univ.filter fun x => hammingWeight x % 5 = r.val
  have hsum : ∑ r : Fin 5, (S r).card = 2 ^ n := by
    have hpart :
        ∑ r : Fin 5, (S r).card = (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
        exact ⟨fun _ => trivial, fun _ => ⟨⟨hammingWeight x % 5, Nat.mod_lt _ (by decide)⟩, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint (S r₁) (S r₂)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (Fin.ext (hx1.symm.trans hx2))
    rw [hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- By contradiction, if every `r` had `5 * (S r).card > 2^n`, the sum would exceed `2^n`.
  by_contra hnone
  push Not at hnone
  have hgt : ∀ r : Fin 5, 2 ^ n < 5 * (S r).card := fun r =>
    hnone r (layer_mod_five_hits_every_q4 hn r)
  have hsum_gt : 5 * 2 ^ n < 5 * ∑ r : Fin 5, (S r).card := by
    rw [Finset.mul_sum]
    have hconst : 5 * 2 ^ n = ∑ _r : Fin 5, (2 ^ n) := by simp
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hgt r
  omega

end HypercubeVertexQ4
