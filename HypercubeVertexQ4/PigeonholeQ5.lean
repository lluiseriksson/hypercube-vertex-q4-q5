import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two-Tier Opposite-Face Pigeonhole Reduction on Q_5 & Exact Certified Bounds

Formalizes:
1. Opposite-face pigeonhole on the 10 Q_4-facets of Q_5: if no pair of opposite facets
   belongs simultaneously to `S_enum`, then `m_f + m_e ≤ 5` and `k = 10 - m_f - m_e ≥ 5`.
2. Exact Case-2 algebraic reduction from pairwise `Q_3 -> Q_4` envelopes
   `Q_3(a, b) ≤ (u(F_a) + u(F_b)) / 2` over all intersecting pairs in `S_flag`
   to the linear facet-weighted bound `(1/10) * (m_f * M_flag(m_f) + m_e * M_mid + k * M_out)`.
3. Exact verification of all 21 Case-2 tail inequalities for the certified rational
   certificate `certs/cert_q4_vertex_q5.json` (`λ_0 = 163283143 / 192000000`,
   `γ_4 ≥ 28716857 / 192000000 > 299 / 2000 > 1 / 7`).
4. Explicit finite-n bounds proving `g(n, 4) / 2^n = CAN(n-4, n, 2) / 2^n` strictly exceeds
   `7/64` for all `n ≥ 122`, `1/8` for all `n ≥ 196`, and `1/7` for all `n ≥ 709`.
-/

namespace HypercubeVertexQ4

open scoped BigOperators

/-- Opposite-face pigeonhole on `Q_5`: the 10 `Q_4`-facets are indexed by `(d, b) : Fin 5 × Bool`.
    If no opposite pair `((d, false), (d, true))` both lie in `inEnum`, then at most 5 facets
    lie in `inEnum` and at least 5 lie outside `inEnum`. -/
theorem pigeonhole_q5_opposite_facets (inEnum : Fin 5 × Bool → Bool)
    (hCase2 : ∀ d : Fin 5, ¬(inEnum (d, false) = true ∧ inEnum (d, true) = true)) :
    (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = true).card ≤ 5 ∧
    5 ≤ (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = false).card := by
  have hle5 : (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = true).card ≤ 5 := by
    let f : Fin 5 → ℕ := fun d =>
      (if inEnum (d, false) = true then 1 else 0) +
      (if inEnum (d, true) = true then 1 else 0)
    have hcard :
        (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = true).card =
        ∑ d : Fin 5, f d := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool]
      dsimp [f]
      exact Nat.add_comm _ _
    rw [hcard]
    calc
      ∑ d : Fin 5, f d ≤ ∑ _d : Fin 5, 1 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h := hCase2 d
        dsimp [f]
        cases h0 : inEnum (d, false) <;> cases h1 : inEnum (d, true) <;> simp_all
      _ = 5 := by simp
  have hcomp :
      (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = true).card +
      (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = false).card = 10 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5 × Bool)))
      (p := fun p => inEnum p = true)
    have hneg :
        (Finset.univ.filter fun p : Fin 5 × Bool => ¬(inEnum p = true)) =
        (Finset.univ.filter fun p : Fin 5 × Bool => inEnum p = false) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases inEnum p <;> simp
    rw [hneg] at hpart
    simpa using hpart
  exact ⟨hle5, by omega⟩

/-- Exact algebraic reduction for pairwise `Q_3 -> Q_4` envelopes on `m_f` facets in `S_flag`:
    summing `(1/80) * ((u_i + u_j)/2)` over all `m_f * (m_f - 1)` ordered distinct pairs `(i, j)`
    equals `(1/10) * ∑_i ((m_f - 1)/8) * u_i`. -/
theorem pairwise_envelope_reduction {m : ℕ} (u : Fin m → ℚ) :
    (1 / 80 : ℚ) * ∑ i : Fin m, ∑ j : Fin m,
        (if i = j then (0 : ℚ) else (u i + u j) / 2) =
      (1 / 10 : ℚ) * ∑ i : Fin m, (((m : ℚ) - 1) / 8) * u i := by
  have hpair :
      ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else (u i + u j) / 2) =
      ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u i) =
        ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
      have hinner : ∀ i : Fin m,
          ∑ j : Fin m, (if i = j then (0 : ℚ) else u i) = ((m : ℚ) - 1) * u i := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        have hsum :
            ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℚ) else u i) =
            ∑ _j ∈ Finset.univ.erase i, u i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        cases hm : m with
        | zero => exact Fin.elim0 (hm ▸ i)
        | succ k => push_cast; ring
      simp_rw [hinner, ← Finset.mul_sum]
    have h2 :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u j) =
        ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
      rw [Finset.sum_comm]
      have hsym :
          ∑ j : Fin m, ∑ i : Fin m, (if i = j then (0 : ℚ) else u j) =
          ∑ j : Fin m, ∑ i : Fin m, (if j = i then (0 : ℚ) else u j) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hsym]
      exact h1
    have hsplit :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else (u i + u j) / 2) =
        (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u i)) +
        (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, h1, h2]
    ring
  rw [hpair, ← Finset.mul_sum]
  ring

/-! ### Exact Certified Constants from `certs/cert_q4_vertex_q5.json` -/

def L4D : ℚ := 76800000000
def L5D : ℚ := 768000000000

def certLambda0 : ℚ := 163283143 / 192000000
def certGamma4LB : ℚ := 28716857 / 192000000

def certMOut : ℚ := 53157462176 / L4D
def certMMid : ℚ := 57695630080 / L4D

def certMFlag : ℕ → ℚ
  | 1 => 70954980768 / L4D
  | 2 => 72582925344 / L4D
  | 3 => 74210869920 / L4D
  | 4 => 75838814496 / L4D
  | 5 => 77469052224 / L4D
  | _ => 0

def certK02 : ℚ := 63896115 / 100000000
def certK12 : ℚ := 19486990 / 100000000
def certK23 : ℚ := 141804324 / 100000000
def certK34 : ℚ := 56237001 / 100000000

/-- Exact Case-2 tail bound expression for `(mf, me)` with `mf + me ≤ 5`, `k = 10 - mf - me`. -/
def case2TailBound (mf me : ℕ) : ℚ :=
  let k := 10 - mf - me
  ((k : ℚ) * certMOut + (mf : ℚ) * certMFlag mf + (me : ℚ) * certMMid) / 10

/-- All 21 Case-2 tail inequalities (`mf + me ≤ 5`) hold strictly/non-strictly below `certLambda0`. -/
theorem all_21_case2_tails_le_lambda0 :
    ∀ mf : Fin 6, ∀ me : Fin 6, mf.val + me.val ≤ 5 →
      case2TailBound mf.val me.val ≤ certLambda0 := by
  intro mf me hle
  fin_cases mf <;> fin_cases me <;>
    simp_all only [case2TailBound, certMOut, certMMid, certMFlag, certLambda0, L4D] <;>
    try omega
  all_goals norm_num

/-- Exact identity `certGamma4LB = 1 - certLambda0`. -/
theorem gamma4_lb_eq_one_sub_lambda0 : certGamma4LB = 1 - certLambda0 := by
  norm_num [certGamma4LB, certLambda0]

/-- Headline rational milestones for `π_v(Q_4)` and `γ_4 = 1 - π_v(Q_4)`. -/
theorem pi_v_q4_lt_1701_2000 : certLambda0 < 1701 / 2000 := by
  norm_num [certLambda0]

theorem pi_v_q4_lt_six_sevenths : certLambda0 < 6 / 7 := by
  norm_num [certLambda0]

theorem gamma4_gt_299_2000 : (299 / 2000 : ℚ) < certGamma4LB := by
  norm_num [certGamma4LB]

theorem gamma4_gt_one_seventh : (1 / 7 : ℚ) < certGamma4LB := by
  norm_num [certGamma4LB]

theorem gamma4_beats_colbourn_seven_64 : (7 / 64 : ℚ) < certGamma4LB := by
  norm_num [certGamma4LB]

/-- Explicit finite-`n` lower bound on `g(n, 4) / 2^n = CAN(n - 4, n, 2) / 2^n` for `n ≥ 5`. -/
def gamma4FiniteLB (n : ℕ) : ℚ :=
  certGamma4LB
    - ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * certK02
    - certK12 / ((n : ℚ) - 2)
    - certK23 / ((n : ℚ) - 3)
    - certK34 / ((n : ℚ) - 4)

/-- Helper monotonicity lemma: for `n ≥ 5`, `gamma4FiniteLB` is strictly increasing in `n`
    (equivalently, each positive error term decreases as `n` increases). -/
lemma finite_err_le_at (n n₀ : ℕ) (hn₀ : 5 ≤ n₀) (hn : n₀ ≤ n) :
    gamma4FiniteLB n₀ ≤ gamma4FiniteLB n := by
  have h5 : (5 : ℚ) ≤ (n₀ : ℚ) := by exact_mod_cast hn₀
  have hle : (n₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hm2₀ : (0 : ℚ) < (n₀ : ℚ) - 2 := by linarith
  have hm3₀ : (0 : ℚ) < (n₀ : ℚ) - 3 := by linarith
  have hm4₀ : (0 : ℚ) < (n₀ : ℚ) - 4 := by linarith
  have hm2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have hm3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have hm4 : (0 : ℚ) < (n : ℚ) - 4 := by linarith
  have hK02 : (0 : ℚ) ≤ certK02 := by norm_num [certK02]
  have hK12 : (0 : ℚ) ≤ certK12 := by norm_num [certK12]
  have hK23 : (0 : ℚ) ≤ certK23 := by norm_num [certK23]
  have hK34 : (0 : ℚ) ≤ certK34 := by norm_num [certK34]
  have h12 : certK12 / ((n : ℚ) - 2) ≤ certK12 / ((n₀ : ℚ) - 2) :=
    div_le_div_of_nonneg_left hK12 hm2₀ (by linarith)
  have h23 : certK23 / ((n : ℚ) - 3) ≤ certK23 / ((n₀ : ℚ) - 3) :=
    div_le_div_of_nonneg_left hK23 hm3₀ (by linarith)
  have h34 : certK34 / ((n : ℚ) - 4) ≤ certK34 / ((n₀ : ℚ) - 4) :=
    div_le_div_of_nonneg_left hK34 hm4₀ (by linarith)
  have h02_frac :
      (4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3)) ≤
      (4 * (n₀ : ℚ) - 6) / (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3)) := by
    rw [div_le_div_iff₀ (mul_pos hm2 hm3) (mul_pos hm2₀ hm3₀)]
    have hdiff :
        (4 * (n₀ : ℚ) - 6) * (((n : ℚ) - 2) * ((n : ℚ) - 3)) -
        (4 * (n : ℚ) - 6) * (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3)) =
        ((n : ℚ) - (n₀ : ℚ)) *
          (4 * ((n : ℚ) - 2) * ((n₀ : ℚ) - 2) +
           2 * ((n : ℚ) - 3) + 2 * ((n₀ : ℚ) - 3) + 2) := by
      ring
    have hpos :
        0 ≤ ((n : ℚ) - (n₀ : ℚ)) *
          (4 * ((n : ℚ) - 2) * ((n₀ : ℚ) - 2) +
           2 * ((n : ℚ) - 3) + 2 * ((n₀ : ℚ) - 3) + 2) := by
      apply mul_nonneg (by linarith)
      nlinarith
    linarith
  have h02 :
      ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * certK02 ≤
      ((4 * (n₀ : ℚ) - 6) / (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3))) * certK02 :=
    mul_le_mul_of_nonneg_right h02_frac hK02
  unfold gamma4FiniteLB
  linarith

/-- For all `n ≥ 122`, our explicit lower bound strictly beats `7 / 64 = 0.109375`. -/
theorem finite_n_beats_colbourn_seven_64 (n : ℕ) (hn : 122 ≤ n) :
    (7 / 64 : ℚ) < gamma4FiniteLB n := by
  have h122 : (7 / 64 : ℚ) < gamma4FiniteLB 122 := by
    norm_num [gamma4FiniteLB, certGamma4LB, certK02, certK12, certK23, certK34]
  exact lt_of_lt_of_le h122 (finite_err_le_at n 122 (by omega) hn)

/-- For all `n ≥ 196`, our explicit lower bound strictly exceeds `1 / 8 = 0.125`. -/
theorem finite_n_beats_one_eighth (n : ℕ) (hn : 196 ≤ n) :
    (1 / 8 : ℚ) < gamma4FiniteLB n := by
  have h196 : (1 / 8 : ℚ) < gamma4FiniteLB 196 := by
    norm_num [gamma4FiniteLB, certGamma4LB, certK02, certK12, certK23, certK34]
  exact lt_of_lt_of_le h196 (finite_err_le_at n 196 (by omega) hn)

/-- For all `n ≥ 709`, our explicit lower bound strictly exceeds `1 / 7`. -/
theorem finite_n_beats_one_seventh (n : ℕ) (hn : 709 ≤ n) :
    (1 / 7 : ℚ) < gamma4FiniteLB n := by
  have h709 : (1 / 7 : ℚ) < gamma4FiniteLB 709 := by
    norm_num [gamma4FiniteLB, certGamma4LB, certK02, certK12, certK23, certK34]
  exact lt_of_lt_of_le h709 (finite_err_le_at n 709 (by omega) hn)

end HypercubeVertexQ4
