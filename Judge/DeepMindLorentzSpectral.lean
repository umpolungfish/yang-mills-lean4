module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Non-vacuum forward light-cone inequality from boost-covariant energy positivity

Pure real-analysis core for Bridge 4 (`dmSpectralCondition_of_scalar`): if the boosted
energy expectations `cosh η * p0 + sinh η * ∑ i, n i * p i` are nonnegative for every
rapidity `η : ℝ` and every unit vector `n : Fin 3 → ℝ`, then `(p0, p)` lies in the closed
forward light cone: `0 ≤ p0` and `∑ i, (p i) ^ 2 ≤ p0 ^ 2`.

Zero `sorry`s; axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Judge.DeepMindLorentzSpectral

open Real Finset

/-- Key rapidity computation: for `0 ≤ p0`, `0 ≤ r` with `p0 < r`, there is a rapidity at
which the boosted energy expectation in the direction `-r` (as a one-dimensional
spatial projection) is negative. -/
theorem exists_negative_boost (p0 r : ℝ) (hp0 : 0 ≤ p0) (hr : 0 ≤ r) (hdiff : 0 < r - p0) :
    ∃ η : ℝ, Real.cosh η * p0 + Real.sinh η * (-r) < 0 := by
  refine ⟨Real.log ((p0 + r) / (r - p0) + 1) / 2, ?_⟩
  have hq_pos : 0 < (p0 + r) / (r - p0) + 1 := by
    have h1 : 0 ≤ (p0 + r) / (r - p0) := div_nonneg (by linarith) hdiff.le
    linarith
  set E : ℝ := Real.exp (Real.log ((p0 + r) / (r - p0) + 1) / 2) with hEdef
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have h2E : (2 : ℝ) * E ≠ 0 := by positivity
  have hE2 : E * E = (p0 + r) / (r - p0) + 1 := by
    rw [hEdef, ← Real.exp_add,
      show Real.log ((p0 + r) / (r - p0) + 1) / 2 + Real.log ((p0 + r) / (r - p0) + 1) / 2
          = Real.log ((p0 + r) / (r - p0) + 1) from by ring,
      Real.exp_log hq_pos]
  have hE0 : E * Real.exp (-(Real.log ((p0 + r) / (r - p0) + 1) / 2)) = 1 := by
    rw [hEdef, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv : Real.exp (-(Real.log ((p0 + r) / (r - p0) + 1) / 2)) = 1 / E := by
    rw [eq_div_iff hEpos.ne', mul_comm]
    exact hE0
  have hcosh : Real.cosh (Real.log ((p0 + r) / (r - p0) + 1) / 2)
      = (E ^ 2 + 1) / (2 * E) := by
    rw [Real.cosh_eq, hinv, ← hEdef, eq_div_iff h2E]
    field_simp [hEpos.ne']
  have hsinh : Real.sinh (Real.log ((p0 + r) / (r - p0) + 1) / 2)
      = (E ^ 2 - 1) / (2 * E) := by
    rw [Real.sinh_eq, hinv, ← hEdef, eq_div_iff h2E]
    field_simp [hEpos.ne']
  have hnum : E ^ 2 * (p0 - r) + (p0 + r) = -(r - p0) := by
    have hE2' : E ^ 2 = (p0 + r) / (r - p0) + 1 := by
      rw [pow_two E]
      exact hE2
    rw [hE2']
    field_simp [hdiff.ne']
    ring
  have hval' : ((E ^ 2 + 1) / (2 * E)) * p0 + ((E ^ 2 - 1) / (2 * E)) * (-r)
      = -(r - p0) / (2 * E) := by
    have h1 : ((E ^ 2 + 1) / (2 * E)) * p0 + ((E ^ 2 - 1) / (2 * E)) * (-r)
        = ((E ^ 2 + 1) * p0 + (E ^ 2 - 1) * (-r)) / (2 * E) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same]
    have h2 : (E ^ 2 + 1) * p0 + (E ^ 2 - 1) * (-r) = -(r - p0) := by
      have h3 : (E ^ 2 + 1) * p0 + (E ^ 2 - 1) * (-r) = E ^ 2 * (p0 - r) + (p0 + r) := by ring
      rw [h3, hnum]
    rw [h1, h2]
  rw [hcosh, hsinh, hval', neg_div]
  exact neg_lt_zero.mpr (div_pos hdiff (by positivity))

/-- Pure real-analysis core for Bridge 4 (`dmSpectralCondition_of_scalar`):
    if boosted energy expectations `cosh η * p₀ + sinh η * ∑ i, n i * p i` are nonnegative
    for every rapidity `η : ℝ` and unit vector `n : Fin 3 → ℝ`, then `(p₀, p) ∈ V̄₊`. -/
theorem lightCone_of_boosted_energy_nonneg
    (p0 : ℝ) (p : Fin 3 → ℝ)
    (hboost : ∀ (η : ℝ) (n : Fin 3 → ℝ), (∑ i : Fin 3, (n i) ^ 2 = 1) →
      0 ≤ Real.cosh η * p0 + Real.sinh η * (∑ i : Fin 3, n i * p i)) :
    0 ≤ p0 ∧ (∑ i : Fin 3, (p i) ^ 2) ≤ p0 ^ 2 := by
  have hp0 : 0 ≤ p0 := by
    have h := hboost 0 (fun i => if i = 0 then (1 : ℝ) else 0) (by simp)
    simpa using h
  refine ⟨hp0, ?_⟩
  have hS : 0 ≤ ∑ i : Fin 3, (p i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hp0r : p0 < Real.sqrt (∑ i : Fin 3, (p i) ^ 2)
  · -- Contradiction: boost in the direction `-p / |p|` makes the energy negative.
    have hsqrt_ne : Real.sqrt (∑ i : Fin 3, (p i) ^ 2) ≠ 0 := by
      intro hcon
      rw [hcon] at hp0r
      exact absurd hp0r (not_lt.mpr hp0)
    have hsum_ne : (∑ i : Fin 3, (p i) ^ 2) ≠ 0 := by
      intro hcon
      rw [hcon] at hsqrt_ne
      exact hsqrt_ne Real.sqrt_zero
    obtain ⟨η, hη⟩ := exists_negative_boost p0 (Real.sqrt (∑ i : Fin 3, (p i) ^ 2)) hp0
      (Real.sqrt_nonneg _) (sub_pos.mpr hp0r)
    have hn_norm : ∑ i : Fin 3,
        (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) ^ 2 = 1 := by
      have hsq : ∀ i : Fin 3,
          (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) ^ 2
            = (p i) ^ 2 / (∑ j : Fin 3, (p j) ^ 2) := by
        intro i
        have h1 : (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) ^ 2
            = (p i) ^ 2 / (Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) ^ 2 := by field_simp
        rw [h1, Real.sq_sqrt hS]
      rw [Finset.sum_congr rfl (fun i _ => hsq i), ← Finset.sum_div, div_eq_iff hsum_ne,
        one_mul]
    have hn_dot : ∑ i : Fin 3,
        (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) * p i
          = -Real.sqrt (∑ j : Fin 3, (p j) ^ 2) := by
      have h1 : ∀ i : Fin 3,
          (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) * p i
            = -(p i ^ 2 / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) := by
        intro i; field_simp
      calc ∑ i : Fin 3, (-(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) * p i
          = ∑ i : Fin 3, -(p i ^ 2 / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) :=
            Finset.sum_congr rfl (fun i _ => h1 i)
        _ = -(∑ i : Fin 3, p i ^ 2 / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) := by
            rw [Finset.sum_neg_distrib]
        _ = -((∑ i : Fin 3, p i ^ 2) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) := by
            rw [← Finset.sum_div]
        _ = -Real.sqrt (∑ j : Fin 3, (p j) ^ 2) := by
            have hcancel : ((∑ i : Fin 3, p i ^ 2)
                / Real.sqrt (∑ j : Fin 3, (p j) ^ 2))
                = Real.sqrt (∑ j : Fin 3, (p j) ^ 2) := by
              rw [div_eq_iff hsqrt_ne,
                ← pow_two (Real.sqrt (∑ j : Fin 3, (p j) ^ 2)), Real.sq_sqrt hS]
            rw [hcancel]
    have hboost_η := hboost η (fun i => -(p i) / Real.sqrt (∑ j : Fin 3, (p j) ^ 2)) hn_norm
    rw [hn_dot] at hboost_η
    exact absurd hboost_η (not_le.mpr hη)
  · -- Direct case: `p0 ≥ √S` gives `S ≤ p0²` by squaring.
    have h1 : Real.sqrt (∑ i : Fin 3, (p i) ^ 2) ≤ p0 := le_of_not_gt hp0r
    have h2 : (∑ i : Fin 3, (p i) ^ 2) ≤ p0 ^ 2 := by
      calc (∑ i : Fin 3, (p i) ^ 2)
          = (Real.sqrt (∑ i : Fin 3, (p i) ^ 2)) ^ 2 := (Real.sq_sqrt hS).symm
        _ ≤ p0 ^ 2 := sq_le_sq' (le_trans (neg_nonpos.mpr hp0)
              (Real.sqrt_nonneg _)) h1
    exact h2

end Judge.DeepMindLorentzSpectral
