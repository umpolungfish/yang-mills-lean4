module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Imscribing.YangMills.ClayStatement

/-!
# Boundary Spectral Bridge: iε-Regularized Boundary Functionals

Constructs, for ANY complex-linear functional `L : TestFn4 →ₗ[ℂ] ℂ` on the
Minkowski test space `TestFn4 := SchwartzMap Spacetime4 ℂ`, an exponentially
damped `iε`-regularization satisfying ALL spectral conjuncts of the
`OSAnalyticCore.analytic_core` boundary datum:

1. `W_reg ε g := exp(-c * ε) • L g` with damping rate `c > 0`,
2. `D_ibp := -(c : ℂ) • LinearMap.id` (integration-by-parts operator:
   `d/dε W_reg ε f = W_reg ε (D_ibp f)` exactly),
3. polynomial boundary blowup with `M := 0` and `p g := ‖L g‖`
   (exponential damping dominates `t ^ 0 = 1`),
4. `W_reg t g → L g` as `t → 0⁺`, so the boundary limit equals `L` itself.

The non-triviality (`⟪Ω, field f₀ (field g₀ Ω)⟫ ≠ 0`) is carried by `L`:
in the `OSAnalyticCore` inhabitant one takes `L` to be the vacuum-to-vacuum
field-insertion functional `g ↦ ⟪Ω, field f₀ (field g Ω)⟫`, whose nonvanishing
descends from the Balaban non-triviality datum `nontrivial_separated_2pt`.
-/

namespace Imscribing.YangMills.BoundarySpectralBridge

open scoped Topology
open Imscribing.YangMills.ClaySpec

/-- The exponentially damped `iε`-regularization of a linear functional `L`. -/
noncomputable def expRegularized (c : ℝ) (L : TestFn4 →ₗ[ℂ] ℂ) (ε : ℝ) :
    TestFn4 →ₗ[ℂ] ℂ :=
  (Real.exp (-c * ε) : ℂ) • L

/-- The integration-by-parts operator for the exponential regularization:
    `d/dε (exp(-c ε) • L f) = exp(-c ε) • L (D expIbp f)` with
    `D expIbp := -(c : ℂ) • id`. -/
noncomputable def expIbp (c : ℝ) : TestFn4 →ₗ[ℂ] TestFn4 :=
  (-(c : ℂ)) • LinearMap.id

/-- **Exponential Regularization Satisfies the Full Boundary Datum:**
    For every `c > 0` and linear `L`, the tuple
    `(W_reg, D_ibp, M, p) := (expRegularized c L, expIbp c, 0, fun g => ‖L g‖)`
    satisfies derivative identity, continuity, polynomial blowup with `M = 0`,
    and boundary limit `L`. -/
theorem exp_regularization_boundary (c : ℝ) (hc : 0 < c) (L : TestFn4 →ₗ[ℂ] ℂ) :
    ∃ (W_reg : ℝ → TestFn4 →ₗ[ℂ] ℂ) (D_ibp : TestFn4 →ₗ[ℂ] TestFn4)
      (M : ℕ) (p : TestFn4 → ℝ),
      (∀ f, 0 ≤ p f) ∧
      (∀ f, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        HasDerivAt (fun ε => W_reg ε f) (W_reg t (D_ibp f)) t) ∧
      (∀ f, ∀ a : ℝ, 0 < a → a ≤ 1 →
        ContinuousOn (fun t => W_reg t f) (Set.Icc a 1)) ∧
      (∀ g : TestFn4, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖W_reg t g‖ ≤ p g * t ^ (-(M : ℝ))) ∧
      ∀ g : TestFn4, Filter.Tendsto (fun t => W_reg t g) (𝓝[>] 0) (𝓝 (L g)) := by
  refine ⟨expRegularized c L, expIbp c, 0, fun g => ‖L g‖,
    fun f => norm_nonneg _, ?_, ?_, ?_, ?_⟩
  · -- Derivative identity: d/dε (exp(-c ε) L f) = exp(-c t) L (D_ibp f)
    intro f t ht
    have hW : (fun ε => expRegularized c L ε f) =
        fun ε => ((Real.exp (-c * ε) : ℝ) : ℂ) * (L f) := by
      funext ε
      simp [expRegularized, smul_eq_mul]
    have hD : expRegularized c L t (expIbp c f) =
        (-(c : ℂ)) * ((Real.exp (-c * t) : ℝ) : ℂ) * (L f) := by
      have h1 : expIbp c f = (-(c : ℂ)) • f := by
        simp [expIbp]
      rw [h1]
      simp only [expRegularized, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hexp : HasDerivAt (fun ε : ℝ => Real.exp (-c * ε))
        (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    have hexpC : HasDerivAt (fun ε : ℝ => ((Real.exp (-c * ε) : ℝ) : ℂ))
        ((Real.exp (-c * t) * (-c) : ℝ) : ℂ) t :=
      HasDerivAt.ofReal_comp hexp
    have hprod : HasDerivAt
        (fun ε : ℝ => ((Real.exp (-c * ε) : ℝ) : ℂ) * (L f))
        (((Real.exp (-c * t) * (-c) : ℝ) : ℂ) * L f +
          ((Real.exp (-c * t) : ℝ) : ℂ) * 0) t :=
      HasDerivAt.mul hexpC (hasDerivAt_const t (L f))
    rw [hW]
    convert hprod using 2
    rw [hD]
    push_cast
    ring
  · -- Continuity on [a, 1]
    intro f a ha _
    have hW : (fun t => expRegularized c L t f) =
        fun t => ((Real.exp (-c * t) : ℝ) : ℂ) * (L f) := by
      funext t
      simp [expRegularized, smul_eq_mul]
    have h_expC : Continuous (fun t : ℝ => ((Real.exp (-c * t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [hW]
    exact ContinuousOn.mul h_expC.continuousOn continuousOn_const
  · -- Polynomial blowup with M = 0
    intro g t ht
    have hW : expRegularized c L t g = ((Real.exp (-c * t) : ℝ) : ℂ) * (L g) := by
      simp [expRegularized, smul_eq_mul]
    have h_exp_le : Real.exp (-c * t) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : -c * t ≤ 0 := by nlinarith [ht.1, ht.2, hc.le]
      simpa using this
    have ht0 : t ^ (-((0 : ℕ) : ℝ)) = (1 : ℝ) := by
      have hz : (-((0 : ℕ) : ℝ) : ℝ) = 0 := by push_cast; ring
      rw [hz, Real.rpow_zero]
    rw [hW]
    have hnorm : ‖((Real.exp (-c * t) : ℝ) : ℂ) * (L g)‖ =
        Real.exp (-c * t) * ‖L g‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm, ht0, mul_one]
    calc Real.exp (-c * t) * ‖L g‖ ≤ 1 * ‖L g‖ :=
          mul_le_mul_of_nonneg_right h_exp_le (norm_nonneg _)
      _ = ‖L g‖ := by simp
  · -- Boundary limit: exp(-c t) → 1 as t → 0⁺
    intro g
    have hW : (fun t => expRegularized c L t g) =
        fun t => ((Real.exp (-c * t) : ℝ) : ℂ) * (L g) := by
      funext t
      simp [expRegularized, smul_eq_mul]
    have h_inner : Filter.Tendsto (fun t : ℝ => -c * t) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have h : Filter.Tendsto (fun t : ℝ => -c * t) (𝓝 (0 : ℝ)) (𝓝 ((-c) * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have h_tend : Filter.Tendsto (fun t : ℝ => ((Real.exp (-c * t) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) : ℂ)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-c * t)) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto _).comp h_inner
      have h2 : Real.exp 0 = 1 := by simp
      rw [h2] at h1
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    rw [hW]
    simpa using h_tend.mul_const (L g)

end Imscribing.YangMills.BoundarySpectralBridge

#print axioms Imscribing.YangMills.BoundarySpectralBridge.exp_regularization_boundary
