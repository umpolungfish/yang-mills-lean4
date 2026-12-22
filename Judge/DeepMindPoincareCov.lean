module

import Judge.DeepMindFields

/-!
# Bridge 12: full Poincare covariance of the smeared fields (scalar layer)

DeepMind's `WightmanQuantumYangMills` (PR #7636) carries `test_poincare_action`
and `smeared_field_poincare_covariant`: the smeared operators intertwine the
Poincare representation with the pullback of the test function by the inverse
spacetime action, `U(g) O(f) = O(g . f) U(g)` on the domain. This file proves
the scalar-layer analogue for the smeared operator `fieldOpRaw W f` of
Bridge 11, for the full kernel group `Poincare4` (translations and Lorentz
transformations), unconditionally.

Ingredients:

* `lorentz_abs_det`: every Lorentz matrix has determinant of absolute value 1
  (from `Λᵀ η Λ = η` and `det η = -1`);
* `mulVecLorentz_measurePreserving`: `x ↦ Λ x` preserves Lebesgue measure on
  `Space4 = Fin 4 → ℝ` (Mathlib's `map_linearMap_addHaar_eq_smul_addHaar`
  with `|det| = 1`);
* `poincareAct_measurePreserving` and `poincareActHomeomorph`: the affine
  action `(a, Λ) · x = a + Λ x` is a measure-preserving homeomorphism;
* `testPoincareAction g f = f ∘ poincareAct g⁻¹` is a Schwartz test function:
  translation pullback through `shiftTestAdd`, linear pullback through
  `compCLMOfContinuousLinearEquiv`.

The main theorem `fieldOpRaw_poincare_covariant` states
`W.U g (fieldOpRaw W f ψ) = fieldOpRaw W (testPoincareAction g f) (W.U g ψ)`,
the exact scalar layer of DeepMind's covariance law (the polynomial index and
its Lorentz transform live one layer up and are not present here).
-/

namespace Judge.DeepMindPoincareCov

open scoped Real InnerProductSpace Complex ENNReal NNReal
open MeasureTheory SchwartzMap Filter YangMills
open Judge.DeepMindFields

section Determinant

/-- The Minkowski metric has determinant `-1`. -/
theorem minkowskiMetric4_det : Matrix.det minkowskiMetric4 = -1 := by
  rw [minkowskiMetric4, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Every Lorentz matrix has square determinant `1`. -/
theorem lorentz_det_sq (Λ : LorentzMatrix4) : Matrix.det Λ.1 ^ 2 = 1 := by
  have hne : Matrix.det minkowskiMetric4 ≠ 0 := by
    rw [minkowskiMetric4_det]; norm_num
  have h : Matrix.det Λ.1 * Matrix.det minkowskiMetric4 * Matrix.det Λ.1
      = Matrix.det minkowskiMetric4 := by
    have h2 := congrArg Matrix.det Λ.2
    simpa only [Matrix.det_mul, Matrix.det_transpose] using h2
  have h3 : Matrix.det Λ.1 ^ 2 * Matrix.det minkowskiMetric4
      = 1 * Matrix.det minkowskiMetric4 := by
    linear_combination h
  exact mul_right_cancel₀ hne h3

/-- Every Lorentz matrix has absolute determinant `1`. -/
theorem lorentz_abs_det (Λ : LorentzMatrix4) : |Matrix.det Λ.1| = 1 := by
  rcases sq_eq_one_iff.mp (lorentz_det_sq Λ) with h | h
  · simp [h]
  · simp [h]

end Determinant

section PoincareCalculus

/-- The spacetime action of an inverse Poincare element undoes the action. -/
theorem poincareAct_left_inv (g : Poincare4) (x : Space4) :
    poincareAct g⁻¹ (poincareAct g x) = x := by
  calc poincareAct g⁻¹ (poincareAct g x)
      = poincareAct (g⁻¹ * g) x := (poincareAct_mul g⁻¹ g x).symm
    _ = poincareAct 1 x := by rw [inv_mul_cancel]
    _ = x := poincareAct_one x

theorem poincareAct_right_inv (g : Poincare4) (x : Space4) :
    poincareAct g (poincareAct g⁻¹ x) = x := by
  calc poincareAct g (poincareAct g⁻¹ x)
      = poincareAct (g * g⁻¹) x := (poincareAct_mul g g⁻¹ x).symm
    _ = poincareAct 1 x := by rw [mul_inv_cancel]
    _ = x := poincareAct_one x

/-- The spacetime action is continuous. -/
theorem continuous_poincareAct (g : Poincare4) : Continuous (poincareAct g) := by
  unfold poincareAct
  exact Continuous.add continuous_const
    (continuous_const.matrix_mulVec continuous_id)

/-- The spacetime action is a homeomorphism of `Space4`. -/
noncomputable def poincareActHomeomorph (g : Poincare4) : Space4 ≃ₜ Space4 where
  toFun := poincareAct g
  invFun := poincareAct g⁻¹
  left_inv := poincareAct_left_inv g
  right_inv := poincareAct_right_inv g
  continuous_toFun := continuous_poincareAct g
  continuous_invFun := continuous_poincareAct g⁻¹

/-- Multiplication by a Lorentz matrix preserves Lebesgue measure on `Space4`. -/
theorem mulVecLorentz_measurePreserving (Λ : LorentzMatrix4) :
    MeasurePreserving (fun x : Space4 => Matrix.mulVec Λ.1 x) volume volume := by
  have hcont : Continuous (fun x : Space4 => Matrix.mulVec Λ.1 x) :=
    continuous_const.matrix_mulVec continuous_id
  have hdet : LinearMap.det (Matrix.mulVecLin Λ.1) = Matrix.det Λ.1 := by
    rw [← Matrix.toLin'_apply']
    exact LinearMap.det_toLin' Λ.1
  have hne : LinearMap.det (Matrix.mulVecLin Λ.1) ≠ 0 := by
    rw [hdet]
    rcases sq_eq_one_iff.mp (lorentz_det_sq Λ) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hmap : Measure.map (fun x : Space4 => Matrix.mulVec Λ.1 x) volume = volume := by
    have key := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume)
      (f := Matrix.mulVecLin Λ.1) hne
    have hcoef : ENNReal.ofReal |(LinearMap.det (Matrix.mulVecLin Λ.1))⁻¹| = 1 := by
      rw [hdet, abs_inv, lorentz_abs_det, inv_one, ENNReal.ofReal_one]
    show Measure.map (Matrix.mulVecLin Λ.1 : Space4 → Space4) volume = volume
    rw [key, hcoef, one_smul]
  exact ⟨hcont.measurable, hmap⟩

/-- The full spacetime action `(a, Λ) · x = a + Λ x` is measure preserving. -/
theorem poincareAct_measurePreserving (g : Poincare4) :
    MeasurePreserving (poincareAct g) volume volume := by
  have h2 := measurePreserving_add_right volume g.trans
  have hfun : (fun x : Space4 => Matrix.mulVec g.lorentz.1 x + g.trans) = poincareAct g := by
    funext x
    show Matrix.mulVec g.lorentz.1 x + g.trans = g.trans + Matrix.mulVec g.lorentz.1 x
    rw [add_comm]
  rw [← hfun]
  exact (measurePreserving_add_right volume g.trans).comp
    (mulVecLorentz_measurePreserving g.lorentz)

end PoincareCalculus

section TestFunction

/-- A matrix pair with `M * M' = M' * M = 1` gives a linear equiv by `mulVec`. -/
noncomputable def mulVecEquivOfInv {M M' : Matrix (Fin 4) (Fin 4) ℝ}
    (hMM' : M * M' = 1) (hM'M : M' * M = 1) : Space4 ≃ₗ[ℝ] Space4 :=
  LinearEquiv.ofBijective (Matrix.mulVecLin M)
    ⟨fun x y h => by
      simp only [Matrix.mulVecLin_apply] at h
      apply_fun (fun z : Space4 => Matrix.mulVec M' z) at h
      simp only [Matrix.mulVec_mulVec] at h
      simp only [hM'M, Matrix.one_mulVec] at h
      exact h,
     fun x => ⟨Matrix.mulVec M' x, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMM',
        Matrix.one_mulVec]⟩⟩

/-- Multiplication by the inverse Lorentz matrix as a continuous linear equiv. -/
noncomputable def lorentzMulVecInvEquiv (Λ : LorentzMatrix4) : Space4 ≃L[ℝ] Space4 :=
  (mulVecEquivOfInv (M := (Λ⁻¹).1) (M' := Λ.1) (lorentz_left_inv Λ)
    (lorentz_right_inv Λ)).toContinuousLinearEquiv

lemma lorentzMulVecInvEquiv_apply (Λ : LorentzMatrix4) (y : Space4) :
    (lorentzMulVecInvEquiv Λ : Space4 → Space4) y = Matrix.mulVec (Λ⁻¹).1 y := rfl

/-- Translations of `Space4` are antilipschitz (additive form). -/
theorem transAntilipschitzAdd (c : Space4) : AntilipschitzWith 1 (fun y : Space4 => y + c) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
  refine ENNReal.coe_mono ?_
  calc ‖x - y‖ = ‖(x + c) - (y + c)‖ := by congr 1; abel
    _ ≤ (1 : ℝ) * ‖(x + c) - (y + c)‖ := by rw [one_mul]

/-- Translation of a test function by `c` (additive form). -/
noncomputable def shiftTestAdd (c : Space4) (f : SchwartzMap Space4 ℂ) : SchwartzMap Space4 ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (transHasTemperateGrowth c) (transAntilipschitzAdd c) f

lemma shiftTestAdd_apply (c : Space4) (f : SchwartzMap Space4 ℂ) (y : Space4) :
    shiftTestAdd c f y = f (y + c) := rfl

/-- DeepMind's `test_poincare_action` at the scalar layer: the pullback of the
test function `f` by the inverse spacetime action of `g`. -/
noncomputable def testPoincareAction (g : Poincare4) (f : SchwartzMap Space4 ℂ) :
    SchwartzMap Space4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzMulVecInvEquiv g.lorentz)
    (shiftTestAdd (g⁻¹).trans f)

lemma testPoincareAction_apply (g : Poincare4) (f : SchwartzMap Space4 ℂ) (y : Space4) :
    testPoincareAction g f y = f (poincareAct g⁻¹ y) := by
  show shiftTestAdd (g⁻¹).trans f
      ((lorentzMulVecInvEquiv g.lorentz : Space4 → Space4) y) = f (poincareAct g⁻¹ y)
  rw [shiftTestAdd_apply, lorentzMulVecInvEquiv_apply]
  congr 1
  show Matrix.mulVec (g.lorentz⁻¹).1 y + (g⁻¹).trans
      = (g⁻¹).trans + Matrix.mulVec (g.lorentz⁻¹).1 y
  rw [add_comm]

end TestFunction

section Covariance

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- Full Poincare covariance of the smeared fields (scalar layer):
`U(g) O(f) = O(g . f) U(g)` with `g . f = f ∘ poincareAct g⁻¹`. This is the
scalar layer of DeepMind's `smeared_field_poincare_covariant`, for the whole
group `Poincare4` rather than translations only. -/
theorem fieldOpRaw_poincare_covariant (g : Poincare4) (f : SchwartzMap Space4 ℂ) (ψ : W.H) :
    W.U g (fieldOpRaw W f ψ) = fieldOpRaw W (testPoincareAction g f) (W.U g ψ) := by
  have hmp := poincareAct_measurePreserving g
  have hemb := (poincareActHomeomorph g).measurableEmbedding
  calc W.U g (fieldOpRaw W f ψ)
      = W.U g (∫ x : Space4, f x • W.φ x ψ) := rfl
    _ = ∫ x : Space4, W.U g (f x • W.φ x ψ) := by
          rw [← ContinuousLinearMap.integral_comp_comm (W.U g)
            (fieldOpIntegrand_integrable W f ψ)]
    _ = ∫ x : Space4, f x • W.φ (poincareAct g x) (W.U g ψ) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show W.U g (f x • W.φ x ψ) = f x • W.φ (poincareAct g x) (W.U g ψ)
          rw [(W.U g).map_smul]
          have hc := DFunLike.congr_fun (W.covariant g x) ψ
          simp only [ContinuousLinearMap.comp_apply] at hc
          rw [hc]
    _ = ∫ y : Space4, f (poincareAct g⁻¹ y) • W.φ y (W.U g ψ) := by
          rw [← hmp.integral_comp hemb
            (fun y : Space4 => f (poincareAct g⁻¹ y) • W.φ y (W.U g ψ))]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show f x • W.φ (poincareAct g x) (W.U g ψ)
              = f (poincareAct g⁻¹ (poincareAct g x)) • W.φ (poincareAct g x) (W.U g ψ)
          rw [poincareAct_left_inv]
    _ = fieldOpRaw W (testPoincareAction g f) (W.U g ψ) := by
          rw [show (fieldOpRaw W (testPoincareAction g f) (W.U g ψ))
              = ∫ y : Space4, testPoincareAction g f y • W.φ y (W.U g ψ) from rfl]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          show f (poincareAct g⁻¹ y) • W.φ y (W.U g ψ)
              = testPoincareAction g f y • W.φ y (W.U g ψ)
          rw [testPoincareAction_apply]

end Covariance

end Judge.DeepMindPoincareCov
