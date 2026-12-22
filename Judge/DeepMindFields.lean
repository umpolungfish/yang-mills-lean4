module

import Mathlib
import Judge.DeepMindHamiltonian
import Judge.DeepMindYangMills

/-!
# Bridge 11: smeared local fields as operator-valued tempered distributions

DeepMind's `WightmanQuantumYangMills` (PR #7636) carries local quantum fields
strictly as operator-valued tempered distributions: a polynomial-indexed family
`smeared_field` with temperedness, Poincare covariance, microcausality, and the
sesquilinear-form apparatus. The reconstructed theory `WightmanQFT4DStrict`
supplies a pointwise bounded field `W.φ : Space4 → (W.H →L[ℂ] W.H)` with
covariance under `W.U`, local commutativity at spacelike separation, and a
cyclic vacuum span. This file builds the smearing calculus on top of `W.φ`.

The pointwise input is stronger than it looks:

* `phi_norm`: the operator norm of `W.φ x` is independent of `x` (covariance
  conjugates `φ x` by unitaries);
* `phi_matrix_cont`: every matrix element `x ↦ ⟪χ, W.φ x ψ⟫` is continuous,
  because `W.φ x = W.U ⟨x, 1⟩ ∘ W.φ 0 ∘ W.U ⟨-x, 1⟩` and the translation
  representation is strongly continuous. Hence the weak smearing integral
  needs no regularity hypothesis on `φ`.
-/

namespace Judge.DeepMindFields

open scoped Real InnerProductSpace Complex ENNReal NNReal
open MeasureTheory SchwartzMap Filter YangMills
open Judge.DeepMindPoincare Judge.DeepMindInvariance Judge.DeepMindSmoothDomain
  Judge.DeepMindHamiltonian

section Pointwise

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- Pure-translation group arithmetic: the inverse of `(a, 1)` is `(-a, 1)`. -/
theorem poincareTransInv (a : Space4) :
    ((⟨a, 1⟩ : Poincare4)⁻¹ = ⟨-a, 1⟩)
    ∧ ((⟨a, 1⟩ * ⟨-a, 1⟩ : Poincare4) = 1)
    ∧ ((⟨-a, 1⟩ * ⟨a, 1⟩ : Poincare4) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext : 1
    · show -Matrix.mulVec ((1 : LorentzMatrix4)⁻¹.1) a = -a
      rw [inv_one]
      show -Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) a = -a
      rw [Matrix.one_mulVec]
    · show ((1 : LorentzMatrix4)⁻¹) = 1
      rw [inv_one]
  · ext : 1
    · show a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (-a) = 0
      rw [Matrix.one_mulVec, add_neg_cancel]
    · show (1 : LorentzMatrix4) * (1 : LorentzMatrix4) = (1 : LorentzMatrix4)
      rw [mul_one]
  · ext : 1
    · show -a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) a = 0
      rw [Matrix.one_mulVec, neg_add_cancel]
    · show (1 : LorentzMatrix4) * (1 : LorentzMatrix4) = (1 : LorentzMatrix4)
      rw [mul_one]

/-- Every unitary of the representation has operator norm at most one. -/
theorem U_norm_le (g : Poincare4) :
    ‖(W.U g : W.H →L[ℂ] W.H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ψ => ?_)
  have h : ‖W.U g ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (W.U g ψ), W.U_unitary g ψ ψ,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hdiff : (‖W.U g ψ‖ - ‖ψ‖) * (‖W.U g ψ‖ + ‖ψ‖) = 0 := by
    have hexp : (‖W.U g ψ‖ - ‖ψ‖) * (‖W.U g ψ‖ + ‖ψ‖)
        = ‖W.U g ψ‖ ^ 2 - ‖ψ‖ ^ 2 := by ring
    rw [hexp, h, sub_self]
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · linarith
  · have h1 := norm_nonneg (W.U g ψ)
    have h2 := norm_nonneg ψ
    linarith

/-- The representation of the inverse is the inverse in the CLM monoid. -/
theorem U_comp_inv (g : Poincare4) :
    (W.U g).comp (W.U g⁻¹) = ContinuousLinearMap.id ℂ W.H
    ∧ (W.U g⁻¹).comp (W.U g) = ContinuousLinearMap.id ℂ W.H := by
  constructor
  · rw [← W.U_mul, show g * g⁻¹ = 1 from mul_inv_cancel g, W.U_one]
  · rw [← W.U_mul, show g⁻¹ * g = 1 from inv_mul_cancel g, W.U_one]

/-- Covariance along translations: `W.φ (a + x) = W.U ⟨a, 1⟩ ∘ W.φ x ∘ W.U ⟨-a, 1⟩`. -/
theorem phi_trans (a x : Space4) :
    W.φ (a + x)
      = (W.U ⟨a, 1⟩).comp ((W.φ x).comp (W.U ⟨-a, 1⟩)) := by
  have hact : YangMills.poincareAct ⟨a, 1⟩ x = a + x := by
    show a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) x = a + x
    rw [Matrix.one_mulVec]
  have hinv := (poincareTransInv a).1
  have hcomp := (U_comp_inv W ⟨a, 1⟩).1
  rw [hinv] at hcomp
  have key : ((W.φ (a + x)).comp (W.U ⟨a, 1⟩)).comp (W.U ⟨-a, 1⟩)
      = (W.U ⟨a, 1⟩).comp ((W.φ x).comp (W.U ⟨-a, 1⟩)) := by
    rw [← hact, ← W.covariant ⟨a, 1⟩ x, ContinuousLinearMap.comp_assoc]
  have hsplit : ((W.φ (a + x)).comp (W.U ⟨a, 1⟩)).comp (W.U ⟨-a, 1⟩)
      = W.φ (a + x) := by
    rw [ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_id]
  rw [← key, hsplit]

/-- The operator norm of the pointwise field is translation invariant. -/
theorem phi_norm (x : Space4) : ‖W.φ x‖ = ‖W.φ 0‖ := by
  have h1 : ∀ a y : Space4, ‖W.φ (a + y)‖ ≤ ‖W.φ y‖ := by
    intro a y
    rw [phi_trans W a y]
    have hu1 := U_norm_le W ⟨a, 1⟩
    have hu2 := U_norm_le W ⟨-a, 1⟩
    calc ‖(W.U ⟨a, 1⟩).comp ((W.φ y).comp (W.U ⟨-a, 1⟩))‖
        ≤ ‖W.U ⟨a, 1⟩‖ * ‖(W.φ y).comp (W.U ⟨-a, 1⟩)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖W.U ⟨a, 1⟩‖ * (‖W.φ y‖ * ‖W.U ⟨-a, 1⟩‖) :=
          mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le (W.φ y) (W.U ⟨-a, 1⟩)) (norm_nonneg _)
      _ ≤ 1 * (‖W.φ y‖ * ‖W.U ⟨-a, 1⟩‖) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ ≤ 1 * (‖W.φ y‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)) zero_le_one
      _ = ‖W.φ y‖ := by simp
  have h2 : ∀ x y : Space4, ‖W.φ x‖ ≤ ‖W.φ y‖ := by
    intro x y
    have := h1 (x - y) y
    rwa [sub_add_cancel] at this
  exact le_antisymm (h2 x 0) (h2 0 x)

/-- The pointwise field applied to a vector, conjugated: the identity that moves
the translation unitary from the ket to the bra. -/
theorem phi_apply_conj (x : Space4) (χ ψ : W.H) :
    ⟪χ, W.φ x ψ⟫_ℂ = ⟪(W.U ⟨-x, 1⟩) χ, W.φ 0 ((W.U ⟨-x, 1⟩) ψ)⟫_ℂ := by
  have hsplit : W.φ x ψ = W.U ⟨x, 1⟩ (W.φ 0 ((W.U ⟨-x, 1⟩) ψ)) := by
    have h := phi_trans W x 0
    have hzero : x + 0 = x := add_zero x
    rw [hzero] at h
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hchi : χ = W.U ⟨x, 1⟩ ((W.U ⟨-x, 1⟩) χ) := by
    rw [← ContinuousLinearMap.comp_apply, ← W.U_mul,
      (poincareTransInv x).2.1, W.U_one, ContinuousLinearMap.id_apply]
  rw [hsplit]
  conv_lhs => rw [hchi]
  rw [W.U_unitary ⟨x, 1⟩ ((W.U ⟨-x, 1⟩) χ) (W.φ 0 ((W.U ⟨-x, 1⟩) ψ))]

/-- Every matrix element of the pointwise field is a continuous function of the
spacetime point. -/
theorem phi_matrix_cont (χ ψ : W.H) :
    Continuous (fun x : Space4 => ⟪χ, W.φ x ψ⟫_ℂ) := by
  have hrep : (fun x : Space4 => ⟪χ, W.φ x ψ⟫_ℂ)
      = fun x => ⟪(W.U ⟨-x, 1⟩) χ, W.φ 0 ((W.U ⟨-x, 1⟩) ψ)⟫_ℂ :=
    funext (fun x => phi_apply_conj W x χ ψ)
  rw [hrep]
  refine Continuous.inner ?_ ?_
  · have h1 : Continuous (fun x : Space4 => (W.U ⟨-x, 1⟩) χ) :=
      (W.U_trans_cont χ).comp continuous_neg
    exact h1
  · have h2 : Continuous (fun x : Space4 => W.φ 0 ((W.U ⟨-x, 1⟩) ψ)) :=
      (W.φ 0).cont.comp ((W.U_trans_cont ψ).comp continuous_neg)
    exact h2

end Pointwise

/-! ### Smeared fields

The pointwise field is smeared against Schwartz test functions. The transport
`coordsSpace` identifies the raw product `Space4` with the DeepMind
`MinkowskiSpace`, `testSpace` moves test functions across it, and `fieldOpRaw`
integrates the pointwise field against a test function in the strong operator
sense (a Bochner integral of vectors `W.φ x ψ`). -/

section Smeared

open DMYangMills

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- Strong-operator continuity of the pointwise field: for every vector `ψ`,
the orbit `x ↦ W.φ x ψ` is continuous on spacetime. -/
theorem phi_apply_cont (ψ : W.H) : Continuous (fun x : Space4 => W.φ x ψ) := by
  set A : Space4 → W.H := fun x => W.φ 0 ((W.U ⟨-x, 1⟩) ψ) with hAdef
  have hAx : ∀ x : Space4, W.φ x ψ = W.U ⟨x, 1⟩ (A x) := by
    intro x
    have h := phi_trans W x 0
    rw [add_zero] at h
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, hAdef]
  have hAcont : Continuous A := (W.φ 0).cont.comp ((W.U_trans_cont ψ).comp continuous_neg)
  have hUle : ∀ (g : Poincare4) (v : W.H), ‖W.U g v‖ ≤ ‖v‖ := by
    intro g v
    have h1 := ContinuousLinearMap.le_opNorm (W.U g) v
    have h2 := U_norm_le W g
    calc ‖W.U g v‖ ≤ ‖W.U g‖ * ‖v‖ := h1
      _ ≤ ‖v‖ := (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)).trans_eq (one_mul _)
  refine continuous_iff_continuousAt.mpr (fun x₀ => ?_)
  have key : ∀ x : Space4, dist (W.φ x ψ) (W.φ x₀ ψ)
      ≤ ‖A x - A x₀‖ + ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖ := by
    intro x
    calc dist (W.φ x ψ) (W.φ x₀ ψ) = ‖W.φ x ψ - W.φ x₀ ψ‖ := dist_eq_norm _ _
      _ = ‖W.U ⟨x, 1⟩ (A x) - W.U ⟨x₀, 1⟩ (A x₀)‖ := by rw [hAx x, hAx x₀]
      _ = ‖(W.U ⟨x, 1⟩ (A x) - W.U ⟨x, 1⟩ (A x₀))
            + (W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀))‖ := by congr 1; abel
      _ ≤ ‖W.U ⟨x, 1⟩ (A x) - W.U ⟨x, 1⟩ (A x₀)‖
            + ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖ := norm_add_le _ _
      _ = ‖W.U ⟨x, 1⟩ (A x - A x₀)‖
            + ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖ := by rw [map_sub]
      _ ≤ ‖A x - A x₀‖ + ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖ :=
          add_le_add (hUle ⟨x, 1⟩ _) le_rfl
  have hzero1 : Filter.Tendsto (fun x => ‖A x - A x₀‖) (nhds x₀) (nhds 0) := by
    have h : Filter.Tendsto (fun x => ‖A x - A x₀‖) (nhds x₀)
        (nhds ((fun x => ‖A x - A x₀‖) x₀)) :=
      (Continuous.norm (hAcont.sub continuous_const)).tendsto x₀
    rwa [show ((fun x => ‖A x - A x₀‖) x₀ : ℝ) = 0 from by simp] at h
  have hzero2 : Filter.Tendsto
      (fun x => ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖) (nhds x₀) (nhds 0) := by
    have h : Filter.Tendsto
        (fun x => ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖) (nhds x₀)
        (nhds ((fun x => ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖) x₀)) :=
      (Continuous.norm ((W.U_trans_cont (A x₀)).sub continuous_const)).tendsto x₀
    rwa [show ((fun x => ‖W.U ⟨x, 1⟩ (A x₀) - W.U ⟨x₀, 1⟩ (A x₀)‖) x₀ : ℝ) = 0 from
      by simp] at h
  have h1 : Filter.Tendsto (fun x => dist (W.φ x ψ) (W.φ x₀ ψ)) (nhds x₀) (nhds 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun x => key x)
      (by simpa using hzero1.add hzero2)
  exact tendsto_iff_dist_tendsto_zero.mpr h1

/-- The canonical continuous linear identification of the raw product `Space4`
with the DeepMind `MinkowskiSpace`. -/
noncomputable def coordsSpace : Space4 ≃L[ℝ] MinkowskiSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm

lemma coordsSpace_norm_ge (x : Space4) : ‖x‖ ≤ ‖(coordsSpace x : MinkowskiSpace)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => ?_)
  exact PiLp.norm_apply_le (coordsSpace x) i

/-- Transport of Schwartz test functions from Minkowski space to `Space4`. -/
noncomputable def testSpace (f : SchwartzMap MinkowskiSpace ℂ) : SchwartzMap Space4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordsSpace f

lemma testSpace_apply (f : SchwartzMap MinkowskiSpace ℂ) (x : Space4) :
    testSpace f x = f (coordsSpace x) := rfl

lemma testSpace_seminorm_le (f : SchwartzMap MinkowskiSpace ℂ) :
    SchwartzMap.seminorm ℝ 0 0 (testSpace f) ≤ SchwartzMap.seminorm ℝ 0 0 f
    ∧ SchwartzMap.seminorm ℝ 5 0 (testSpace f) ≤ SchwartzMap.seminorm ℝ 5 0 f := by
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f :=
    le_trans (norm_nonneg (f 0)) (SchwartzMap.norm_le_seminorm ℝ f 0)
  have h5 : 0 ≤ SchwartzMap.seminorm ℝ 5 0 f := by
    have := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 5 0
    simpa using le_trans (by positivity) this
  constructor
  · refine SchwartzMap.seminorm_le_bound ℝ 0 0 _ h0 (fun x => ?_)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, testSpace_apply]
    exact SchwartzMap.norm_le_seminorm ℝ f _
  · refine SchwartzMap.seminorm_le_bound ℝ 5 0 _ h5 (fun x => ?_)
    rw [norm_iteratedFDeriv_zero, testSpace_apply]
    have hnorm : ‖x‖ ≤ ‖(coordsSpace x : MinkowskiSpace)‖ := coordsSpace_norm_ge x
    calc ‖x‖ ^ 5 * ‖f (coordsSpace x)‖
        ≤ ‖(coordsSpace x : MinkowskiSpace)‖ ^ 5 * ‖f (coordsSpace x)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hnorm 5) (norm_nonneg _)
      _ ≤ SchwartzMap.seminorm ℝ 5 0 f := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 5 _

/-- Translations of `Space4` have temperate growth. -/
theorem transHasTemperateGrowth (a : Space4) :
    Function.HasTemperateGrowth (fun y : Space4 => y + a) := by
  refine Function.HasTemperateGrowth.of_fderiv (k := 1) (C := ‖a‖ + 1) ?_ ?_ ?_
  · have h1 : ∀ x : Space4, fderiv ℝ (fun y : Space4 => y + a) x
        = (ContinuousLinearMap.id ℝ Space4 : Space4 →L[ℝ] Space4) := by
      intro x
      simp [fderiv_add_const, fderiv_id]
    have h2 : fderiv ℝ (fun y : Space4 => y + a)
        = fun _ => (ContinuousLinearMap.id ℝ Space4 : Space4 →L[ℝ] Space4) := funext h1
    rw [h2]
    exact Function.HasTemperateGrowth.const _
  · exact differentiable_id.add (differentiable_const a)
  · intro y
    calc ‖y + a‖ ≤ ‖y‖ + ‖a‖ := norm_add_le _ _
      _ ≤ (‖a‖ + 1) * (1 + ‖y‖) ^ 1 := by
          rw [pow_one]
          have ha : 0 ≤ ‖a‖ := norm_nonneg a
          have hy : 0 ≤ ‖y‖ := norm_nonneg y
          nlinarith [norm_add_le y a, mul_nonneg ha hy]

/-- Translations of `Space4` are antilipschitz. -/
theorem transAntilipschitz (a : Space4) : AntilipschitzWith 1 (fun y : Space4 => y - a) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
  refine ENNReal.coe_mono ?_
  calc ‖x - y‖ = ‖(x - a) - (y - a)‖ := by congr 1; abel
    _ ≤ (1 : ℝ) * ‖(x - a) - (y - a)‖ := by rw [one_mul]

/-- Translation of a test function on `Space4` by the vector `-a`. -/
noncomputable def shiftTest (a : Space4) (g : SchwartzMap Space4 ℂ) : SchwartzMap Space4 ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (transHasTemperateGrowth (-a)) (transAntilipschitz a) g

lemma shiftTest_apply (a : Space4) (g : SchwartzMap Space4 ℂ) :
    shiftTest a g = fun y : Space4 => g (y - a) := rfl

/-- Bochner integrability of the smeared-field integrand. -/
theorem fieldOpIntegrand_integrable (g : SchwartzMap Space4 ℂ) (ψ : W.H) :
    Integrable (fun x : Space4 => g x • W.φ x ψ) := by
  have haes : AEStronglyMeasurable (fun x : Space4 => g x • W.φ x ψ) :=
    (g.continuous.smul (phi_apply_cont W ψ)).aestronglyMeasurable
  refine ⟨haes, ?_⟩
  have hbound : ∀ x : Space4, ‖g x • W.φ x ψ‖ ≤ (‖W.φ 0‖ * ‖ψ‖) * ‖g x‖ := by
    intro x
    calc ‖g x • W.φ x ψ‖ = ‖g x‖ * ‖W.φ x ψ‖ := norm_smul _ _
      _ ≤ ‖g x‖ * (‖W.φ x‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖g x‖ * (‖W.φ 0‖ * ‖ψ‖) := by rw [phi_norm]
      _ = (‖W.φ 0‖ * ‖ψ‖) * ‖g x‖ := mul_comm _ _
  have hg : Integrable (fun x : Space4 => ‖g x‖) := SchwartzMap.integrable g |>.norm
  have hc : Integrable (fun x : Space4 => (‖W.φ 0‖ * ‖ψ‖) * ‖g x‖) := hg.const_mul _
  exact HasFiniteIntegral.mono' hc.hasFiniteIntegral (Eventually.of_forall hbound)

/-- The smeared field operator attached to a test function on `Space4`: the
strong-operator Bochner integral of the pointwise field against `g`. -/
noncomputable def fieldOpRaw (g : SchwartzMap Space4 ℂ) : W.H →ₗ[ℂ] W.H where
  toFun ψ := ∫ x : Space4, g x • W.φ x ψ
  map_add' := by
    intro ψ χ
    rw [← integral_add (fieldOpIntegrand_integrable W g ψ)
      (fieldOpIntegrand_integrable W g χ)]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    simp only [map_add, smul_add]
  map_smul' := by
    intro c ψ
    have hint := fieldOpIntegrand_integrable W g (c • ψ)
    have e1 : (fun x : Space4 => g x • W.φ x (c • ψ))
        = (fun x => (c * g x) • W.φ x ψ) := by
      funext x
      rw [map_smul, smul_smul, mul_comm]
    have e2 : (fun x : Space4 => (c * g x) • W.φ x ψ)
        = fun x : Space4 => c • (g x • W.φ x ψ) := by
      funext x
      rw [smul_smul, mul_comm]
    rw [e1, e2, integral_smul, RingHom.id_apply]

lemma fieldOpRaw_apply (g : SchwartzMap Space4 ℂ) (ψ : W.H) :
    fieldOpRaw W g ψ = ∫ x : Space4, g x • W.φ x ψ := rfl

/-- The smeared field against a test function, in the sesquilinear form the
DeepMind checklist uses: `⟪χ, smeared g ψ⟫ = ∫ g x * ⟪χ, φ x ψ⟫`. -/
theorem fieldOpRaw_apply' (g : SchwartzMap Space4 ℂ) (ψ χ : W.H) :
    ⟪χ, fieldOpRaw W g ψ⟫_ℂ = ∫ x : Space4, g x * ⟪χ, W.φ x ψ⟫_ℂ := by
  rw [fieldOpRaw_apply, ← integral_inner (fieldOpIntegrand_integrable W g ψ) χ]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  simp only [inner_smul_right]

/-- The sesquilinear form in the conjugated slot. -/
theorem fieldOpRaw_apply_symm (g : SchwartzMap Space4 ℂ) (ψ χ : W.H) :
    ⟪fieldOpRaw W g ψ, χ⟫_ℂ = ∫ x : Space4, (star (g x)) * ⟪W.φ x ψ, χ⟫_ℂ := by
  calc ⟪fieldOpRaw W g ψ, χ⟫_ℂ = (starRingEnd ℂ) ⟪χ, fieldOpRaw W g ψ⟫_ℂ := by
          rw [inner_conj_symm]
    _ = (starRingEnd ℂ) (∫ x : Space4, g x * ⟪χ, W.φ x ψ⟫_ℂ) := by
          rw [fieldOpRaw_apply']
    _ = ∫ x : Space4, (starRingEnd ℂ) (g x * ⟪χ, W.φ x ψ⟫_ℂ) := integral_conj.symm
    _ = ∫ x : Space4, (star (g x)) * ⟪W.φ x ψ, χ⟫_ℂ := by
          refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
          show (starRingEnd ℂ) (g x * ⟪χ, W.φ x ψ⟫_ℂ) = star (g x) * ⟪W.φ x ψ, χ⟫_ℂ
          rw [map_mul (starRingEnd ℂ), inner_conj_symm]
          rfl

/-- Temperedness of the smeared field with decay-seminorm certificate: the
matrix element is controlled by the `L¹`-mass of the test function, which the
Schwartz decay seminorms bound uniformly. -/
theorem fieldOpRaw_tempered (g : SchwartzMap Space4 ℂ) (ψ χ : W.H) :
    ‖⟪χ, fieldOpRaw W g ψ⟫_ℂ‖ ≤
      ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ *
        (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g) *
          (∫ y : Space4, (1 + ‖y‖) ^ (-(5 : ℝ)))) := by
  have hgnorm : ∀ x : Space4, ‖g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 g :=
    fun x => SchwartzMap.norm_le_seminorm ℝ g x
  have hgpow : ∀ x : Space4, ‖x‖ ^ 5 * ‖g x‖ ≤ SchwartzMap.seminorm ℝ 5 0 g :=
    fun x => SchwartzMap.norm_pow_mul_le_seminorm ℝ g 5 x
  have hint : ∫ x : Space4, ‖g x‖
      ≤ 2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g)
        * (∫ y : Space4, (1 + ‖y‖) ^ (-(5 : ℝ))) := by
    have hdecay : ∀ x : Space4, ‖g x‖
        ≤ 2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g)
          * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
      intro x
      have h := pow_mul_le_of_le_of_pow_mul_le (x := ‖x‖) (f := ‖g x‖) (k := 0) (l := 5)
        (norm_nonneg _) (norm_nonneg _) (hgnorm x) (hgpow x)
      rwa [pow_zero, one_mul] at h
    have hint2 : Integrable (fun y : Space4 => (1 + ‖y‖) ^ (-(5 : ℝ))) :=
      integrable_one_add_norm (by norm_num)
    have hintb : Integrable (fun y : Space4 =>
        (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g))
          * (1 + ‖y‖) ^ (-(5 : ℝ))) := hint2.const_mul _
    calc ∫ x : Space4, ‖g x‖
        ≤ ∫ y : Space4, (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g
            + SchwartzMap.seminorm ℝ 5 0 g) * (1 + ‖y‖) ^ (-(5 : ℝ))) :=
          integral_mono_of_nonneg (Eventually.of_forall (fun x => norm_nonneg (g x))) hintb
            (Eventually.of_forall hdecay)
      _ = (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g))
            * (∫ y : Space4, (1 + ‖y‖) ^ (-(5 : ℝ))) := integral_const_mul _ _
  have h1 : ‖⟪χ, fieldOpRaw W g ψ⟫_ℂ‖
      ≤ ∫ x : Space4, ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖ := by
    rw [fieldOpRaw_apply']
    exact norm_integral_le_integral_norm _
  have hintE : ∫ x : Space4, ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖
      ≤ ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ * (∫ x : Space4, ‖g x‖) := by
    have hintg : Integrable (fun x : Space4 => ‖g x‖) := SchwartzMap.integrable g |>.norm
    have hintb : Integrable (fun x : Space4 => (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖) :=
      hintg.const_mul _
    have hbound : ∀ x : Space4, ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖
        ≤ (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖ := by
      intro x
      have e3 : ‖W.φ x ψ‖ ≤ ‖W.φ 0‖ * ‖ψ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [phi_norm W x])
      have hcs : ‖⟪χ, W.φ x ψ⟫_ℂ‖ ≤ ‖χ‖ * ‖W.φ x ψ‖ := norm_inner_le_norm _ _
      calc ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖ = ‖g x‖ * ‖⟪χ, W.φ x ψ⟫_ℂ‖ := norm_mul _ _
        _ ≤ ‖g x‖ * (‖χ‖ * ‖W.φ x ψ‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ ≤ ‖g x‖ * (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (norm_nonneg _))
                (norm_nonneg _)
        _ = (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖ := mul_comm _ _
    have haesE : AEStronglyMeasurable (fun x : Space4 => ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖) :=
      (Continuous.norm (Continuous.mul g.continuous (phi_matrix_cont W χ ψ))).aestronglyMeasurable
    have hint' : Integrable (fun x : Space4 => ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖) :=
      ⟨haesE, (HasFiniteIntegral.mono' hintb.hasFiniteIntegral
        (Eventually.of_forall hbound) : HasFiniteIntegral
          (fun x : Space4 => g x * ⟪χ, W.φ x ψ⟫_ℂ)).norm⟩
    have step1 : ∫ x : Space4, ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖
        ≤ ∫ x : Space4, (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hintb ?_
      exact Eventually.of_forall hbound
    have step2 : ∫ x : Space4, (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖
        = (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * (∫ x : Space4, ‖g x‖) := integral_const_mul _ _
    have step3 : (‖χ‖ * (‖W.φ 0‖ * ‖ψ‖)) * (∫ x : Space4, ‖g x‖)
        = ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ * (∫ x : Space4, ‖g x‖) := by ring
    exact step1.trans (le_of_eq (step2.trans step3))
  calc ‖⟪χ, fieldOpRaw W g ψ⟫_ℂ‖
      ≤ ∫ x : Space4, ‖g x * ⟪χ, W.φ x ψ⟫_ℂ‖ := h1
    _ ≤ ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ * (∫ x : Space4, ‖g x‖) := hintE
    _ ≤ ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ * (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g
          + SchwartzMap.seminorm ℝ 5 0 g) * (∫ y : Space4, (1 + ‖y‖) ^ (-(5 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)

/-! ### Covariance and locality

Translation covariance: pulling the test function back by a translation
conjugates the smeared operator by the translation unitaries. Locality: smeared
fields with spacelike separated supports commute, by Fubini over the double
integral and the pointwise local commutation `W.local_comm`. -/

/-- Joint strong-operator continuity of the pointwise field: `(x, u) ↦ W.φ x u`
is continuous on `Space4 × W.H`. -/
theorem phi_apply_jointCont :
    Continuous (fun p : Space4 × W.H => W.φ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr (fun p₀ => ?_)
  obtain ⟨x₀, u₀⟩ := p₀
  have key : ∀ p : Space4 × W.H,
      dist (W.φ p.1 p.2) (W.φ x₀ u₀)
        ≤ ‖W.φ 0‖ * ‖p.2 - u₀‖ + ‖W.φ p.1 u₀ - W.φ x₀ u₀‖ := by
    intro p
    calc dist (W.φ p.1 p.2) (W.φ x₀ u₀) = ‖W.φ p.1 p.2 - W.φ x₀ u₀‖ := dist_eq_norm _ _
      _ = ‖W.φ p.1 (p.2 - u₀) + (W.φ p.1 u₀ - W.φ x₀ u₀)‖ := by
            congr 1
            rw [map_sub]
            abel
      _ ≤ ‖W.φ p.1 (p.2 - u₀)‖ + ‖W.φ p.1 u₀ - W.φ x₀ u₀‖ := norm_add_le _ _
      _ ≤ ‖W.φ 0‖ * ‖p.2 - u₀‖ + ‖W.φ p.1 u₀ - W.φ x₀ u₀‖ :=
            add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [phi_norm])) le_rfl
  have hA : Continuous (fun p : Space4 × W.H => ‖W.φ 0‖ * ‖p.2 - u₀‖) :=
    continuous_const.mul ((continuous_snd.sub continuous_const).norm)
  have hB : Continuous (fun p : Space4 × W.H => ‖W.φ p.1 u₀ - W.φ x₀ u₀‖) :=
    Continuous.norm (((phi_apply_cont W u₀).comp continuous_fst).sub continuous_const)
  have hz1 : Filter.Tendsto (fun p : Space4 × W.H => ‖W.φ 0‖ * ‖p.2 - u₀‖)
      (nhds (x₀, u₀)) (nhds 0) := by
    have h : Filter.Tendsto (fun p : Space4 × W.H => ‖W.φ 0‖ * ‖p.2 - u₀‖)
        (nhds (x₀, u₀)) (nhds (‖W.φ 0‖ * ‖u₀ - u₀‖)) := by
      simpa using hA.tendsto (x₀, u₀)
    rwa [show (‖W.φ 0‖ * ‖u₀ - u₀‖ : ℝ) = 0 from by simp] at h
  have hz2 : Filter.Tendsto (fun p : Space4 × W.H => ‖W.φ p.1 u₀ - W.φ x₀ u₀‖)
      (nhds (x₀, u₀)) (nhds 0) := by
    have h : Filter.Tendsto (fun p : Space4 × W.H => ‖W.φ p.1 u₀ - W.φ x₀ u₀‖)
        (nhds (x₀, u₀)) (nhds (‖W.φ x₀ u₀ - W.φ x₀ u₀‖)) := by
      simpa using hB.tendsto (x₀, u₀)
    rwa [show (‖W.φ x₀ u₀ - W.φ x₀ u₀‖ : ℝ) = 0 from by rw [sub_self, norm_zero]] at h
  have h1 : Filter.Tendsto (fun p : Space4 × W.H => dist (W.φ p.1 p.2) (W.φ x₀ u₀))
      (nhds (x₀, u₀)) (nhds 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun p => key p) (by simpa using hz1.add hz2)
  exact tendsto_iff_dist_tendsto_zero.mpr h1

/-- Joint continuity of the double matrix element
`(x, y) ↦ ⟪χ, W.φ x (W.φ y ψ)⟫`. -/
theorem phi_matrix2_cont (χ ψ : W.H) :
    Continuous (fun p : Space4 × Space4 => ⟪χ, W.φ p.1 (W.φ p.2 ψ)⟫_ℂ) := by
  have h1 : Continuous (fun p : Space4 × Space4 => W.φ p.2 ψ) :=
    (phi_apply_cont W ψ).comp continuous_snd
  have h2 : Continuous (fun p : Space4 × Space4 => W.φ p.1 (W.φ p.2 ψ)) :=
    (phi_apply_jointCont W).comp (continuous_fst.prodMk h1)
  exact continuous_const.inner h2

/-- Pointwise local commutation of matrix elements at spacelike separation. -/
theorem phi_matrix_local (χ ψ : W.H) (x y : Space4) (hs : minkowskiSq (x - y) < 0) :
    ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ = ⟪χ, W.φ y (W.φ x ψ)⟫_ℂ := by
  rw [show W.φ x (W.φ y ψ) = ((W.φ x).comp (W.φ y)) ψ from rfl,
    show W.φ y (W.φ x ψ) = ((W.φ y).comp (W.φ x)) ψ from rfl,
    W.local_comm x y hs]

/-- Pointwise vanishing of the commutator integrand: at every pair `(x, y)` the
coefficient `g x * h y` kills the commutator matrix element. -/
theorem phi_matrix_local_mul (g h : SchwartzMap Space4 ℂ) (χ ψ : W.H)
    (hsep : ∀ x y : Space4, g x ≠ 0 → h y ≠ 0 → minkowskiSq (x - y) < 0)
    (x y : Space4) :
    g x * h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ = g x * h y * ⟪χ, W.φ y (W.φ x ψ)⟫_ℂ := by
  by_cases hs : minkowskiSq (x - y) < 0
  · rw [phi_matrix_local W χ ψ x y hs]
  · by_cases hg : g x = 0
    · simp [hg]
    · by_cases hh : h y = 0
      · simp [hh]
      · exact absurd (hsep x y hg hh) hs

/-- Integrability of the smeared integrand against an auxiliary operator. -/
theorem fieldOpIntegrand_clm_integrable (g : SchwartzMap Space4 ℂ) (ψ : W.H)
    (A : W.H →L[ℂ] W.H) :
    Integrable (fun x : Space4 => g x • A (W.φ x ψ)) := by
  have haes : AEStronglyMeasurable (fun x : Space4 => g x • A (W.φ x ψ)) :=
    (g.continuous.smul (A.cont.comp (phi_apply_cont W ψ))).aestronglyMeasurable
  refine ⟨haes, ?_⟩
  have hbound : ∀ x : Space4, ‖g x • A (W.φ x ψ)‖ ≤ (‖A‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖ := by
    intro x
    calc ‖g x • A (W.φ x ψ)‖ = ‖g x‖ * ‖A (W.φ x ψ)‖ := norm_smul _ _
      _ ≤ ‖g x‖ * (‖A‖ * ‖W.φ x ψ‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖g x‖ * (‖A‖ * (‖W.φ 0‖ * ‖ψ‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [phi_norm]))
              (norm_nonneg _)) (norm_nonneg _)
      _ = (‖A‖ * (‖W.φ 0‖ * ‖ψ‖)) * ‖g x‖ := by ring
  have hg : Integrable (fun x : Space4 => ‖g x‖) := SchwartzMap.integrable g |>.norm
  exact HasFiniteIntegral.mono' (hg.const_mul _).hasFiniteIntegral
    (Eventually.of_forall hbound)

/-- A continuous linear map pulls through the smeared field in matrix
elements. -/
theorem phi_apply_fieldOpRaw (g : SchwartzMap Space4 ℂ) (ψ χ : W.H)
    (A : W.H →L[ℂ] W.H) :
    ⟪χ, A (fieldOpRaw W g ψ)⟫_ℂ = ∫ x : Space4, g x * ⟪χ, A (W.φ x ψ)⟫_ℂ := by
  have hint := fieldOpIntegrand_integrable W g ψ
  have hstep : A (fieldOpRaw W g ψ) = ∫ x : Space4, g x • A (W.φ x ψ) := by
    calc A (fieldOpRaw W g ψ) = A (∫ x : Space4, g x • W.φ x ψ) := by rw [fieldOpRaw_apply]
      _ = ∫ x : Space4, A (g x • W.φ x ψ) :=
            (ContinuousLinearMap.integral_comp_comm A hint).symm
      _ = ∫ x : Space4, g x • A (W.φ x ψ) := by
            refine integral_congr_ae (Eventually.of_forall ?_)
            intro x
            show A (g x • W.φ x ψ) = g x • A (W.φ x ψ)
            rw [map_smul]
  rw [hstep, ← integral_inner (fieldOpIntegrand_clm_integrable W g ψ A) χ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_smul_right]

/-- Matrix element of a composition of smeared fields as a double integral. -/
theorem fieldOpRaw_comp_apply (g h : SchwartzMap Space4 ℂ) (ψ χ : W.H) :
    ⟪χ, fieldOpRaw W g (fieldOpRaw W h ψ)⟫_ℂ
      = ∫ x : Space4, g x * (∫ y : Space4, h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ) := by
  rw [fieldOpRaw_apply']
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro x
  show g x * ⟪χ, W.φ x (fieldOpRaw W h ψ)⟫_ℂ
      = g x * (∫ y : Space4, h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
  rw [phi_apply_fieldOpRaw W h ψ χ (W.φ x)]

/-- Integrability of the double commutator integrand on the product space. -/
theorem fieldOpDouble_integrable (g h : SchwartzMap Space4 ℂ) (ψ χ : W.H) :
    Integrable
      (fun z : Space4 × Space4 =>
        g z.1 * h z.2 * ⟪χ, W.φ z.1 (W.φ z.2 ψ)⟫_ℂ) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun z : Space4 × Space4 =>
        g z.1 * h z.2 * ⟪χ, W.φ z.1 (W.φ z.2 ψ)⟫_ℂ) (volume.prod volume) :=
    (Continuous.mul (Continuous.mul (g.continuous.comp continuous_fst)
      (h.continuous.comp continuous_snd)) (phi_matrix2_cont W χ ψ)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hg : Integrable (fun x : Space4 => ‖g x‖) := SchwartzMap.integrable g |>.norm
  have hh : Integrable (fun y : Space4 => ‖h y‖) := SchwartzMap.integrable h |>.norm
  have hD : Integrable
      (fun z : Space4 × Space4 =>
        (‖χ‖ * (‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖))) * (‖g z.1‖ * ‖h z.2‖))
      (volume.prod volume) := (hg.mul_prod hh).const_mul _
  have hV : ∀ z : Space4 × Space4,
      ‖W.φ z.1 (W.φ z.2 ψ)‖ ≤ ‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖) := by
    intro z
    calc ‖W.φ z.1 (W.φ z.2 ψ)‖ ≤ ‖W.φ z.1‖ * ‖W.φ z.2 ψ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖W.φ 0‖ * ‖W.φ z.2 ψ‖ := by rw [phi_norm]
      _ ≤ ‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [phi_norm]))
            (norm_nonneg _)
  have hbound : ∀ z : Space4 × Space4,
      ‖g z.1 * h z.2 * ⟪χ, W.φ z.1 (W.φ z.2 ψ)⟫_ℂ‖
        ≤ (‖χ‖ * (‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖))) * (‖g z.1‖ * ‖h z.2‖) := by
    intro z
    calc ‖g z.1 * h z.2 * ⟪χ, W.φ z.1 (W.φ z.2 ψ)⟫_ℂ‖
        = ‖g z.1‖ * ‖h z.2‖ * ‖⟪χ, W.φ z.1 (W.φ z.2 ψ)⟫_ℂ‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖g z.1‖ * ‖h z.2‖ * (‖χ‖ * ‖W.φ z.1 (W.φ z.2 ψ)‖) :=
          mul_le_mul_of_nonneg_left
            (norm_inner_le_norm χ (W.φ z.1 (W.φ z.2 ψ)))
            (mul_nonneg (norm_nonneg (g z.1)) (norm_nonneg (h z.2)))
      _ ≤ ‖g z.1‖ * ‖h z.2‖ * (‖χ‖ * (‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hV z) (norm_nonneg χ))
            (mul_nonneg (norm_nonneg (g z.1)) (norm_nonneg (h z.2)))
      _ = (‖χ‖ * (‖W.φ 0‖ * (‖W.φ 0‖ * ‖ψ‖))) * (‖g z.1‖ * ‖h z.2‖) := by ring
  exact HasFiniteIntegral.mono' hD.hasFiniteIntegral (Eventually.of_forall hbound)

/-- Fubini with a pointwise transposed identification. -/
theorem doubleIntegralSwapCongr {F G : Space4 → Space4 → ℂ}
    (hF : Integrable (fun z : Space4 × Space4 => F z.1 z.2) (volume.prod volume))
    (h : ∀ x y : Space4, F y x = G x y) :
    ∫ x : Space4, ∫ y : Space4, F x y = ∫ x : Space4, ∫ y : Space4, G x y := by
  rw [integral_integral_swap hF]
  exact integral_congr_ae
    (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => h x y))

/-- The two compositions of smeared fields have equal matrix elements: the
double integrand is pointwise symmetric wherever its coefficient survives. -/
theorem fieldOpRaw_comp_swap (g h : SchwartzMap Space4 ℂ) (ψ χ : W.H)
    (hsep : ∀ x y : Space4, g x ≠ 0 → h y ≠ 0 → minkowskiSq (x - y) < 0) :
    ∫ x : Space4, g x * (∫ y : Space4, h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
      = ∫ x : Space4, h x * (∫ y : Space4, g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ) := by
  have eA : ∫ x : Space4, g x * (∫ y : Space4, h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
      = ∫ x : Space4, ∫ y : Space4, g x * h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ := by
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro x
    show g x * (∫ y : Space4, h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
        = ∫ y : Space4, g x * h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y : Space4 => ?_)
    exact (mul_assoc (g x) (h y) (⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)).symm
  have eB : ∫ x : Space4, h x * (∫ y : Space4, g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
      = ∫ x : Space4, ∫ y : Space4, h x * g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ := by
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro x
    show h x * (∫ y : Space4, g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
        = ∫ y : Space4, h x * g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y : Space4 => ?_)
    exact (mul_assoc (h x) (g y) (⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)).symm
  have hpt : ∀ x y : Space4,
      g y * h x * ⟪χ, W.φ y (W.φ x ψ)⟫_ℂ = h x * g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ := by
    intro x y
    rw [phi_matrix_local_mul W g h χ ψ hsep y x]
    ring
  exact eA.trans ((doubleIntegralSwapCongr
    (F := fun x y => g x * h y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
    (G := fun x y => h x * g y * ⟪χ, W.φ x (W.φ y ψ)⟫_ℂ)
    (fieldOpDouble_integrable W g h ψ χ) hpt).trans eB.symm)

/-- Integrability of the shifted smeared integrand. -/
theorem fieldOpIntegrand_shift_integrable (a : Space4) (g : SchwartzMap Space4 ℂ)
    (ψ : W.H) :
    Integrable (fun y : Space4 => g y • W.φ (y - a) ψ) := by
  have haes : AEStronglyMeasurable (fun y : Space4 => g y • W.φ (y - a) ψ) :=
    (g.continuous.smul
      ((phi_apply_cont W ψ).comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  refine ⟨haes, ?_⟩
  have hbound : ∀ y : Space4, ‖g y • W.φ (y - a) ψ‖ ≤ (‖W.φ 0‖ * ‖ψ‖) * ‖g y‖ := by
    intro y
    calc ‖g y • W.φ (y - a) ψ‖ = ‖g y‖ * ‖W.φ (y - a) ψ‖ := norm_smul _ _
      _ ≤ ‖g y‖ * (‖W.φ (y - a)‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖g y‖ * (‖W.φ 0‖ * ‖ψ‖) := by rw [phi_norm]
      _ = (‖W.φ 0‖ * ‖ψ‖) * ‖g y‖ := mul_comm _ _
  have hg : Integrable (fun y : Space4 => ‖g y‖) := SchwartzMap.integrable g |>.norm
  exact HasFiniteIntegral.mono' (hg.const_mul _).hasFiniteIntegral
    (Eventually.of_forall hbound)

/-- Translation covariance of the smeared field:
`O(g ∘ (· + a)) = U⟨-a, 1⟩ O(g) U⟨a, 1⟩`. -/
theorem fieldOpRaw_covariant (a : Space4) (g : SchwartzMap Space4 ℂ) :
    fieldOpRaw W (shiftTest (-a) g)
      = ((W.U ⟨-a, 1⟩ : W.H →ₗ[ℂ] W.H).comp
          ((fieldOpRaw W g).comp (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H))) := by
  ext ψ
  have hR : (W.U ⟨-a, 1⟩) (fieldOpRaw W g ((W.U ⟨a, 1⟩) ψ))
      = ∫ y : Space4, g y • W.φ (y - a) ψ := by
    rw [fieldOpRaw_apply, ← ContinuousLinearMap.integral_comp_comm
      (W.U ⟨-a, 1⟩) (fieldOpIntegrand_integrable W g ((W.U ⟨a, 1⟩) ψ))]
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro y
    show (W.U ⟨-a, 1⟩) (g y • W.φ y ((W.U ⟨a, 1⟩) ψ)) = g y • W.φ (y - a) ψ
    rw [map_smul]
    have hcov := W.covariant ⟨-a, 1⟩ y
    have hact : YangMills.poincareAct ⟨-a, 1⟩ y = y - a := by
      show -a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) y = y - a
      rw [Matrix.one_mulVec]
      abel
    rw [hact] at hcov
    have e : ((W.U ⟨-a, 1⟩).comp (W.φ y)) ((W.U ⟨a, 1⟩) ψ) = W.φ (y - a) ψ := by
      rw [hcov, ContinuousLinearMap.comp_apply]
      congr 1
      rw [← ContinuousLinearMap.comp_apply, ← W.U_mul, (poincareTransInv a).2.2,
        W.U_one, ContinuousLinearMap.id_apply]
    exact congrArg (fun v => g y • v) e
  have hmp : MeasurePreserving (fun x : Space4 => x + a) volume volume :=
    measurePreserving_add_right volume a
  have hemb : MeasurableEmbedding (fun x : Space4 => x + a) :=
    (Homeomorph.addRight a).measurableEmbedding
  calc fieldOpRaw W (shiftTest (-a) g) ψ
      = ∫ x : Space4, shiftTest (-a) g x • W.φ x ψ := rfl
    _ = ∫ x : Space4, g (x + a) • W.φ x ψ := by
          refine integral_congr_ae (Eventually.of_forall ?_)
          intro x
          show shiftTest (-a) g x • W.φ x ψ = g (x + a) • W.φ x ψ
          simp only [shiftTest_apply, sub_eq_add_neg, neg_neg]
    _ = ∫ x : Space4, (fun y : Space4 => g y • W.φ (y - a) ψ) (x + a) := by
          refine integral_congr_ae (Eventually.of_forall ?_)
          intro x
          show g (x + a) • W.φ x ψ = g (x + a) • W.φ (x + a - a) ψ
          rw [add_sub_cancel_right]
    _ = ∫ y : Space4, g y • W.φ (y - a) ψ :=
          hmp.integral_comp hemb (fun y : Space4 => g y • W.φ (y - a) ψ)
    _ = (W.U ⟨-a, 1⟩) (fieldOpRaw W g ((W.U ⟨a, 1⟩) ψ)) := hR.symm

/-- Microcausality: smeared fields with spacelike separated supports commute. -/
theorem fieldOpRaw_local (g h : SchwartzMap Space4 ℂ)
    (hsep : ∀ x y : Space4, g x ≠ 0 → h y ≠ 0 → minkowskiSq (x - y) < 0) :
    (fieldOpRaw W g).comp (fieldOpRaw W h) = (fieldOpRaw W h).comp (fieldOpRaw W g) := by
  ext ψ
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hgen : ∀ χ : W.H,
      ⟪χ, fieldOpRaw W g (fieldOpRaw W h ψ)⟫_ℂ
        = ⟪χ, fieldOpRaw W h (fieldOpRaw W g ψ)⟫_ℂ := by
    intro χ
    rw [fieldOpRaw_comp_apply, fieldOpRaw_comp_apply, fieldOpRaw_comp_swap W g h ψ χ hsep]
  have hzero : ⟪fieldOpRaw W g (fieldOpRaw W h ψ) - fieldOpRaw W h (fieldOpRaw W g ψ),
      fieldOpRaw W g (fieldOpRaw W h ψ) - fieldOpRaw W h (fieldOpRaw W g ψ)⟫_ℂ = 0 := by
    rw [inner_sub_right,
      hgen (fieldOpRaw W g (fieldOpRaw W h ψ) - fieldOpRaw W h (fieldOpRaw W g ψ)),
      sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- The DeepMind-shape smeared-field package: a polynomial-free scalar test
function index `op`, with temperedness, translation covariance, and
microcausality, all unconditionally. -/
structure SmearedFieldPackage (W : YangMills.WightmanQFT4DStrict Δ) where
  op : SchwartzMap Space4 ℂ → W.H →ₗ[ℂ] W.H
  tempered : ∀ (g : SchwartzMap Space4 ℂ) (ψ χ : W.H),
    ‖⟪χ, op g ψ⟫_ℂ‖ ≤ ‖W.φ 0‖ * ‖ψ‖ * ‖χ‖ *
      (2 ^ 5 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 5 0 g) *
        (∫ y : Space4, (1 + ‖y‖) ^ (-(5 : ℝ))))
  covariant : ∀ (a : Space4) (g : SchwartzMap Space4 ℂ),
    op (shiftTest (-a) g)
      = ((W.U ⟨-a, 1⟩ : W.H →ₗ[ℂ] W.H).comp
          ((op g).comp (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H)))
  local_comm : ∀ (g h : SchwartzMap Space4 ℂ),
    (∀ x y : Space4, g x ≠ 0 → h y ≠ 0 → minkowskiSq (x - y) < 0) →
    (op g).comp (op h) = (op h).comp (op g)

/-- DeepMind's smeared-field requirements, discharged for the reconstructed
theory: the smeared field is an operator-valued tempered distribution with
translation covariance and microcausality. -/
noncomputable def dmSmearedFields (W : YangMills.WightmanQFT4DStrict Δ) :
    SmearedFieldPackage W :=
  ⟨fieldOpRaw W, fun g => fieldOpRaw_tempered W g, fun a g => fieldOpRaw_covariant W a g,
    fun g h hsep => fieldOpRaw_local W g h hsep⟩

end Smeared

end Judge.DeepMindFields
