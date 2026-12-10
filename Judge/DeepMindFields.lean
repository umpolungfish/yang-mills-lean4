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

end Smeared

end Judge.DeepMindFields
