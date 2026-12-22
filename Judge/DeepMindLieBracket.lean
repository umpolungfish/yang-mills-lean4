module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieHaar

/-!
# Bridge 13, part 6: bracket-invariance of the averaged form

With the `Ad(G)`-invariant positive-definite form `avForm` of part 5 in place,
this file extracts its infinitesimal consequence: the bracket-invariance
relation

`avForm ⁅C, A⁆ B + avForm A ⁅C, B⁆ = 0`,

i.e. for each `C` the operator `ad C = X ↦ ⁅C, X⁆ is `avForm`-skew-adjoint.
The proof is the standard differentiation of the invariance identity along the
one-parameter group `t ↦ expG (t • C)`:

* the curve `t ↦ avForm (Ad (exp (t•C)) A) (Ad (exp (t•C)) B)` is constant by
  `avForm_adInvariant`;
* its derivative at `0` is computed with the product rule for a
  continuous-linear-map-valued curve (`HasDerivAt.clm_apply`), where the
  slot maps `u ↦ avForm u B` and `w ↦ avForm A w` are bundled as continuous
  linear maps (the carrier is finite-dimensional, so the averaged form is
  jointly continuous);
* the slot derivatives are exactly `hasDerivAt_adjG_exp`: the infinitesimal
  generator of `t ↦ Ad (exp (t•C)) A` is `⁅C, A⁆`.

Equating the derivative of a constant with the computed derivative gives the
relation. This is the input the Killing-form layer needs to prove that
`ad X` is `avForm`-skew, hence that the Killing form is negative semidefinite.
-/

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieAdCont
  Judge.DeepMindLieHaar MeasureTheory Measure
open scoped ENNReal

namespace Judge.DeepMindLieBracket

set_option maxHeartbeats 2000000

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

section Helpers

/-- A constant continuous linear map composed with a differentiable curve:
the chain rule in the form the averaged-form computation needs. -/
theorem hasDerivAt_clm_comp_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => L (f t)) (L f') x := by
  have h := L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun s => ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul]

end Helpers

section BundledSlots

/-- The first slot of `avForm` held at `A`, varying the second slot: a
continuous linear functional. -/
noncomputable def avFormL (A : LieCarrier G) : LieCarrier G →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := avForm A
      map_add' := fun u v => avForm_add_right A u v
      map_smul' := fun c v => avForm_smul_right c A v }

/-- The second slot of `avForm` held at `B`, varying the first slot: a
continuous linear functional. -/
noncomputable def avFormR (B : LieCarrier G) : LieCarrier G →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => avForm W B
      map_add' := fun u v => avForm_add_left u v B
      map_smul' := fun c v => avForm_smul_left c v B }

/-- The second-slot family as a continuous-linear-map-valued map: `B ↦ avFormR B`
is linear (with values in continuous linear functionals), hence continuous on
the finite-dimensional carrier. -/
noncomputable def avFormRClm : LieCarrier G →L[ℝ] (LieCarrier G →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := avFormR
      map_add' := by
        intro u v
        ext w
        simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.add_apply,
          Pi.add_apply]
        exact avForm_add_right w u v
      map_smul' := by
        intro c u
        ext w
        simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        exact avForm_smul_right c w u }

/-- The first-slot family as a continuous-linear-map-valued map: `A ↦ avFormL A`
is linear (with values in continuous linear functionals), hence continuous on
the finite-dimensional carrier. -/
noncomputable def avFormLClm : LieCarrier G →L[ℝ] (LieCarrier G →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := avFormL
      map_add' := by
        intro u v
        ext w
        simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.add_apply,
          Pi.add_apply]
        exact avForm_add_left u v w
      map_smul' := by
        intro c u
        ext w
        simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        exact avForm_smul_left c u w }

@[simp]
theorem avFormL_apply (A W : LieCarrier G) : avFormL A W = avForm A W := rfl

@[simp]
theorem avFormLClm_apply (A W : LieCarrier G) : avFormLClm A W = avForm A W := rfl

@[simp]
theorem avFormR_apply (B W : LieCarrier G) : avFormR B W = avForm W B := rfl

@[simp]
theorem avFormRClm_apply (B W : LieCarrier G) : avFormRClm B W = avForm W B := rfl

/-- Product rule for the averaged form along two differentiable curves. -/
theorem hasDerivAt_avForm {f h : ℝ → LieCarrier G} {f' h' : LieCarrier G} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hh : HasDerivAt h h' t₀) :
    HasDerivAt (fun t => avForm (f t) (h t)) (avForm f' (h t₀) + avForm (f t₀) h') t₀ := by
  have hc : HasDerivAt (fun t => avFormL (f t)) (avFormLClm f') t₀ :=
    hasDerivAt_clm_comp_const avFormLClm hf
  have hcomp := HasDerivAt.clm_apply hc hh
  simpa only [avFormLClm_apply, avFormL_apply] using hcomp

end BundledSlots

/-- The bracket-invariance relation: `ad C` is `avForm`-skew-adjoint for every
`C` in the carrier. -/
theorem avForm_bracket_invariance (C A B : LieCarrier G) :
    avForm ⁅C, A⁆ B + avForm A ⁅C, B⁆ = 0 := by
  have hf : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) A) ⁅C, A⁆ 0 :=
    hasDerivAt_adjG_exp C A
  have hh : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) B) ⁅C, B⁆ 0 :=
    hasDerivAt_adjG_exp C B
  have hf0 : adjG (expG ((0:ℝ) • C)) A = A := by
    rw [zero_smul, expG_zero, adjG_one, LinearMap.id_apply]
  have hh0 : adjG (expG ((0:ℝ) • C)) B = B := by
    rw [zero_smul, expG_zero, adjG_one, LinearMap.id_apply]
  have hconst : ∀ t : ℝ, avForm (adjG (expG (t • C)) A) (adjG (expG (t • C)) B)
      = avForm A B := fun t => avForm_adInvariant (expG (t • C)) A B
  have hF : HasDerivAt (fun t : ℝ => avForm (adjG (expG (t • C)) A)
      (adjG (expG (t • C)) B)) 0 0 := by
    have heq : (fun t : ℝ => avForm (adjG (expG (t • C)) A) (adjG (expG (t • C)) B))
        = fun _ : ℝ => avForm A B := funext hconst
    rw [heq]
    exact hasDerivAt_const _ _
  have hprod : HasDerivAt (fun t : ℝ => avForm (adjG (expG (t • C)) A)
      (adjG (expG (t • C)) B)) (avForm ⁅C, A⁆ (adjG (expG ((0:ℝ) • C)) B)
      + avForm (adjG (expG ((0:ℝ) • C)) A) ⁅C, B⁆) 0 :=
    hasDerivAt_avForm hf hh
  rw [hf0, hh0] at hprod
  have huniq := hF.hasFDerivAt.unique hprod.hasFDerivAt
  have h1 := DFunLike.congr_fun huniq (1 : ℝ)
  simpa using h1.symm

end Judge.DeepMindLieBracket
