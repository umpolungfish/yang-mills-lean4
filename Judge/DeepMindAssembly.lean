module

import Judge.DeepMindYangMills
import Judge.DeepMindBridges
import Judge.DeepMindFields
import Judge.DeepMindPoincare
import Judge.DeepMindSemigroup
import Judge.DeepMindJointDomain
import Judge.DeepMindSmoothDomain
import Judge.DeepMindSpectral
import Imscribing.YangMills.OSCompletion
import Imscribing.YangMills.ClayStatement
import Imscribing.YangMills.NelsonStoneGeneratorDerivative

/-!
# DeepMind Wightman assembly, stage A: the Poincare group bridge

Maps DeepMind's matrix `PoincareGroup` (on `MinkowskiSpace`, proper orthochronous)
into the Imscribing `YangMills.Poincare4` (on raw `Space4`, full `O(1,3)`), and
packages the representation-level facts of a `WightmanQFT4DStrict` witness in the
shape DeepMind's `poincare_rep` fields consume. This is the transport layer of the
`WightmanQuantumYangMills` assembly; the domain and field layers follow in later
stages of this file.
-/

namespace Judge.DeepMindAssembly

open scoped InnerProductSpace
open DMYangMills
open YangMills (Space4 Poincare4 LorentzMatrix4 minkowskiMetric4 minkowskiInner)

/-- DeepMind's Minkowski metric matrix equals the Imscribing `minkowskiMetric4`. -/
lemma minkowskiMetric_eq_4 :
    (minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ) = YangMills.minkowskiMetric4 := by
  simp [minkowskiMetric, YangMills.minkowskiMetric4, toCoords, vec4, ofCoords]

/-- `toCoords` after `ofCoords` is the identity on raw coordinates. -/
lemma toCoords_ofCoords (v : Fin 4 → ℝ) : toCoords (ofCoords v) = v := by
  simp [ofCoords, toCoords]

/-- `ofCoords` after `toCoords` is the identity on `EuclideanSpace4`. -/
lemma ofCoords_toCoords (x : EuclideanSpace4) : ofCoords (toCoords x) = x := by
  simp [ofCoords, toCoords]

/-- Coordinate-wise description of the affine spacetime action. -/
lemma toCoords_euclideanTransform (R : Matrix (Fin 4) (Fin 4) ℝ)
    (v x : EuclideanSpace4) :
    toCoords (euclideanTransform R v x) = toCoords v + R.mulVec (toCoords x) := by
  simp [euclideanTransform, toCoords_ofCoords]
  rfl

/-- DeepMind's Lorentz matrix, viewed in the Imscribing `LorentzMatrix4`. -/
def lorentz4Of (g : PoincareGroup) : YangMills.LorentzMatrix4 :=
  ⟨g.lorentz, by
    have h' : g.lorentz.transpose * YangMills.minkowskiMetric4 * g.lorentz
        = YangMills.minkowskiMetric4 := by
      rw [← minkowskiMetric_eq_4]
      exact g.preserves_metric
    exact h'⟩

/-- The group bridge `PoincareGroup → Poincare4`. -/
def poincare4Of (g : PoincareGroup) : YangMills.Poincare4 :=
  ⟨toCoords g.translation, lorentz4Of g⟩

/-- The bridge sends the identity to the identity. -/
lemma poincare4Of_id : poincare4Of PoincareGroup.id = 1 := by
  refine Poincare4.ext ?_ ?_
  · funext μ
    show toCoords PoincareGroup.id.translation μ = (0 : Space4) μ
    fin_cases μ <;> simp [PoincareGroup.id, toCoords, vec4, ofCoords]
  · refine LorentzMatrix4.ext ?_
    have h1 : ((poincare4Of PoincareGroup.id).lorentz.val : Matrix (Fin 4) (Fin 4) ℝ)
        = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      show PoincareGroup.id.lorentz = (1 : Matrix (Fin 4) (Fin 4) ℝ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [PoincareGroup.id]
    rw [h1]
    rfl

/-- The bridge is a homomorphism on DeepMind's `IsProduct` triples. -/
lemma poincare4Of_mul {g1 g2 g3 : PoincareGroup} (h : PoincareGroup.IsProduct g1 g2 g3) :
    poincare4Of g3 = poincare4Of g1 * poincare4Of g2 := by
  obtain ⟨htr, hlo⟩ := h
  have htr' : toCoords g3.translation
      = toCoords g1.translation + g1.lorentz.mulVec (toCoords g2.translation) := by
    rw [htr, toCoords_euclideanTransform]
  refine Poincare4.ext ?_ ?_
  · funext μ
    show toCoords g3.translation μ
      = (toCoords g1.translation + g1.lorentz.mulVec (toCoords g2.translation)) μ
    exact congrFun htr' μ
  · exact LorentzMatrix4.ext (by
      show g3.lorentz = g1.lorentz * g2.lorentz
      exact hlo)

/-- Spacetime action correspondence: the Imscribing `poincareAct` of the bridged
group acts on raw coordinates exactly as DeepMind's affine action. -/
lemma poincareAct_coords (g : PoincareGroup) (x : Space4) :
    YangMills.poincareAct (poincare4Of g) x
      = toCoords g.translation + g.lorentz.mulVec x := by
  simp [YangMills.poincareAct, poincare4Of, lorentz4Of]

/-! ### Representation-level package -/

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- DeepMind's `poincare_rep`, transported through the bridge. -/
noncomputable def dmPoincareRep (g : PoincareGroup) : W.H →L[ℂ] W.H :=
  W.U (poincare4Of g)

theorem dmPoincareRep_id :
    dmPoincareRep W PoincareGroup.id = ContinuousLinearMap.id ℂ W.H := by
  simp only [dmPoincareRep]
  rw [poincare4Of_id, W.U_one]

theorem dmPoincareRep_mul {g1 g2 g3 : PoincareGroup}
    (h : PoincareGroup.IsProduct g1 g2 g3) :
    dmPoincareRep W g3 = (dmPoincareRep W g1).comp (dmPoincareRep W g2) := by
  simp only [dmPoincareRep]
  rw [poincare4Of_mul h, W.U_mul]

theorem dmPoincareRep_unitary (g : PoincareGroup) (x y : W.H) :
    inner ℂ (dmPoincareRep W g x) (dmPoincareRep W g y) = (inner ℂ x y : ℂ) :=
  W.U_unitary (poincare4Of g) x y

theorem dmPoincareRep_vacuum (g : PoincareGroup) :
    dmPoincareRep W g W.Ω_phys = W.Ω_phys :=
  W.U_vac (poincare4Of g)

/-! ### Stage B: the ClaySpec bridge -/

section StageB

open Imscribing.YangMills
open scoped Matrix

/-- Clay's Minkowski inner product at raw coordinates. -/
def clayInnerRaw (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)

/-- The bilinear form attached to a real 4×4 matrix. -/
def bilin4 (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * y j

lemma bilin4_dotProduct (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    bilin4 M x y = x ⬝ᵥ (M.mulVec y) := by
  simp only [bilin4, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma bilin4_diag (x y : Fin 4 → ℝ) :
    bilin4 minkowskiMetric x y = clayInnerRaw x y := by
  have h : bilin4 minkowskiMetric x y
      = ∑ i : Fin 4, x i * (![1, -1, -1, -1] : Fin 4 → ℝ) i * y i := by
    simp [bilin4, minkowskiMetric, Matrix.diagonal_apply, vec4, ofCoords, toCoords]
  rw [h, Fin.sum_univ_four]
  have e0 : (![1, -1, -1, -1] : Fin 4 → ℝ) 0 = 1 := rfl
  have e1 : (![1, -1, -1, -1] : Fin 4 → ℝ) 1 = -1 := rfl
  have e2 : (![1, -1, -1, -1] : Fin 4 → ℝ) 2 = -1 := rfl
  have e3 : (![1, -1, -1, -1] : Fin 4 → ℝ) 3 = -1 := rfl
  rw [e0, e1, e2, e3]
  simp only [clayInnerRaw]
  ring

lemma bilin4_mulVec (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L.transpose * minkowskiMetric * L = minkowskiMetric) (x y : Fin 4 → ℝ) :
    bilin4 minkowskiMetric (L.mulVec x) (L.mulVec y) = bilin4 minkowskiMetric x y := by
  rw [bilin4_dotProduct minkowskiMetric (L.mulVec x) (L.mulVec y), Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    show L.transpose * (minkowskiMetric * L) = L.transpose * minkowskiMetric * L from
      (mul_assoc L.transpose minkowskiMetric L).symm, hL,
    ← Matrix.dotProduct_mulVec, ← bilin4_dotProduct minkowskiMetric x y]

lemma clayInnerRaw_mulVec (g : PoincareGroup) (x y : Fin 4 → ℝ) :
    clayInnerRaw (g.lorentz.mulVec x) (g.lorentz.mulVec y) = clayInnerRaw x y := by
  have h := bilin4_mulVec g.lorentz g.preserves_metric x y
  rw [← bilin4_diag (g.lorentz.mulVec x) (g.lorentz.mulVec y), ← bilin4_diag x y]
  exact h

/-- Clay's pointwise Minkowski-metric preservation, derived from DeepMind's
matrix law `Λᵀ η Λ = η`. -/
lemma clayInner_mulVec (g : PoincareGroup) (x y : ClaySpec.Spacetime4) :
    ClaySpec.minkowskiInner (WithLp.equiv 2 (Fin 4 → ℝ) |>.symm (g.lorentz.mulVec x))
        (WithLp.equiv 2 (Fin 4 → ℝ) |>.symm (g.lorentz.mulVec y))
      = ClaySpec.minkowskiInner x y :=
  clayInnerRaw_mulVec g (WithLp.ofLp x) (WithLp.ofLp y)

/-- The identity Lorentz element in Clay form. -/
def clayLorentzOne : ClaySpec.Lorentz4 where
  mat := 1
  preserves_metric := fun x y => by simp [Matrix.one_mulVec]
  det_one := Matrix.det_one
  orthochronous := by norm_num

/-- DeepMind's Lorentz matrix packaged as a Clay `Lorentz4`. -/
def clayLorentzOf (g : PoincareGroup) : ClaySpec.Lorentz4 where
  mat := g.lorentz
  preserves_metric := fun x y => clayInner_mulVec g x y
  det_one := g.is_proper
  orthochronous := by linarith [g.is_orthochronous]

/-- The group bridge `PoincareGroup → ClaySpec.Poincare4`. -/
def clayPoincareOf (g : PoincareGroup) : ClaySpec.Poincare4 :=
  ⟨g.translation, clayLorentzOf g⟩

/-- The bridge sends the identity to the Clay zero time translation. -/
lemma clayPoincareOf_id :
    clayPoincareOf PoincareGroup.id = ClaySpec.poincareTimeTrans 0 := rfl

/-- Pure translations map to translation elements with identity Lorentz part. -/
lemma clayPoincareOf_ofTranslation (a : MinkowskiSpace) :
    clayPoincareOf (PoincareGroup.ofTranslation a) = ⟨a, clayLorentzOne⟩ := rfl

/-- DeepMind time translations map to Clay time translations. -/
lemma clayPoincareOf_timeTranslation (t : ℝ) :
    clayPoincareOf (PoincareGroup.ofTranslation (vec4 t 0 0 0))
      = ClaySpec.poincareTimeTrans t := rfl

/-- DeepMind spatial translations map to translation elements. -/
lemma clayPoincareOf_spatialTranslation (i : Fin 3) (s : ℝ) :
    clayPoincareOf (PoincareGroup.ofTranslation (spatialVec i s))
      = ⟨spatialVec i s, clayLorentzOne⟩ := rfl

/-- The bridge is injective. -/
lemma clayPoincareOf_injective : Function.Injective clayPoincareOf := by
  rintro ⟨ta, La, _, _, _⟩ ⟨tb, Lb, _, _, _⟩ hgh
  have ht : ta = tb := congrArg (fun p : ClaySpec.Poincare4 => p.trans) hgh
  have hl : La = Lb := congrArg (fun p : ClaySpec.Poincare4 => p.lorentz.mat) hgh
  subst ht
  subst hl
  rfl

/-- DeepMind's Poincaré representation pulled back through the bridge. -/
def clayU (Q : ClaySpec.WightmanQFT4D) (g : PoincareGroup) : Q.H →ₗᵢ[ℂ] Q.H :=
  Q.U (clayPoincareOf g)

lemma clayU_id (Q : ClaySpec.WightmanQFT4D) :
    clayU Q PoincareGroup.id = LinearIsometry.id := by
  simp only [clayU, clayPoincareOf_id]
  exact Q.U_time_zero

lemma clayU_vac (Q : ClaySpec.WightmanQFT4D) (g : PoincareGroup) :
    clayU Q g Q.Ω = Q.Ω :=
  Q.U_vac (clayPoincareOf g)

lemma clayU_inner (Q : ClaySpec.WightmanQFT4D) (g : PoincareGroup) (ψ φ : Q.H) :
    inner ℂ (clayU Q g ψ) (clayU Q g φ) = (inner ℂ ψ φ : ℂ) :=
  LinearIsometry.inner_map_map _ ψ φ

lemma clayU_timeAdd (Q : ClaySpec.WightmanQFT4D) (s t : ℝ) :
    (clayU Q (PoincareGroup.ofTranslation (vec4 (s + t) 0 0 0)) : Q.H → Q.H)
      = fun ψ => clayU Q (PoincareGroup.ofTranslation (vec4 s 0 0 0))
          (clayU Q (PoincareGroup.ofTranslation (vec4 t 0 0 0)) ψ) := by
  have h := Q.U_time_add s t
  simp only [clayU, clayPoincareOf_timeTranslation]
  exact h

end StageB

/-! ### Stage C1: momentum generators from Nelson analytic cores -/

section StageC1

open Imscribing.YangMills.AnalyticVectorExp Imscribing.YangMills.PoincareUnitary
  Imscribing.YangMills.NelsonStoneDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nelson momentum data: three mutually commuting symmetric generators on a
dense invariant core of uniform analytic vectors. -/
structure NelsonMomentumData (D : Submodule ℂ H) (hD : Dense (D : Set H)) where
  A : Fin 3 → (D →ₗ[ℂ] H)
  hA : ∀ (i : Fin 3) (ψ : D), A i ψ ∈ D
  h_symm : ∀ (i : Fin 3) (ψ φ : D), ⟪(ψ : H), A i φ⟫_ℂ = ⟪A i ψ, (φ : H)⟫_ℂ
  h_comm : ∀ (i j : Fin 3) (ψ : D), A i ⟨A j ψ, hA j ψ⟩ = A j ⟨A i ψ, hA i ψ⟩
  r : ℝ
  hr : 0 < r
  h_unif : ∀ (i : Fin 3) (ψ : D), IsAnalyticVector D (A i) (hA i) ψ r

/-- The Nelson spatial-momentum generators: DeepMind's `Momentum i`. -/
noncomputable def nelsonMomentum {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD) (i : Fin 3) : D →ₗ[ℂ] H := data.A i

lemma nelsonMomentum_invariant {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD) (i : Fin 3) (ψ : D) :
    nelsonMomentum data i ψ ∈ D := data.hA i ψ

lemma nelsonMomentum_symmetric {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD) (i : Fin 3) (ψ φ : D) :
    ⟪(ψ : H), nelsonMomentum data i φ⟫_ℂ = ⟪nelsonMomentum data i ψ, (φ : H)⟫_ℂ :=
  data.h_symm i ψ φ

lemma nelsonMomentum_commute {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD) (i j : Fin 3) (ψ : D) :
    nelsonMomentum data i ⟨nelsonMomentum data j ψ, data.hA j ψ⟩
      = nelsonMomentum data j ⟨nelsonMomentum data i ψ, data.hA i ψ⟩ :=
  data.h_comm i j ψ

/-- DeepMind's `momentum_generator`: the Stone law at the origin, from the
Nelson derivative theorem, whenever the spatial part of the representation is
the Nelson group of the data. -/
theorem momentum_generator_of_nelson {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD)
    (rep : PoincareGroup → (H →L[ℂ] H))
    (h_rep_space : ∀ (i : Fin 3) (s : ℝ),
      (rep (PoincareGroup.ofTranslation (spatialVec i s)) : H → H)
        = ((nelson_global_unitary_group D hD (data.A i) (data.hA i) (data.h_symm i)
            data.hr (data.h_unif i)).1 s : H → H))
    (i : Fin 3) (ψ : D) :
    HasDerivAt (fun s : ℝ => rep (PoincareGroup.ofTranslation (spatialVec i s)) (ψ : H))
      (Complex.I • (nelsonMomentum data i ψ : H)) 0 := by
  have hlaw := nelson_unitary_hasDerivAt_all D hD (data.A i) (data.hA i) (data.h_symm i)
    data.hr (data.h_unif i) ψ 0
  dsimp only at hlaw
  rw [(nelson_global_unitary_group D hD (data.A i) (data.hA i) (data.h_symm i)
    data.hr (data.h_unif i)).2.1] at hlaw
  have hfun : (fun s : ℝ => rep (PoincareGroup.ofTranslation (spatialVec i s)) (ψ : H))
      = fun s : ℝ => (nelson_global_unitary_group D hD (data.A i) (data.hA i)
          (data.h_symm i) data.hr (data.h_unif i)).1 s (ψ : H) := by
    funext s
    exact congrFun (h_rep_space i s) (ψ : H)
  rw [← hfun] at hlaw
  exact hlaw

/-- Vacuum annihilation: a translation-invariant vacuum has vanishing momentum. -/
theorem nelsonMomentum_vacuum {D : Submodule ℂ H} {hD : Dense (D : Set H)}
    (data : NelsonMomentumData D hD) (Ω : H) (hΩD : Ω ∈ D)
    (h_inv : ∀ (i : Fin 3) (s : ℝ),
      ((nelson_global_unitary_group D hD (data.A i) (data.hA i) (data.h_symm i)
        data.hr (data.h_unif i)).1 s) Ω = Ω)
    (i : Fin 3) :
    nelsonMomentum data i ⟨Ω, hΩD⟩ = 0 := by
  have hlaw := nelson_unitary_hasDerivAt_all D hD (data.A i) (data.hA i) (data.h_symm i)
    data.hr (data.h_unif i) ⟨Ω, hΩD⟩ 0
  dsimp only at hlaw
  rw [(nelson_global_unitary_group D hD (data.A i) (data.hA i) (data.h_symm i)
    data.hr (data.h_unif i)).2.1] at hlaw
  have hconst : (fun s : ℝ => ((nelson_global_unitary_group D hD (data.A i) (data.hA i)
      (data.h_symm i) data.hr (data.h_unif i)).1 s) ((⟨Ω, hΩD⟩ : D) : H))
      = fun _ => ((⟨Ω, hΩD⟩ : D) : H) := by
    funext s
    exact h_inv i s
  rw [hconst] at hlaw
  have hzerod : HasDerivAt (fun _ : ℝ => ((⟨Ω, hΩD⟩ : D) : H)) 0 0 :=
    hasDerivAt_const 0 _
  have hzero := hlaw.unique hzerod
  have hs0 : Complex.I • (nelsonMomentum data i (⟨Ω, hΩD⟩ : D) : H) = 0 := hzero
  exact (smul_eq_zero.mp hs0).resolve_left Complex.I_ne_zero

end StageC1

end Judge.DeepMindAssembly

#print axioms Judge.DeepMindAssembly.poincare4Of_mul
#print axioms Judge.DeepMindAssembly.dmPoincareRep_mul
#print axioms Judge.DeepMindAssembly.bilin4_mulVec
#print axioms Judge.DeepMindAssembly.clayInner_mulVec
#print axioms Judge.DeepMindAssembly.clayPoincareOf_id
#print axioms Judge.DeepMindAssembly.clayPoincareOf_ofTranslation
#print axioms Judge.DeepMindAssembly.clayPoincareOf_timeTranslation
#print axioms Judge.DeepMindAssembly.clayPoincareOf_spatialTranslation
#print axioms Judge.DeepMindAssembly.clayPoincareOf_injective
#print axioms Judge.DeepMindAssembly.clayU_id
#print axioms Judge.DeepMindAssembly.clayU_vac
#print axioms Judge.DeepMindAssembly.clayU_inner
#print axioms Judge.DeepMindAssembly.clayU_timeAdd
#print axioms Judge.DeepMindAssembly.momentum_generator_of_nelson
#print axioms Judge.DeepMindAssembly.nelsonMomentum_vacuum
