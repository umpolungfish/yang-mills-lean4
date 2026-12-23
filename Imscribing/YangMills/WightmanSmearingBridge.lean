import Imscribing.YangMills.ClayReductionBridge
import Imscribing.YangMills.BorchersContinuumReconstruction
import Imscribing.YangMills.ContinuumClosure

/-!
# Strict Wightman Theory → Smeared Clay Reduction Bridge

Connects the corpus's pointwise OS world to the smeared ClaySpec statement.

**Input side.** `buildStrictWightmanFromOS` turns
`(os : OsterwalderSchrader4DStrict Δ, C : OSPoincareContinuationHypothesis os)`
into a strict relativistic `WightmanQFT4DStrict Δ` whose Euclidean time-shift
semigroup `T_E` carries the exponential decay `‖T_E t v‖ ≤ e^{-Δ t} ‖v‖` on `Ωᗮ`
(from OS clustering + translation invariance + reflection positivity).

**Missing link closed here.** `ClayReduction.OSReconstructedInput` additionally
demands smeared Wightman fields on `ClaySpec.TestFn4` with microcausality,
a strict-variance witness, and separated 2-point witnesses. These are packaged
as `SmearedWightmanLayer W` — the minimal residual analytic input.

**Output.** `clay_spec_of_strict_wightman`:
strict OS continuation + smeared layer ⟹ `ClaySpec.ClayYangMillsConjecture N`,
i.e. `∃ Q Δ, HasYangMillsUVScaling N Q ∧ HasStrictMassGap Q Δ`, with the
Poincaré representation transported through a genuine group element map
`ClaySpec.Poincare4 → YangMills.Poincare4` (no trivial-rep shortcut).
-/

open scoped InnerProductSpace
open YangMills

namespace Imscribing.YangMills.WightmanSmearingBridge

set_option maxHeartbeats 1000000

/-! ## §1.  Minkowski pairing on plain vectors and Lorentz polarization -/

/-- The ClaySpec Minkowski pairing pulled back to plain `Fin 4 → ℝ` vectors. -/
def minkPair (z w : Fin 4 → ℝ) : ℝ :=
  ClaySpec.minkowskiInner ((WithLp.equiv 2 (Fin 4 → ℝ)).symm z)
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm w)

lemma minkPair_components (z w : Fin 4 → ℝ) :
    minkPair z w = z 0 * w 0 - (z 1 * w 1 + z 2 * w 2 + z 3 * w 3) := by
  simp [minkPair, ClaySpec.minkowskiInner, WithLp.equiv]

/-- Preservation of the pulled-back pairing under a ClaySpec Lorentz matrix. -/
lemma minkPair_mulVec (Λ : ClaySpec.Lorentz4) (z w : Fin 4 → ℝ) :
    minkPair (Λ.mat.mulVec z) (Λ.mat.mulVec w) = minkPair z w := by
  have h := Λ.preserves_metric
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm z) ((WithLp.equiv 2 (Fin 4 → ℝ)).symm w)
  have hco : ∀ v : Fin 4 → ℝ,
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm v : Fin 4 → ℝ) = v := by
    intro v
    simp [WithLp.equiv]
  have e1 : Λ.mat.mulVec ((WithLp.equiv 2 (Fin 4 → ℝ)).symm z : Fin 4 → ℝ)
      = Λ.mat.mulVec z := by rw [hco]
  have e2 : Λ.mat.mulVec ((WithLp.equiv 2 (Fin 4 → ℝ)).symm w : Fin 4 → ℝ)
      = Λ.mat.mulVec w := by rw [hco]
  rw [← e1, ← e2]
  exact h

/-- The standard basis vector `e_i` on `Fin 4 → ℝ`. -/
def stdBasis (i : Fin 4) : Fin 4 → ℝ := fun k => if k = i then 1 else 0

lemma stdBasis_apply (i k : Fin 4) : stdBasis i k = if k = i then 1 else 0 := rfl

lemma minkPair_stdBasis (i j : Fin 4) :
    minkPair (stdBasis i) (stdBasis j) = minkowskiMetric4 i j := by
  rw [minkPair_components]
  fin_cases i <;> fin_cases j <;> simp [stdBasis_apply, minkowskiMetric4,
    Matrix.diagonal_apply]

/-- mulVec against a standard basis vector extracts a column. -/
lemma mulVec_stdBasis (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    A.mulVec (stdBasis i) = fun k => A k i := by
  funext k
  simp [Matrix.mulVec, dotProduct, stdBasis_apply]

/-- The pulled-back Minkowski pairing as a diagonal quadratic sum. -/
lemma minkPair_sum (z w : Fin 4 → ℝ) :
    minkPair z w = ∑ k : Fin 4, minkowskiMetric4 k k * z k * w k := by
  rw [minkPair_components]
  have hd0 : minkowskiMetric4 0 0 = 1 := by
    simp [minkowskiMetric4, Matrix.diagonal_apply]
  have hdS : ∀ k : Fin 3, minkowskiMetric4 k.succ k.succ = -1 := by
    intro k
    fin_cases k <;> simp [minkowskiMetric4, Matrix.diagonal_apply]
  have hsplit : ∑ k : Fin 4, minkowskiMetric4 k k * z k * w k
      = minkowskiMetric4 0 0 * z 0 * w 0
        + ∑ k : Fin 3, minkowskiMetric4 k.succ k.succ * z k.succ * w k.succ :=
    Fin.sum_univ_succ _
  have hsucc : ∑ k : Fin 3, minkowskiMetric4 k.succ k.succ * z k.succ * w k.succ
      = -(∑ k : Fin 3, z k.succ * w k.succ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hdS k]; ring
  have hthree : ∑ k : Fin 3, z k.succ * w k.succ
      = z 1 * w 1 + z 2 * w 2 + z 3 * w 3 := by
    simp [Fin.sum_univ_three]
  rw [hsplit, hsucc, hthree, hd0]
  ring

/-- **Lorentz polarization:** pairwise preservation of the Minkowski pairing
    forces `Λᵀ η Λ = η`. -/
lemma lorentz4_to_matrix (Λ : ClaySpec.Lorentz4) :
    Λ.mat.transpose * minkowskiMetric4 * Λ.mat = minkowskiMetric4 := by
  ext i j
  have hdiag : ∀ l k : Fin 4,
      minkowskiMetric4 l k = if l = k then minkowskiMetric4 l l else 0 := by
    intro l k
    by_cases h : l = k
    · subst h; simp [minkowskiMetric4, Matrix.diagonal_apply]
    · simp [minkowskiMetric4, Matrix.diagonal_apply, h]
  have hchain : minkPair (Λ.mat.mulVec (stdBasis i)) (Λ.mat.mulVec (stdBasis j))
      = minkPair (stdBasis i) (stdBasis j) :=
    minkPair_mulVec Λ (stdBasis i) (stdBasis j)
  rw [mulVec_stdBasis, mulVec_stdBasis, minkPair_sum, minkPair_stdBasis] at hchain
  have hentry : (Λ.mat.transpose * minkowskiMetric4 * Λ.mat) i j
      = ∑ k : Fin 4, minkowskiMetric4 k k * Λ.mat k i * Λ.mat k j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∑ l : Fin 4, Λ.mat l i * minkowskiMetric4 l k
        = minkowskiMetric4 k k * Λ.mat k i := by
      rw [Finset.sum_eq_single k]
      · ring
      · intro b _ hb
        rw [hdiag b k, if_neg hb]
        ring
      · simp
    rw [hinner]
  rw [hentry, hchain]

/-! ## §2.  Poincaré transport `ClaySpec.Poincare4 → YangMills.Poincare4` -/

/-- Transport of a ClaySpec Poincaré element into the YangMills Poincaré group,
    via the Lorentz polarization identity. -/
def clayToYM (g : ClaySpec.Poincare4) : Poincare4 :=
  ⟨(WithLp.equiv 2 (Fin 4 → ℝ)) g.trans, ⟨g.lorentz.mat, lorentz4_to_matrix g.lorentz⟩⟩

lemma clayToYM_timeTrans_zero :
    clayToYM (ClaySpec.poincareTimeTrans 0) = 1 := by
  ext : 1
  · funext k
    show ((WithLp.equiv 2 (Fin 4 → ℝ))
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, 0, 0, 0])) k = (0 : Space4) k
    rw [Equiv.apply_symm_apply]
    fin_cases k <;> simp
  · rfl

lemma clayToYM_timeTrans_add (s t : ℝ) :
    clayToYM (ClaySpec.poincareTimeTrans (s + t))
      = clayToYM (ClaySpec.poincareTimeTrans s) * clayToYM (ClaySpec.poincareTimeTrans t) := by
  ext : 1
  · funext k
    show ((WithLp.equiv 2 (Fin 4 → ℝ))
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![s + t, 0, 0, 0])) k =
      (((WithLp.equiv 2 (Fin 4 → ℝ))
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![s, 0, 0, 0])) +
        Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ)
          ((WithLp.equiv 2 (Fin 4 → ℝ))
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![t, 0, 0, 0]))) k
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases k <;> simp [Matrix.one_mulVec] <;> ring
  · exact Subtype.ext (Matrix.one_mul _).symm

/-! ## §3.  Unitary CLM → LinearIsometry -/

/-- A continuous linear endomorphism preserving inner products is a linear isometry. -/
noncomputable def clmToLinIso {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) : H →ₗᵢ[ℂ] H :=
  { T.toLinearMap with
    norm_map' := fun x => by
      have h : ⟪T x, T x⟫_ℂ = ⟪x, x⟫_ℂ := hT x x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      have h2 : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
      exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h2 }

/-! ## §4.  The smeared Wightman layer -/

/-- The minimal smeared-field input on a strict Wightman theory: smeared fields
    with microcausality, a strict-variance witness, and separated 2-point
    witnesses. This is the residual analytic input that no theorem in the corpus
    discharges; the iid checkpoint theory cannot supply it (its OS space is
    rank one, so `variance_strict` is unsatisfiable there). -/
structure SmearedWightmanLayer {Δ : ℝ} (W : WightmanQFT4DStrict Δ) where
  fieldDomain : Submodule ℂ W.H
  fieldDomain_dense : Dense (fieldDomain : Set W.H)
  Ω_in_fieldDom : W.Ω_phys ∈ fieldDomain
  field : ClaySpec.TestFn4 → fieldDomain →ₗ[ℂ] W.H
  field_maps_into : ∀ (f : ClaySpec.TestFn4) (ψ : fieldDomain), field f ψ ∈ fieldDomain
  locality : ∀ f g : ClaySpec.TestFn4, ClaySpec.SpacelikeDisjoint f g →
    ∀ ψ : fieldDomain,
      field f ⟨field g ψ, field_maps_into g ψ⟩ =
      field g ⟨field f ψ, field_maps_into f ψ⟩
  variance_witness : W.H
  variance_strict : ‖⟪W.Ω_phys, variance_witness⟫_ℂ‖ < ‖variance_witness‖
  separated_f : ClaySpec.TestFn4
  separated_g : ClaySpec.TestFn4
  separated_disjoint :
    Disjoint (Function.support separated_f) (Function.support separated_g)
  separated_2pt_nz :
    ⟪W.Ω_phys, field separated_f
      ⟨field separated_g ⟨W.Ω_phys, Ω_in_fieldDom⟩, field_maps_into separated_g _⟩⟫_ℂ ≠ 0

/-! ## §5.  Strict Wightman theory → OSReconstructedInput → ClaySpec -/

/-- The transported Poincaré representation as linear isometries. -/
noncomputable def clayU {Δ : ℝ} (W : WightmanQFT4DStrict Δ) (g : ClaySpec.Poincare4) :
    W.H →ₗᵢ[ℂ] W.H :=
  clmToLinIso (W.U (clayToYM g)) (fun x y => W.U_unitary _ x y)

lemma clayU_coe {Δ : ℝ} (W : WightmanQFT4DStrict Δ) (g : ClaySpec.Poincare4) (x : W.H) :
    clayU W g x = W.U (clayToYM g) x := rfl

/-- Construction of the Clay reduction input from a strict Wightman theory
    carrying a smeared layer. -/
noncomputable def osReconstructedInputOfStrict {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ}
    (W : WightmanQFT4DStrict Δ) (L : SmearedWightmanLayer W) :
    ClayReduction.OSReconstructedInput.{0} N where
  hN := hN
  H := W.H
  Ω := W.Ω_phys
  Ω_norm := W.Ω_unit
  U := clayU W
  U_vac := fun g => W.U_vac (clayToYM g)
  U_time_zero := by
    ext x
    rw [clayU_coe, clayToYM_timeTrans_zero, W.U_one]
    rfl
  U_time_add := by
    intro s t
    funext x
    rw [clayU_coe, clayU_coe, clayU_coe, clayToYM_timeTrans_add, W.U_mul]
    rfl
  T := fun t => (W.T_E t).toLinearMap
  T_vac := fun t ht => W.T_E_vac t ht
  T_symm := fun t ht x y => (W.T_E_sa t x y ht).symm
  T_add := fun s t hs ht x => by
    have h := congrArg (fun F : W.H →L[ℂ] W.H => F x) (W.T_E_add s t hs ht)
    simpa using h
  T_poly := fun x => ⟨‖x‖ + 1, 0, by positivity, le_rfl, fun t ht => by
    simpa using le_trans (W.T_E_contr t x ht) (le_add_of_nonneg_right zero_le_one)⟩
  Δ := Δ
  Δ_pos := W.Δ_pos
  T_decay := fun t ht φ hφ => by
    have h := W.T_E_gap t ht φ (inner_eq_zero_symm.mp hφ)
    simpa using h
  fieldDomain := L.fieldDomain
  fieldDomain_dense := L.fieldDomain_dense
  Ω_in_fieldDom := L.Ω_in_fieldDom
  field := L.field
  field_maps_into := L.field_maps_into
  locality := L.locality
  variance_witness := L.variance_witness
  variance_strict := L.variance_strict
  separated_f := L.separated_f
  separated_g := L.separated_g
  separated_disjoint := L.separated_disjoint
  separated_2pt_nz := L.separated_2pt_nz

/-- **Master Bridge Theorem:** a strict Wightman theory built from the corpus's
    OS continuation data, equipped with the smeared layer, satisfies the full
    smeared Clay `SU(N)` Yang–Mills Existence and Mass Gap statement. -/
theorem clay_spec_of_strict_wightman (N : ℕ) (hN : 2 ≤ N) {Δ : ℝ}
    (os : OsterwalderSchrader4DStrict Δ)
    (C : OSPoincareContinuationHypothesis os)
    (L : SmearedWightmanLayer (buildStrictWightmanFromOS os C)) :
    ClaySpec.ClayYangMillsConjecture N := by
  intro _
  have h := BorchersReconstruction.lift_os_input_universe
    (osReconstructedInputOfStrict hN (buildStrictWightmanFromOS os C) L)
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, Δ, hQ⟩

end Imscribing.YangMills.WightmanSmearingBridge

#print axioms Imscribing.YangMills.WightmanSmearingBridge.clay_spec_of_strict_wightman
#print axioms Imscribing.YangMills.WightmanSmearingBridge.lorentz4_to_matrix
