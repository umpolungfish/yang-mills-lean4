module

import Mathlib
import Judge.DeepMindCurvCoord
import Judge.DeepMindYangMills
import Judge.DeepMindLieExtract
import Judge.DeepMindLieConsequences
import Judge.DeepMindLieTopology
import Judge.DeepMindLieAdCont
import Judge.DeepMindLieHaar
import Judge.DeepMindLieBracket
import Judge.DeepMindLieKilling
import Judge.DeepMindLieTriple
import Judge.DeepMindGeneralCurvBase

/-!
# General Compact Simple Lie Group Classical Layer, Part 2: Lorentz Transform, Observables, Stress-Energy, and Perturbative Data

This file builds the Lorentz substitution on `CoordPoly` and `genAmb`, stability of `genLieGen`
under conjugation and Lorentz transforms, the gauge-invariant observable subalgebra `genObs`,
the Yang-Mills Lagrangian density `genTrFSq`, the symmetric stress-energy tensor `genStressEnergy`,
the degree-2 homogeneous UV normalization `genUvCoeffH`, anomalous dimensions, OPE coefficients,
and coordinate universal property on `genObs`, for an arbitrary `[CompactSimpleLieGroup G]`.
-/

namespace Judge.DeepMindGeneralCurvOps

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieConsequences
  Judge.DeepMindLieTopology Judge.DeepMindLieAdCont Judge.DeepMindLieHaar
  Judge.DeepMindLieBracket Judge.DeepMindLieKilling Judge.DeepMindLieTriple
  Judge.DeepMindCurvCoord Judge.DeepMindGeneralCurvBase
open scoped InnerProductSpace Real Topology Matrix BigOperators
open MvPolynomial List Module ContinuousLinearMap

set_option maxHeartbeats 2000000

noncomputable section

/-! ### 1. Lorentz Substitution on the Coordinate Polynomial Algebra -/

section TransformLayer

variable {n : ℕ}

set_option linter.unusedSectionVars false

theorem coordPoly_sum_smul (f : Fin 4 → ℂ) (b : CoordPoly n) :
    (∑ κ, f κ) • b = ∑ κ, f κ • b :=
  map_sum ((smulAddHom ℂ (CoordPoly n)).flip b) f Finset.univ

noncomputable def firstShiftIdx (α : Fin 4 → ℕ) : Fin 4 :=
  if h : ∃ k, α k ≠ 0 then h.choose else 0

theorem firstShiftIdx_spec {α : Fin 4 → ℕ} (hα : ∃ k, α k ≠ 0) :
    α (firstShiftIdx α) ≠ 0 := by
  rw [firstShiftIdx, dif_pos hα]
  exact hα.choose_spec

theorem firstShiftIdx_sum_pos {α : Fin 4 → ℕ} (h : 0 < ∑ i, α i) :
    0 < α (firstShiftIdx α) := by
  have hα : ∃ k, α k ≠ 0 := by
    by_contra h0
    push_neg at h0
    rw [funext h0] at h
    simp at h
  exact Nat.pos_of_ne_zero (firstShiftIdx_spec hα)

theorem sum_update_pred (α : Fin 4 → ℕ) {μ : Fin 4} (hμ : 0 < α μ) :
    ∑ ν, Function.update α μ (α μ - 1) ν = (∑ ν, α ν) - 1 := by
  classical
  have key := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 4))) (f := α) (a := μ)
    (by simp)
  have h2 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 4)))
    (f := fun ν => Function.update α μ (α μ - 1) ν) (a := μ) (by simp)
  beta_reduce at h2
  rw [Function.update_self] at h2
  have h3 : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase μ,
      Function.update α μ (α μ - 1) ν = ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase μ, α ν :=
    Finset.sum_congr rfl fun ν hν => Function.update_of_ne (Finset.mem_erase.mp hν).1 (α μ - 1) α
  omega

noncomputable def genJetImageB (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ℕ → Jet n → CoordPoly n
  | 0, (ν, a, α) => ∑ ρ, ((R ρ ν : ℝ) : ℂ) • MvPolynomial.X (ρ, a, α)
  | (m + 1), (ν, a, α) =>
      if _h : 0 < ∑ i, α i then
        ∑ ρ, ((R ρ (firstShiftIdx α) : ℝ) : ℂ) •
          coordDeriv ρ (genJetImageB R m
            (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)))
      else ∑ ρ, ((R ρ ν : ℝ) : ℂ) • MvPolynomial.X (ρ, a, α)

theorem genJetImageB_zero (R : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) :
    genJetImageB R 0 (ν, a, α)
      = ∑ ρ, ((R ρ ν : ℝ) : ℂ) • MvPolynomial.X (ρ, a, α) := rfl

theorem genJetImageB_succ (R : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) :
    genJetImageB R (m + 1) (ν, a, α)
      = if _h : 0 < ∑ i, α i then
          ∑ ρ, ((R ρ (firstShiftIdx α) : ℝ) : ℂ) •
            coordDeriv ρ (genJetImageB R m
              (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)))
        else ∑ ρ, ((R ρ ν : ℝ) : ℂ) • MvPolynomial.X (ρ, a, α) := rfl

theorem genJetImageB_budget (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ (m : ℕ) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ), (∑ i, α i) ≤ m →
      genJetImageB R m (ν, a, α) = genJetImageB R (∑ i, α i) (ν, a, α) := by
  intro m
  induction m with
  | zero =>
    intro ν a α hle
    have hs : (∑ i, α i) = 0 := by omega
    rw [hs]
  | succ m ih =>
    intro ν a α hle
    by_cases h : 0 < ∑ i, α i
    · rw [show (∑ i, α i) = (∑ i, α i - 1) + 1 from by omega,
        genJetImageB_succ R (∑ i, α i - 1) ν a α, dif_pos h,
        genJetImageB_succ R m ν a α, dif_pos h]
      rw [ih ν a (Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))
        (by have := sum_update_pred α (firstShiftIdx_sum_pos h); omega),
        sum_update_pred α (firstShiftIdx_sum_pos h)]
    · have hs : (∑ i, α i) = 0 := by omega
      rw [genJetImageB_succ R m ν a α, dif_neg h, hs, genJetImageB_zero]

noncomputable def genJetImage (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Jet n) : CoordPoly n :=
  genJetImageB R (∑ i, w.2.2 i) w

theorem genJetImage_eq (R : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) :
    genJetImage R (ν, a, α) = genJetImageB R (∑ i, α i) (ν, a, α) := rfl

theorem genJetImage_budget (R : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) (m : ℕ) (h : (∑ i, α i) ≤ m) :
    genJetImage R (ν, a, α) = genJetImageB R m (ν, a, α) :=
  (genJetImageB_budget R m ν a α h).symm

theorem genJetImage_zero (R : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) (h : (∑ i, α i) = 0) :
    genJetImage R (ν, a, α)
      = ∑ ρ, ((R ρ ν : ℝ) : ℂ) • MvPolynomial.X (ρ, a, α) := by
  rw [genJetImage_eq, h, genJetImageB_zero]

theorem genJetImage_step (R : Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) (h : 0 < ∑ i, α i) :
    genJetImage R (ν, a, α)
      = ∑ ρ, ((R ρ (firstShiftIdx α) : ℝ) : ℂ) •
          coordDeriv ρ (genJetImage R
            (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))) := by
  have hsum : (∑ i, α i) = (∑ i, α i - 1) + 1 := by omega
  rw [genJetImage_eq, hsum, genJetImageB_succ R (∑ i, α i - 1) ν a α, dif_pos h,
    ← genJetImage_budget R ν a
      (Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) (∑ i, α i - 1)
      (by rw [sum_update_pred α (firstShiftIdx_sum_pos h)])]

theorem genJetImage_drop (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ (s : ℕ) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ) (μ : Fin 4) (v : ℕ),
      (∑ i, α i) = s → 0 < s → v + 1 = α μ →
      genJetImage R (ν, a, α)
        = ∑ ρ, ((R ρ μ : ℝ) : ℂ) •
            coordDeriv ρ (genJetImage R (ν, a, Function.update α μ v)) := by
  intro s
  induction s with
  | zero =>
    intro ν a α μ v hsum hpos _
    omega
  | succ s ih =>
    intro ν a α μ v hsum hpos hv
    by_cases hcase : μ = firstShiftIdx α
    · subst hcase
      have hv' : v = α (firstShiftIdx α) - 1 := by omega
      rw [hv']
      exact genJetImage_step R ν a α (by omega)
    · rw [show v = α μ - 1 from by omega]
      have hμ₀ : 0 < α (firstShiftIdx α) := firstShiftIdx_sum_pos (by omega)
      have h2 : 2 ≤ ∑ i, α i := by
        have hpair : (∑ i ∈ ({μ, firstShiftIdx α} : Finset (Fin 4)), α i)
            = α μ + α (firstShiftIdx α) := by
          rw [Finset.sum_insert (by simp [hcase]), Finset.sum_singleton]
        have hsub := Finset.sum_le_sum_of_subset (f := α)
          (show ({μ, firstShiftIdx α} : Finset (Fin 4)) ⊆ Finset.univ from by
            intros i _; exact Finset.mem_univ i)
        omega
      have hpos' : 0 < s := by omega
      have hdd : Function.update (Function.update α μ (α μ - 1)) (firstShiftIdx α)
            (α (firstShiftIdx α) - 1)
          = Function.update (Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) μ
            (α μ - 1) := by
        funext ρ
        by_cases hρμ : ρ = μ
        · subst hρμ
          simp [hcase]
        · by_cases hρμ₀ : ρ = firstShiftIdx α
          · subst hρμ₀
            simp [Ne.symm hcase]
          · simp [hρμ, hρμ₀]
      have IH₁ := ih ν a (Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) μ
        (α μ - 1)
        (by have := sum_update_pred α hμ₀; omega)
        hpos'
        (by simp only [Function.update_apply, if_neg hcase]; omega)
      have IH₂ := ih ν a (Function.update α μ (α μ - 1)) (firstShiftIdx α)
        (α (firstShiftIdx α) - 1)
        (by have := sum_update_pred α (by omega : 0 < α μ); omega)
        hpos'
        (by simp only [Function.update_apply, if_neg (Ne.symm hcase)]; omega)
      have e1 : genJetImage R (ν, a, α)
          = ∑ ρ, ∑ ρ', ((R ρ (firstShiftIdx α) * R ρ' μ : ℝ) : ℂ) •
              coordDeriv ρ (coordDeriv ρ' (genJetImage R (ν, a,
                Function.update (Function.update α (firstShiftIdx α)
                  (α (firstShiftIdx α) - 1)) μ (α μ - 1)))) := by
        rw [genJetImage_step R ν a α (by omega), IH₁]
        simp only [map_sum, Finset.smul_sum, map_smul]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
        rw [smul_smul, Complex.ofReal_mul]
      have e2 : (∑ ρ, ((R ρ μ : ℝ) : ℂ) •
            coordDeriv ρ (genJetImage R (ν, a, Function.update α μ (α μ - 1))))
          = ∑ ρ, ∑ ρ', ((R ρ (firstShiftIdx α) * R ρ' μ : ℝ) : ℂ) •
              coordDeriv ρ (coordDeriv ρ' (genJetImage R (ν, a,
                Function.update (Function.update α (firstShiftIdx α)
                  (α (firstShiftIdx α) - 1)) μ (α μ - 1)))) := by
        rw [IH₂]
        simp only [map_sum, Finset.smul_sum, map_smul]
        rw [sum2_swap]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
        rw [smul_smul, mul_comm, Complex.ofReal_mul, coordDeriv_comm, hdd]
      rw [e1, e2]

noncomputable def genTransformPoly (R : Matrix (Fin 4) (Fin 4) ℝ) :
    CoordPoly n →ₗ[ℂ] CoordPoly n where
  toFun P := MvPolynomial.bind₁ (genJetImage R) P
  map_add' := map_add _
  map_smul' := fun c P => by
    rw [show (c • P : CoordPoly n) = MvPolynomial.C c * P from (MvPolynomial.C_mul').symm,
      map_mul, MvPolynomial.bind₁_C_right,
      show ((RingHom.id ℂ) c • (MvPolynomial.bind₁ (genJetImage R) P : CoordPoly n))
        = MvPolynomial.C c * MvPolynomial.bind₁ (genJetImage R) P
        from (MvPolynomial.C_mul').symm]

theorem genTransformPoly_X (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Jet n) :
    genTransformPoly R (MvPolynomial.X w) = genJetImage R w :=
  MvPolynomial.bind₁_X_right (genJetImage R) w

theorem genTransformPoly_C (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) :
    genTransformPoly (n := n) R (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.bind₁_C_right (genJetImage R) c

theorem genTransformPoly_smul (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) (P : CoordPoly n) :
    genTransformPoly (n := n) R (c • P) = c • genTransformPoly R P := by
  show MvPolynomial.bind₁ (genJetImage R) (c • P)
    = c • MvPolynomial.bind₁ (genJetImage R) P
  rw [show (c • P : CoordPoly n) = MvPolynomial.C c * P from (MvPolynomial.C_mul').symm,
    map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.C_mul']

theorem genTransformPoly_prod (R : Matrix (Fin 4) (Fin 4) ℝ) (P Q : CoordPoly n) :
    genTransformPoly (n := n) R (P * Q) = genTransformPoly R P * genTransformPoly R Q := by
  show MvPolynomial.bind₁ (genJetImage R) (P * Q)
    = MvPolynomial.bind₁ (genJetImage R) P * MvPolynomial.bind₁ (genJetImage R) Q
  rw [map_mul]

theorem genTransformPoly_sum (R : Matrix (Fin 4) (Fin 4) ℝ) {ι : Type*} (s : Finset ι)
    (g : ι → CoordPoly n) :
    genTransformPoly R (∑ i ∈ s, g i) = ∑ i ∈ s, genTransformPoly R (g i) := map_sum _ _ _

theorem genTransformPoly_prod' {ι : Type*} (R : Matrix (Fin 4) (Fin 4) ℝ)
    (s : Finset ι) (g : ι → CoordPoly n) :
    genTransformPoly R (∏ k ∈ s, g k) = ∏ k ∈ s, genTransformPoly R (g k) :=
  map_prod (MvPolynomial.bind₁ (genJetImage R)) g s

theorem genTransformPoly_one_poly (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genTransformPoly (n := n) R 1 = 1 := by
  show MvPolynomial.bind₁ (genJetImage R) 1 = 1
  rw [map_one]

theorem genTransformPoly_algebraMap (R : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) :
    genTransformPoly R (algebraMap ℂ (CoordPoly n) c) = algebraMap ℂ (CoordPoly n) c := by
  show genTransformPoly R (MvPolynomial.C c) = MvPolynomial.C c
  exact genTransformPoly_C R c

theorem coordDeriv_const (μ : Fin 4) (c : ℂ) :
    coordDeriv (n := n) μ (MvPolynomial.C c) = 0 := by
  show coordDerivD (n := n) μ (MvPolynomial.C c) = 0
  rw [MvPolynomial.C_apply, coordDerivD_monomial]
  simp

theorem coordDeriv_X' (μ : Fin 4) (w : Jet n) :
    coordDeriv (n := n) μ (MvPolynomial.X w) = MvPolynomial.X (raiseVar μ w) := by
  show coordDerivD (n := n) μ (MvPolynomial.X w) = _
  rw [coordDerivD_X]
  rfl

theorem genTransformPoly_coordDeriv_X (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4)
    (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ) :
    genTransformPoly R (coordDeriv μ (MvPolynomial.X (ν, a, α)))
      = ∑ ρ, ((R ρ μ : ℝ) : ℂ) •
          coordDeriv ρ (genTransformPoly R (MvPolynomial.X (ν, a, α))) := by
  rw [coordDeriv_X', genTransformPoly_X, genTransformPoly_X,
    show raiseVar μ (ν, a, α) = (ν, a, shiftJet μ α) from rfl]
  have hshift : Function.update (shiftJet μ α) μ (shiftJet μ α μ - 1) = α := by
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ
      simp [shiftJet]
    · simp [shiftJet, hρ]
  rw [genJetImage_drop R (∑ i, shiftJet μ α i) ν a (shiftJet μ α) μ
    (shiftJet μ α μ - 1) rfl
    (by have := shiftJet_sum μ α; omega)
    (by simp only [shiftJet, Function.update_self]; omega)]
  rw [hshift]

theorem genTransformPoly_coordDeriv (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4)
    (P : CoordPoly n) :
    genTransformPoly R (coordDeriv μ P)
      = ∑ ρ, ((R ρ μ : ℝ) : ℂ) • coordDeriv ρ (genTransformPoly R P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [coordDeriv_const, genTransformPoly_C]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, smul_add, Finset.sum_add_distrib]
  | mul_X p w ihp =>
    obtain ⟨ν, a, α⟩ := w
    rw [show p * MvPolynomial.X (ν, a, α) = MvPolynomial.X (ν, a, α) * p from mul_comm p _,
      coordDeriv_leibniz, map_add, genTransformPoly_prod, genTransformPoly_prod,
      genTransformPoly_coordDeriv_X R μ ν a α, ihp, genTransformPoly_prod]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [coordDeriv_leibniz ρ (genTransformPoly R (X (ν, a, α))) (genTransformPoly R p),
      smul_mul_assoc, mul_smul_comm, ← smul_add]

theorem genJetImage_one (n : ℕ) :
    ∀ (s : ℕ) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ), (∑ i, α i) = s →
      genJetImage (1 : Matrix (Fin 4) (Fin 4) ℝ) (ν, a, α) = MvPolynomial.X (ν, a, α) := by
  intro s
  induction s with
  | zero =>
    intro ν a α hsum
    rw [genJetImage_zero (1 : Matrix (Fin 4) (Fin 4) ℝ) ν a α hsum,
      Finset.sum_eq_single ν ?_ ?_]
    · simp
    · intro ρ _ hρ
      simp [hρ]
    · intro hν
      exact absurd (Finset.mem_univ ν) hν
  | succ s ih =>
    intro ν a α hsum
    have hμ₀ : 0 < α (firstShiftIdx α) := firstShiftIdx_sum_pos (by omega)
    have hpred : ∑ i, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1) i = s := by
      rw [sum_update_pred α hμ₀]; omega
    rw [genJetImage_step (1 : Matrix (Fin 4) (Fin 4) ℝ) ν a α (by omega),
      Finset.sum_eq_single (firstShiftIdx α) ?_ ?_]
    · rw [Matrix.one_apply, if_pos rfl, Complex.ofReal_one, one_smul, ih ν a _ hpred,
        coordDeriv_X']
      show MvPolynomial.X (raiseVar (firstShiftIdx α) (ν, a,
        Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))) = MvPolynomial.X (ν, a, α)
      rw [show raiseVar (firstShiftIdx α) (ν, a,
          Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) = (ν, a, α) from by
        simp only [raiseVar, Prod.mk.injEq, true_and]
        funext ρ
        by_cases hρ : ρ = firstShiftIdx α
        · subst hρ
          simp only [shiftJet, Function.update_apply, reduceIte]
          omega
        · simp only [shiftJet, Function.update_apply, if_neg hρ]]
    · intro ρ _ hρ
      simp [hρ]
    · intro hν
      exact absurd (Finset.mem_univ (firstShiftIdx α)) hν

theorem genJetImage_one' (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ) :
    genJetImage (1 : Matrix (Fin 4) (Fin 4) ℝ) (ν, a, α) = MvPolynomial.X (ν, a, α) :=
  genJetImage_one n _ ν a α rfl

theorem genTransformPoly_id :
    genTransformPoly (n := n) (1 : Matrix (Fin 4) (Fin 4) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun P => ?_
  induction P using MvPolynomial.induction_on with
  | C c => simp [genTransformPoly_C, LinearMap.id_apply]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, LinearMap.id_apply]
  | mul_X p w ihp =>
    obtain ⟨ν, a, α⟩ := w
    simp only [genTransformPoly_prod, genTransformPoly_X, genJetImage_one', ihp,
      LinearMap.id_apply]

theorem genMatrixEntry_mul (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) (ν ρ : Fin 4) :
    (((R1 * R2) ρ ν : ℝ) : ℂ)
      = ∑ κ, (((R2 κ ν : ℝ) : ℂ) * ((R1 ρ κ : ℝ) : ℂ)) := by
  rw [Matrix.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun κ _ => mul_comm _ _

theorem genJetImage_mul_matrices (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ (s : ℕ) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ), (∑ i, α i) = s →
      genJetImage (R1 * R2) (ν, a, α) = genTransformPoly R1 (genJetImage R2 (ν, a, α)) := by
  intro s
  induction s with
  | zero =>
    intro ν a α hsum
    have hL : ∀ ρ : Fin 4, (((R1 * R2) ρ ν : ℝ) : ℂ) •
        (MvPolynomial.X (ρ, a, α) : CoordPoly n)
        = ∑ κ, (((R2 κ ν : ℝ) : ℂ) * ((R1 ρ κ : ℝ) : ℂ)) •
            (MvPolynomial.X (ρ, a, α) : CoordPoly n) := by
      intro ρ
      rw [genMatrixEntry_mul R1 R2 ν ρ, coordPoly_sum_smul]
    simp only [genJetImage_zero (R1 * R2) ν a α hsum, genJetImage_zero R2 ν a α hsum,
      hL, genTransformPoly_sum, genTransformPoly_smul, genTransformPoly_X,
      genJetImage_zero R1 _ a α hsum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  | succ s ih =>
    intro ν a α hsum
    have hμ₀ : 0 < α (firstShiftIdx α) := firstShiftIdx_sum_pos (by omega)
    have hpred : ∑ i, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1) i = s := by
      rw [sum_update_pred α hμ₀]; omega
    have hL : ∀ ρ : Fin 4, (((R1 * R2) ρ (firstShiftIdx α) : ℝ) : ℂ) •
        coordDeriv ρ (genJetImage (R1 * R2) (ν, a,
          Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)))
        = ∑ κ, (((R2 κ (firstShiftIdx α) : ℝ) : ℂ) * ((R1 ρ κ : ℝ) : ℂ)) •
            coordDeriv ρ (genJetImage (R1 * R2) (ν, a,
              Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))) := by
      intro ρ
      rw [genMatrixEntry_mul R1 R2 (firstShiftIdx α) ρ, coordPoly_sum_smul]
    simp only [genJetImage_step (R1 * R2) ν a α (by omega),
      genJetImage_step R2 ν a α (by omega), hL, genTransformPoly_sum,
      genTransformPoly_smul, genTransformPoly_coordDeriv R1, Finset.smul_sum,
      ← ih ν a (Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) hpred,
      smul_smul]
    rw [Finset.sum_comm]

theorem genJetImage_mul (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) (w : Jet n) :
    genJetImage (R1 * R2) w = genTransformPoly R1 (genJetImage R2 w) := by
  obtain ⟨ν, a, α⟩ := w
  exact genJetImage_mul_matrices R1 R2 (∑ i, α i) ν a α rfl

theorem genTransformPoly_mul_matrices (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) :
    genTransformPoly (n := n) (R1 * R2)
      = (genTransformPoly R1).comp (genTransformPoly R2) := by
  refine LinearMap.ext fun P => ?_
  induction P using MvPolynomial.induction_on with
  | C c => simp [genTransformPoly_C]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, LinearMap.comp_apply]
  | mul_X p w ihp =>
    obtain ⟨ν, a, α⟩ := w
    simp only [genTransformPoly_prod, genTransformPoly_X, genJetImage_mul, ihp,
      LinearMap.comp_apply]

theorem classicalDim_sumGen_le {ι : Type*} (s : Finset ι) (f : ι → CoordPoly n) :
    classicalDim n (∑ i ∈ s, f i) ≤ s.sup (fun i => classicalDim n (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [classicalDim_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (classicalDim_add_le n _ _).trans (max_le_max le_rfl ih)

theorem classicalDim_prodGen_le {ι : Type*} (s : Finset ι) (g : ι → CoordPoly n) :
    classicalDim n (∏ i ∈ s, g i) ≤ ∑ i ∈ s, classicalDim n (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [classicalDim_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine le_trans (classicalDim_mul_le n _ _) ?_
    omega

theorem classicalDim_pow_le (g : CoordPoly n) :
    ∀ k : ℕ, classicalDim n (g ^ k) ≤ k * classicalDim n g
  | 0 => by rw [pow_zero, classicalDim_one]; exact Nat.zero_le _
  | k + 1 => by
      rw [pow_succ]
      refine le_trans (classicalDim_mul_le n _ _) ?_
      rw [Nat.succ_mul]
      exact add_le_add (classicalDim_pow_le g k) (le_refl _)

theorem classicalDim_genJetImage_le (R : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ (s : ℕ) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ), (∑ i, α i) = s →
      classicalDim n (genJetImage R (ν, a, α)) ≤ wtVar (ν, a, α) := by
  intro s
  induction s with
  | zero =>
    intro ν a α hsum
    rw [genJetImage_zero R ν a α hsum]
    refine le_trans (classicalDim_sumGen_le Finset.univ _) ?_
    refine Finset.sup_le fun ρ _ => ?_
    by_cases hc : ((R ρ ν : ℝ) : ℂ) = 0
    · rw [hc, zero_smul, classicalDim_zero]
      exact Nat.zero_le _
    · rw [classicalDim_smul n hc, classicalDim_X]
      have hw : ∀ ρ' : Fin 4, wtVar (ρ', a, α) = 1 := by
        intro ρ'
        simp only [wtVar, hsum]
      rw [hw ρ, hw ν]
  | succ s ih =>
    intro ν a α hsum
    have hμ₀ : 0 < α (firstShiftIdx α) := firstShiftIdx_sum_pos (by omega)
    have hpred : ∑ i, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1) i = s := by
      rw [sum_update_pred α hμ₀]; omega
    rw [genJetImage_step R ν a α (by omega)]
    refine le_trans (classicalDim_sumGen_le Finset.univ _) ?_
    refine Finset.sup_le fun ρ _ => ?_
    by_cases hc : ((R ρ (firstShiftIdx α) : ℝ) : ℂ) = 0
    · rw [hc, zero_smul, classicalDim_zero]
      exact Nat.zero_le _
    · rw [classicalDim_smul n hc]
      calc classicalDim n (coordDeriv ρ (genJetImage R
              (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))))
          ≤ classicalDim n (genJetImage R
              (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1))) + 1 :=
            classicalDim_coordDeriv_le n ρ _
        _ ≤ wtVar (ν, a, Function.update α (firstShiftIdx α) (α (firstShiftIdx α) - 1)) + 1 := by
            have h := ih ν a (Function.update α (firstShiftIdx α)
              (α (firstShiftIdx α) - 1)) hpred
            omega
        _ ≤ wtVar (ν, a, α) := by
            simp only [wtVar, hsum, hpred]
            omega

theorem genTransformPoly_dim (R : Matrix (Fin 4) (Fin 4) ℝ) (P : CoordPoly n) :
    classicalDim n (genTransformPoly R P) ≤ classicalDim n P := by
  classical
  have h1 : P = ∑ β ∈ P.support, (P.coeff β) • MvPolynomial.monomial β 1 := by
    refine (MvPolynomial.as_sum P).trans (Finset.sum_congr rfl fun β _ => ?_)
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hP : genTransformPoly R P
      = ∑ β ∈ P.support, (P.coeff β) • genTransformPoly R (MvPolynomial.monomial β 1) := by
    conv_lhs => rw [h1]
    rw [genTransformPoly_sum]
    exact Finset.sum_congr rfl fun β _ => genTransformPoly_smul R _ _
  rw [hP]
  refine le_trans (classicalDim_sumGen_le _ _) ?_
  refine Finset.sup_le fun β hβ => ?_
  by_cases hc : P.coeff β = 0
  · rw [hc, zero_smul, classicalDim_zero]
    exact Nat.zero_le _
  · rw [classicalDim_smul n hc]
    have hm : genTransformPoly R (MvPolynomial.monomial β 1)
        = MvPolynomial.C (1 : ℂ) * ∏ i ∈ β.support, genJetImage R i ^ β i := by
      show MvPolynomial.bind₁ (genJetImage R) (MvPolynomial.monomial β 1) = _
      rw [MvPolynomial.bind₁_monomial]
    calc classicalDim n (genTransformPoly R (MvPolynomial.monomial β 1))
        = classicalDim n (MvPolynomial.C (1 : ℂ) * ∏ i ∈ β.support, genJetImage R i ^ β i) := by
            rw [hm]
      _ ≤ classicalDim n (∏ i ∈ β.support, genJetImage R i ^ β i) := by
            refine le_trans (classicalDim_mul_le n _ _) ?_
            rw [classicalDim_C]
            omega
      _ ≤ ∑ i ∈ β.support, classicalDim n (genJetImage R i ^ β i) :=
            classicalDim_prodGen_le _ _
      _ ≤ ∑ i ∈ β.support, β i * classicalDim n (genJetImage R i) :=
            Finset.sum_le_sum fun i _ => classicalDim_pow_le _ _
      _ ≤ ∑ i ∈ β.support, β i * wtVar i :=
            Finset.sum_le_sum fun i _ =>
              Nat.mul_le_mul_left (β i) (classicalDim_genJetImage_le R (∑ j, i.2.2 j)
                i.1 i.2.1 i.2.2 rfl)
      _ = wtE β := by rw [wtE, Finsupp.sum]
      _ ≤ classicalDim n P := wtE_le_classicalDim n hβ

end TransformLayer

/-! ### 2. Lorentz Substitution on Ambient Fields -/

section TransformLieLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false

theorem sum4_block_comm {ι κ ι' κ' M : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [AddCommMonoid M] (g : ι → κ → ι' → κ' → M) :
    (∑ i, ∑ j, ∑ ρ, ∑ k, g i j ρ k) = (∑ ρ, ∑ k, ∑ i, ∑ j, g i j ρ k) := by
  trans ∑ p : ι × κ, ∑ q : ι' × κ', g p.1 p.2 q.1 q.2
  · rw [← Fintype.sum_prod_type' (f := fun i j => ∑ ρ, ∑ k, g i j ρ k)]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Fintype.sum_prod_type' (fun ρ k => g z.1 z.2 ρ k)).symm
  · rw [← Fintype.sum_prod_type' (f := fun ρ k => ∑ i, ∑ j, g i j ρ k)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact Fintype.sum_prod_type' (fun i j => g i j w.1 w.2)

theorem sum2_swap_types {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (H : α → β → M) :
    (∑ a, ∑ b, H a b) = (∑ b, ∑ a, H a b) := by
  calc ∑ a, ∑ b, H a b
      = ∑ p : α × β, H p.1 p.2 := (Fintype.sum_prod_type' H).symm
    _ = ∑ q : β × α, H q.2 q.1 := Fintype.sum_equiv (Equiv.prodComm α β) _ _ fun _ => rfl
    _ = ∑ b, ∑ a, H a b := Fintype.sum_prod_type' (fun b a => H a b)

def genTransformLie (R : Matrix (Fin 4) (Fin 4) ℝ) : genAmb G →ₗ[ℝ] genAmb G :=
  LinearMap.llcomp ℝ (LieCarrier G) (CoordPoly (genRank G)) (CoordPoly (genRank G))
    (LinearMap.restrictScalars ℝ (genTransformPoly (n := genRank G) R))

theorem genTransformLie_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ : genAmb G) (X : LieCarrier G) :
    (genTransformLie G R Φ) X = genTransformPoly R (Φ X) := rfl

theorem genTransformLie_id :
    genTransformLie G (1 : Matrix (Fin 4) (Fin 4) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun Φ => LinearMap.ext fun X => ?_
  show genTransformPoly (1 : Matrix (Fin 4) (Fin 4) ℝ) (Φ X) = Φ X
  rw [genTransformPoly_id, LinearMap.id_apply]

theorem genTransformLie_mul_matrices (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) :
    genTransformLie G (R1 * R2) = (genTransformLie G R1).comp (genTransformLie G R2) := by
  refine LinearMap.ext fun Φ => LinearMap.ext fun X => ?_
  rw [genTransformLie_apply, LinearMap.comp_apply, genTransformLie_apply,
    genTransformLie_apply, genTransformPoly_mul_matrices, LinearMap.comp_apply]

theorem genTransformLie_brkTerm (R : Matrix (Fin 4) (Fin 4) ℝ) (W : LieCarrier G)
    (s : CoordPoly (genRank G)) :
    genTransformLie G R (genBrkTerm G W s)
      = genBrkTerm G W (genTransformPoly R s) := by
  refine LinearMap.ext fun X => ?_
  rw [genTransformLie_apply, genBrkTerm_apply, genBrkTerm_apply, genTransformPoly_smul]

theorem genTransformLie_brk (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ Ψ : genAmb G) :
    genTransformLie G R (genBrk G Φ Ψ)
      = genBrk G (genTransformLie G R Φ) (genTransformLie G R Ψ) := by
  rw [genBrk, genBrk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [genTransformLie_brkTerm, genTransformPoly_prod, genTransformLie_apply,
    genTransformLie_apply]

theorem genTransformPoly_AcoordL (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Y : LieCarrier G) :
    genTransformPoly R (AcoordL G μ Y)
      = ∑ ρ, (((R ρ μ : ℝ) : ℂ)) • AcoordL G ρ Y := by
  rw [AcoordL_apply, map_sum]
  trans (∑ a : Fin (genRank G), ∑ ρ : Fin 4,
      (((genBasis G).repr Y a : ℝ) : ℂ) •
        (((R ρ μ : ℝ) : ℂ) • MvPolynomial.X (ρ, a, 0)) :
    CoordPoly (genRank G))
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [genTransformPoly_smul, genTransformPoly_X, genJetImage_zero R μ a 0 (by simp),
      Finset.smul_sum]
  · rw [sum2_swap_types]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [AcoordL_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_comm]

theorem genTransformLie_deriv_AcoordL (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4)
    (X : LieCarrier G) :
    genTransformPoly R (genDeriv G μ (AcoordL G ν) X)
      = ∑ ρ, ∑ κ, (((R ρ μ * R κ ν : ℝ) : ℂ)) • (genDeriv G ρ (AcoordL G κ) X) := by
  rw [genDeriv_apply, genTransformPoly_coordDeriv, genTransformPoly_AcoordL]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [map_smul, smul_smul, genDeriv_apply, ← Complex.ofReal_mul]

theorem genTransformLie_brk_AcoordL (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4)
    (X : LieCarrier G) :
    genTransformPoly R ((genBrk G (AcoordL G μ) (AcoordL G ν)) X)
      = ∑ ρ, ∑ κ, (((R ρ μ * R κ ν : ℝ) : ℂ)) •
          ((genBrk G (AcoordL G ρ) (AcoordL G κ)) X) := by
  have hL : genTransformPoly R ((genBrk G (AcoordL G μ) (AcoordL G ν)) X)
      = ∑ i, ∑ j, ∑ ρ, ∑ κ,
          (((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) *
              (((R ρ μ : ℝ) : ℂ) * ((R κ ν : ℝ) : ℂ))) •
            (AcoordL G ρ (genE G i) * AcoordL G κ (genE G j)) := by
    rw [genBrk_apply]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [genTransformPoly_smul, genTransformPoly_prod,
      genTransformPoly_AcoordL G R μ (genE G i),
      genTransformPoly_AcoordL G R ν (genE G j)]
    rw [Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← smul_smul, ← smul_mul_smul_comm]
  have hR : (∑ ρ, ∑ κ, (((R ρ μ * R κ ν : ℝ) : ℂ)) •
          ((genBrk G (AcoordL G ρ) (AcoordL G κ)) X))
      = ∑ ρ, ∑ κ, ∑ i, ∑ j,
          (((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) *
              (((R ρ μ : ℝ) : ℂ) * ((R κ ν : ℝ) : ℂ))) •
            (AcoordL G ρ (genE G i) * AcoordL G κ (genE G j)) := by
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
    rw [genBrk_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm, smul_smul, Complex.ofReal_mul]
  rw [hL, hR]
  exact sum4_block_comm (fun i j ρ κ => (((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) *
    (((R ρ μ : ℝ) : ℂ) * ((R κ ν : ℝ) : ℂ))) •
    (AcoordL G ρ (genE G i) * AcoordL G κ (genE G j)))

theorem genTransformLie_F (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    genTransformLie G R (genF0 G (AcoordL G) μ ν)
      = ∑ ρ, ∑ κ, (((R ρ μ * R κ ν : ℝ) : ℂ)) • genF0 G (AcoordL G) ρ κ := by
  refine LinearMap.ext fun X => ?_
  have h2 : (∑ ρ, ∑ κ, (((R ρ ν * R κ μ : ℝ) : ℂ)) • (genDeriv G ρ (AcoordL G κ) X))
      = (∑ ρ, ∑ κ, (((R ρ μ * R κ ν : ℝ) : ℂ)) • (genDeriv G κ (AcoordL G ρ) X)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_comm]
  rw [genTransformLie_apply, genF0, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub, genTransformLie_deriv_AcoordL, genTransformLie_deriv_AcoordL,
    genTransformLie_brk_AcoordL]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, genF0,
    LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2]

end TransformLieLayer

/-! ### 3. Lorentz Covariance and Conjugation of Pairings & Contractions -/

section TransformInvLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false

theorem genTransformLie_trace_pair (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Φ Ψ : genAmb G) :
    genTransformPoly R (genTracePair G Φ Ψ)
      = genTracePair G (genTransformLie G R Φ) (genTransformLie G R Ψ) := by
  rw [genTracePair, genTracePair, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show genTransformPoly R (Φ (genE G i) * Ψ (genE G i))
      = genTransformPoly R (Φ (genE G i)) * genTransformPoly R (Ψ (genE G i))
  rw [genTransformPoly_prod]

theorem genTransformLie_invContract (R : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) (Φ : Fin m → genAmb G) :
    genTransformPoly R (genInvContract G m T Φ)
      = genInvContract G m T (fun k => genTransformLie G R (Φ k)) := by
  rw [genInvContract_apply, genInvContract_apply, genTransformPoly_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  show genTransformPoly R (((T fun k => genE G (idx k) : ℝ) : ℂ) •
      ∏ j : Fin m, Φ j (genE G (idx j)))
    = ((T fun k => genE G (idx k) : ℝ) : ℂ) •
      ∏ j : Fin m, genTransformPoly R (Φ j (genE G (idx j)))
  rw [genTransformPoly_smul, genTransformPoly_prod']

theorem genConj_AcoordL (ρ : Fin 4) (Y : LieCarrier G) :
    genConj G (AcoordL G ρ Y) = AcoordL G ρ Y := by
  rw [AcoordL_apply, genConj, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  show genConj G ((((genBasis G).repr Y a : ℝ) : ℂ) • MvPolynomial.X (ρ, a, 0))
      = (((genBasis G).repr Y a : ℝ) : ℂ) • MvPolynomial.X (ρ, a, 0)
  rw [genConj_smul, genConj, MvPolynomial.map_X, starRingEnd_ofReal']

theorem genConj_coordDeriv (μ : Fin 4) (p : genPoly G) :
    genConj G (coordDeriv μ p) = coordDeriv μ (genConj G p) := by
  have hsmul : ∀ (c : ℂ) (q : genPoly G),
      MvPolynomial.map (starRingEnd ℂ) (c • q)
        = (starRingEnd ℂ) c • MvPolynomial.map (starRingEnd ℂ) q := by
    intro c q
    rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, smul_eq_C_mul]
  have hmon : ∀ (s : Jet (genRank G) →₀ ℕ) (r : ℂ),
      genConj G (coordDeriv μ (MvPolynomial.monomial s r))
        = coordDerivD μ (MvPolynomial.monomial s ((starRingEnd ℂ) r)) := by
    intro s r
    have h1 : genConj G (coordDeriv μ (MvPolynomial.monomial s r))
        = MvPolynomial.map (starRingEnd ℂ)
            (coordDerivD μ (MvPolynomial.monomial s r)) := rfl
    rw [h1, coordDerivD_monomial, coordDerivD_monomial, hsmul]
    refine congrArg (HSMul.hSMul ((starRingEnd ℂ) r)) ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul, MvPolynomial.map_monomial, map_one, starRingEnd_natCast']
  have hexpand : coordDeriv μ p
      = ∑ d ∈ p.support, coordDeriv μ (MvPolynomial.monomial d (p.coeff d)) := by
    show coordDerivD μ p
      = ∑ d ∈ p.support, coordDerivD μ (MvPolynomial.monomial d (p.coeff d))
    rw [congrArg (coordDerivD μ) (MvPolynomial.as_sum p), map_sum]
  have hconj : genConj G p
      = ∑ d ∈ p.support, MvPolynomial.monomial d ((starRingEnd ℂ) (p.coeff d)) := by
    rw [genConj, MvPolynomial.as_sum (MvPolynomial.map (starRingEnd ℂ) p)]
    have hsup : (MvPolynomial.map (starRingEnd ℂ) p).support = p.support :=
      genConj_support G p
    rw [hsup]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact congrArg (MvPolynomial.monomial d)
      (MvPolynomial.coeff_map (starRingEnd ℂ) p d)
  rw [hexpand, hconj, genConj, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => hmon d (p.coeff d)

theorem genConj_brk_conj (Φ Ψ : genAmb G)
    (hΦ : ∀ Z : LieCarrier G, genConj G (Φ Z) = Φ Z)
    (hΨ : ∀ Z : LieCarrier G, genConj G (Ψ Z) = Ψ Z)
    (X : LieCarrier G) :
    genConj G ((genBrk G Φ Ψ) X) = (genBrk G Φ Ψ) X := by
  rw [genBrk_apply, genConj, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show genConj G (((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
      (Φ (genE G i) * Ψ (genE G j)))
    = ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
      (Φ (genE G i) * Ψ (genE G j))
  rw [genConj_smul, genConj_mul, hΦ, hΨ, starRingEnd_ofReal']

theorem genConj_genF0_AcoordL (μ ν : Fin 4) (X : LieCarrier G) :
    genConj G (genF0 G (AcoordL G) μ ν X) = genF0 G (AcoordL G) μ ν X := by
  show genConj G (coordDeriv μ (AcoordL G ν X) - coordDeriv ν (AcoordL G μ X)
      + (genBrk G (AcoordL G μ) (AcoordL G ν)) X)
    = coordDeriv μ (AcoordL G ν X) - coordDeriv ν (AcoordL G μ X)
      + (genBrk G (AcoordL G μ) (AcoordL G ν)) X
  rw [genConj, map_add, map_sub]
  have hcdμ : ∀ q : genPoly G, MvPolynomial.map (starRingEnd ℂ) (coordDeriv μ q)
      = coordDeriv μ (MvPolynomial.map (starRingEnd ℂ) q) :=
    fun q => genConj_coordDeriv G μ q
  have hcdν : ∀ q : genPoly G, MvPolynomial.map (starRingEnd ℂ) (coordDeriv ν q)
      = coordDeriv ν (MvPolynomial.map (starRingEnd ℂ) q) :=
    fun q => genConj_coordDeriv G ν q
  have hALν : MvPolynomial.map (starRingEnd ℂ) (AcoordL G ν X) = AcoordL G ν X :=
    genConj_AcoordL G ν X
  have hALμ : MvPolynomial.map (starRingEnd ℂ) (AcoordL G μ X) = AcoordL G μ X :=
    genConj_AcoordL G μ X
  have hbrk : MvPolynomial.map (starRingEnd ℂ)
      ((genBrk G (AcoordL G μ) (AcoordL G ν)) X)
    = (genBrk G (AcoordL G μ) (AcoordL G ν)) X :=
    genConj_brk_conj G (AcoordL G μ) (AcoordL G ν)
      (fun Z => genConj_AcoordL G _ Z) (fun Z => genConj_AcoordL G _ Z) X
  rw [hcdμ, hALν, hcdν, hALμ, hbrk]

theorem genConj_invContract_F (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (_hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (μ ν : Fin m → Fin 4) :
    genConj G (genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k)))
      = genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k)) := by
  have hprod : ∀ (s : Finset (Fin m)) (Q : Fin m → genPoly G),
      genConj G (∏ j ∈ s, Q j) = ∏ j ∈ s, genConj G (Q j) := by
    intro s Q
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, genConj_one, Finset.prod_empty]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, genConj_mul, ih]
  rw [genInvContract_apply, genConj, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  show genConj G (((T fun k => genE G (idx k) : ℝ) : ℂ) •
      ∏ j : Fin m, genF0 G (AcoordL G) (μ j) (ν j) (genE G (idx j)))
    = ((T fun k => genE G (idx k) : ℝ) : ℂ) •
      ∏ j : Fin m, genF0 G (AcoordL G) (μ j) (ν j) (genE G (idx j))
  rw [genConj_smul,
    hprod Finset.univ
      (fun j : Fin m => genF0 G (AcoordL G) (μ j) (ν j) (genE G (idx j))),
    starRingEnd_ofReal']
  refine congrArg (HSMul.hSMul ((T fun k => genE G (idx k) : ℝ) : ℂ)) ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  exact genConj_genF0_AcoordL G (μ j) (ν j) (genE G (idx j))

end TransformInvLayer

/-! ### 4. Stability of `genLieGen` under Conjugation and Lorentz Transforms -/

section AssembleLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

def genConjAmb (Φ : genAmb G) : genAmb G where
  toFun X := genConj G (Φ X)
  map_add' := fun X1 X2 => by
    show genConj G (Φ (X1 + X2)) = genConj G (Φ X1) + genConj G (Φ X2)
    rw [map_add Φ, genConj_add]
  map_smul' := fun r X => by
    show genConj G (Φ (r • X)) = (r : ℂ) • genConj G (Φ X)
    rw [show Φ (r • X) = (r : ℂ) • Φ X from by rw [map_smul Φ]; rfl, genConj_smul,
      starRingEnd_ofReal']

theorem genConjAmb_apply (Φ : genAmb G) (X : LieCarrier G) :
    (genConjAmb G Φ) X = genConj G (Φ X) := rfl

theorem genConjAmb_add (Φ Ψ : genAmb G) :
    genConjAmb G (Φ + Ψ) = genConjAmb G Φ + genConjAmb G Ψ := by
  refine LinearMap.ext fun X => ?_
  rw [genConjAmb_apply, LinearMap.add_apply, LinearMap.add_apply, genConj_add,
    genConjAmb_apply, genConjAmb_apply]

theorem genConjAmb_smul (c : ℂ) (Φ : genAmb G) :
    genConjAmb G (c • Φ) = (starRingEnd ℂ) c • genConjAmb G Φ := by
  refine LinearMap.ext fun X => ?_
  show genConj G ((c • Φ) X) = ((starRingEnd ℂ) c • genConjAmb G Φ) X
  rw [show (c • Φ) X = c • (Φ X) from rfl, LinearMap.smul_apply, genConj_smul,
    genConjAmb_apply]

theorem genConjAmb_zero : genConjAmb G 0 = 0 := by
  refine LinearMap.ext fun X => ?_
  show genConj G ((0 : genAmb G) X) = (0 : genAmb G) X
  rw [LinearMap.zero_apply, genConj_zero]

theorem genConjAmb_brkTerm (W : LieCarrier G) (s : genPoly G) :
    genConjAmb G (genBrkTerm G W s) = genBrkTerm G W (genConj G s) := by
  refine LinearMap.ext fun X => ?_
  show genConj G ((genBrkTerm G W s) X) = (genBrkTerm G W (genConj G s)) X
  rw [genBrkTerm_apply, genBrkTerm_apply, genConj_smul, starRingEnd_ofReal']

theorem genConjAmb_brk (Φ Ψ : genAmb G) :
    genConjAmb G (genBrk G Φ Ψ) = genBrk G (genConjAmb G Φ) (genConjAmb G Ψ) := by
  refine LinearMap.ext fun X => ?_
  rw [genConjAmb_apply, genBrk_apply, genBrk_apply, genConj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [genConj_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [genConj_smul, genConj_mul, starRingEnd_ofReal', genConjAmb_apply,
    genConjAmb_apply]

theorem genConjAmb_AcoordL (μ : Fin 4) :
    genConjAmb G (AcoordL G μ) = AcoordL G μ := by
  refine LinearMap.ext fun X => ?_
  exact genConj_AcoordL G μ X

theorem genConjAmb_covC (μ : Fin 4) (Φ : genAmb G) :
    genConjAmb G (genCovC G μ Φ) = genCovC G μ (genConjAmb G Φ) := by
  have hsplit : genConjAmb G (genCovC G μ Φ)
      = genConjAmb G (genDerivC G μ Φ) + genConjAmb G (genAdC G (AcoordL G μ) Φ) := by
    rw [show genConjAmb G (genCovC G μ Φ)
        = genConjAmb G (genDerivC G μ Φ + genAdC G (AcoordL G μ) Φ) from rfl,
      genConjAmb_add]
  have hd : genConjAmb G (genDerivC G μ Φ) = genDerivC G μ (genConjAmb G Φ) := by
    refine LinearMap.ext fun X => ?_
    show genConj G (coordDeriv μ (Φ X)) = coordDeriv μ (genConj G (Φ X))
    exact genConj_coordDeriv G μ (Φ X)
  have ha : genConjAmb G (genAdC G (AcoordL G μ) Φ)
      = genAdC G (AcoordL G μ) (genConjAmb G Φ) := by
    refine LinearMap.ext fun X => ?_
    show genConj G ((genBrk G (AcoordL G μ) Φ) X)
        = (genBrk G (AcoordL G μ) (genConjAmb G Φ)) X
    rw [← genConjAmb_apply, genConjAmb_brk, genConjAmb_AcoordL]
  rw [hsplit, hd, ha]
  rfl

theorem genConjAmb_F0 (μ ν : Fin 4) :
    genConjAmb G (genF0 G (AcoordL G) μ ν) = genF0 G (AcoordL G) μ ν := by
  refine LinearMap.ext fun X => ?_
  exact genConj_genF0_AcoordL G μ ν X

noncomputable def genLieGenConjPre : Submodule ℂ (genAmb G) where
  carrier := {Φ | genConjAmb G Φ ∈ genLieGen G}
  add_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [genConjAmb_add]
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [genConjAmb_zero]
    exact Submodule.zero_mem _
  smul_mem' := fun c Φ h => by
    simp only [Set.mem_setOf_eq] at h ⊢
    rw [genConjAmb_smul]
    exact Submodule.smul_mem _ _ h

theorem mem_genLieGenConjPre (Φ : genAmb G) :
    Φ ∈ genLieGenConjPre G ↔ genConjAmb G Φ ∈ genLieGen G := Iff.rfl

theorem genLieGen_le_conjPre : genLieGen G ≤ genLieGenConjPre G := by
  refine genLieGen_minimal G ?_ ?_ ?_
  · intro μ ν
    refine (mem_genLieGenConjPre G _).mpr ?_
    rw [genConjAmb_F0]
    exact genF0_mem_genLieGen G μ ν
  · intro μ Φ hΦ
    have hΦ' : genConjAmb G Φ ∈ genLieGen G := (mem_genLieGenConjPre G Φ).mp hΦ
    refine (mem_genLieGenConjPre G _).mpr ?_
    rw [genConjAmb_covC]
    exact genCovC_mem_genLieGen G μ _ hΦ'
  · intro A B hA hB
    have hA' : genConjAmb G A ∈ genLieGen G := (mem_genLieGenConjPre G A).mp hA
    have hB' : genConjAmb G B ∈ genLieGen G := (mem_genLieGenConjPre G B).mp hB
    refine (mem_genLieGenConjPre G _).mpr ?_
    rw [genConjAmb_brk]
    exact genBrk_mem_genLieGen G _ _ hA' hB'

theorem genLieGen_conj_stable (Φ : genAmb G) (h : Φ ∈ genLieGen G) :
    genConjAmb G Φ ∈ genLieGen G :=
  (mem_genLieGenConjPre G Φ).mp (genLieGen_le_conjPre G h)

theorem genTransformLie_AcoordL (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    genTransformLie G R (AcoordL G μ)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • AcoordL G ρ := by
  refine LinearMap.ext fun X => ?_
  show genTransformPoly R (AcoordL G μ X)
      = (∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • AcoordL G ρ) X
  rw [LinearMap.sum_apply]
  exact genTransformPoly_AcoordL G R μ X

theorem genBrkTerm_sum {ι : Type*} (s : Finset ι) (W : LieCarrier G) (u : ι → genPoly G) :
    genBrkTerm G W (∑ k ∈ s, u k) = ∑ k ∈ s, genBrkTerm G W (u k) := by
  refine LinearMap.ext fun X => ?_
  rw [genBrkTerm_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [genBrkTerm_apply]

theorem genTransformLie_deriv (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Φ : genAmb G) :
    genTransformLie G R (genDeriv G μ Φ)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • genDeriv G ρ (genTransformLie G R Φ) := by
  refine LinearMap.ext fun X => ?_
  show genTransformPoly R ((genDeriv G μ Φ) X)
      = (∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • genDeriv G ρ (genTransformLie G R Φ)) X
  rw [genDeriv_apply, LinearMap.sum_apply, genTransformPoly_coordDeriv]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [LinearMap.smul_apply, genDeriv_apply, genTransformLie_apply]

theorem genTransformLie_ad (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Φ : genAmb G) :
    genTransformLie G R (genAdC G (AcoordL G μ) Φ)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • genAdC G (AcoordL G ρ) (genTransformLie G R Φ) := by
  have h1 : genTransformLie G R (genAdC G (AcoordL G μ) Φ)
      = genBrk G (genTransformLie G R (AcoordL G μ)) (genTransformLie G R Φ) := by
    rw [show genAdC G (AcoordL G μ) Φ = genBrk G (AcoordL G μ) Φ from rfl,
      genTransformLie_brk]
  rw [h1, genTransformLie_AcoordL, genBrk_sum_left]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [genBrk_smul_left]
  rfl

theorem genTransformLie_covC (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Φ : genAmb G) :
    genTransformLie G R (genCovC G μ Φ)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) • genCovC G ρ (genTransformLie G R Φ) := by
  have hCov : ∀ ρ : Fin 4, genCovC G ρ (genTransformLie G R Φ)
      = genDeriv G ρ (genTransformLie G R Φ)
        + genAdC G (AcoordL G ρ) (genTransformLie G R Φ) := fun ρ => rfl
  have hsplit : genTransformLie G R (genCovC G μ Φ)
      = genTransformLie G R (genDeriv G μ Φ)
        + genTransformLie G R (genAdC G (AcoordL G μ) Φ) := by
    rw [show genTransformLie G R (genCovC G μ Φ)
        = genTransformLie G R (genDeriv G μ Φ + genAdC G (AcoordL G μ) Φ) from rfl,
      map_add]
  rw [hsplit, genTransformLie_deriv, genTransformLie_ad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← smul_add, hCov]

def genTransformLieC (R : Matrix (Fin 4) (Fin 4) ℝ) : genAmb G →ₗ[ℂ] genAmb G where
  toFun := genTransformLie G R
  map_add' := fun Φ Ψ => map_add (genTransformLie G R) Φ Ψ
  map_smul' := fun c Φ => by
    refine LinearMap.ext fun X => ?_
    show genTransformPoly R ((c • Φ) X) = (c • genTransformLie G R Φ) X
    rw [show (c • Φ) X = c • (Φ X) from rfl, map_smul, LinearMap.smul_apply,
      genTransformLie_apply]

theorem genLieGen_le_transformPre (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genLieGen G ≤ Submodule.comap (genTransformLieC G R) (genLieGen G) := by
  refine genLieGen_minimal G ?_ ?_ ?_
  · intro μ ν
    show genTransformLie G R (genF0 G (AcoordL G) μ ν) ∈ genLieGen G
    rw [genTransformLie_F]
    refine Submodule.sum_mem _ fun ρ _ => Submodule.sum_mem _ fun κ _ => ?_
    exact Submodule.smul_mem _ _ (genF0_mem_genLieGen G ρ κ)
  · intro μ Φ hΦ
    have hΦ' : genTransformLie G R Φ ∈ genLieGen G := by
      show genTransformLieC G R Φ ∈ genLieGen G
      exact hΦ
    show genTransformLie G R (genCovC G μ Φ) ∈ genLieGen G
    rw [genTransformLie_covC]
    refine Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ ?_
    exact genCovC_mem_genLieGen G ρ _ hΦ'
  · intro A B hA hB
    have hA' : genTransformLie G R A ∈ genLieGen G := by
      show genTransformLieC G R A ∈ genLieGen G
      exact hA
    have hB' : genTransformLie G R B ∈ genLieGen G := by
      show genTransformLieC G R B ∈ genLieGen G
      exact hB
    show genTransformLie G R (genBrk G A B) ∈ genLieGen G
    rw [genTransformLie_brk]
    exact genBrk_mem_genLieGen G _ _ hA' hB'

theorem genLieGen_transform_stable (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ : genAmb G)
    (h : Φ ∈ genLieGen G) : genTransformLie G R Φ ∈ genLieGen G :=
  (genLieGen_le_transformPre G R) h

end AssembleLayer

/-! ### 5. Gauge-Invariant Observable Subalgebra `genObs` -/

section ObsLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

def genObsGen : Set (genPoly G) :=
  {p | ∃ (m : ℕ) (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (Φ : Fin m → genLieGen G), genInvContract G m T (fun k => (Φ k : genAmb G)) = p}
  ∪ {p | ∃ (Φ Ψ : genLieGen G), genTracePair G (Φ : genAmb G) (Ψ : genAmb G) = p}

noncomputable def genObs : Subalgebra ℂ (genPoly G) :=
  Algebra.adjoin ℂ (genObsGen G)

theorem genTracePair_mem_genObs (Φ Ψ : genLieGen G) :
    genTracePair G (Φ : genAmb G) (Ψ : genAmb G) ∈ genObs G :=
  Algebra.subset_adjoin (Or.inr ⟨Φ, Ψ, rfl⟩)

theorem genInvContract_mem_genObs (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) (Φ : Fin m → genLieGen G) :
    genInvContract G m T (fun k => (Φ k : genAmb G)) ∈ genObs G :=
  Algebra.subset_adjoin (Or.inl ⟨m, T, Φ, rfl⟩)

theorem genConj_tracePair (Φ Ψ : genAmb G) :
    genConj G (genTracePair G Φ Ψ)
      = genTracePair G (genConjAmb G Φ) (genConjAmb G Ψ) := by
  rw [genTracePair, genTracePair, genConj, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, genConjAmb_apply, genConjAmb_apply, genConj, genConj]

theorem genConj_invContract (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) (Φ : Fin m → genAmb G) :
    genConj G (genInvContract G m T Φ)
      = genInvContract G m T (fun k => genConjAmb G (Φ k)) := by
  have hcoeff : ∀ idx : Fin m → Fin (genRank G),
      genConj G (((T fun k => genE G (idx k) : ℝ) : ℂ) •
          ∏ j : Fin m, Φ j (genE G (idx j)))
        = ((T fun k => genE G (idx k) : ℝ) : ℂ) •
          ∏ j : Fin m, (genConjAmb G (Φ j)) (genE G (idx j)) := by
    intro idx
    rw [genConj_smul, starRingEnd_ofReal', genConj, map_prod]
    refine congrArg (HSMul.hSMul ((T fun k => genE G (idx k) : ℝ) : ℂ)) ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (genConjAmb_apply G (Φ j) (genE G (idx j))).symm
  rw [genInvContract_apply, genInvContract_apply, genConj, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact hcoeff idx

noncomputable def genObsConjPre : Subalgebra ℂ (genPoly G) where
  carrier := {q | genConj G q ∈ genObs G}
  mul_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [genConj_mul]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [genConj_one]
    exact Subalgebra.one_mem _
  add_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [genConj_add]
    exact Subalgebra.add_mem _ ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [genConj_zero]
    exact Subalgebra.zero_mem _
  algebraMap_mem' := fun c => by
    simp only [Set.mem_setOf_eq]
    rw [genConj_algebraMap]
    exact Subalgebra.algebraMap_mem _ _

theorem genObsGen_le_conjPre : genObsGen G ⊆ genObsConjPre G := by
  intro p hp
  rcases hp with ⟨m, T, Φ, rfl⟩ | ⟨Φ, Ψ, rfl⟩
  · show genConj G (genInvContract G m T (fun k => (Φ k : genAmb G))) ∈ genObs G
    rw [genConj_invContract]
    exact genInvContract_mem_genObs G m T (fun k =>
      ⟨genConjAmb G (Φ k : genAmb G),
        genLieGen_conj_stable G (Φ k : genAmb G) (Φ k).property⟩)
  · show genConj G (genTracePair G (Φ : genAmb G) (Ψ : genAmb G)) ∈ genObs G
    rw [genConj_tracePair]
    exact genTracePair_mem_genObs G
      ⟨genConjAmb G (Φ : genAmb G), genLieGen_conj_stable G (Φ : genAmb G) Φ.property⟩
      ⟨genConjAmb G (Ψ : genAmb G), genLieGen_conj_stable G (Ψ : genAmb G) Ψ.property⟩

theorem genConj_mem_genObs (p : genObs G) : genConj G (p : genPoly G) ∈ genObs G := by
  have hle : genObs G ≤ genObsConjPre G := Algebra.adjoin_le (genObsGen_le_conjPre G)
  exact hle p.property

noncomputable def genObsConj (p : genObs G) : genObs G :=
  ⟨genConj G (p : genPoly G), genConj_mem_genObs G p⟩

theorem genObsConj_involutive (p : genObs G) :
    genObsConj G (genObsConj G p) = p := by
  apply Subtype.ext
  exact genConj_involutive G _

theorem genObsConj_one : genObsConj G 1 = 1 := by
  apply Subtype.ext
  exact genConj_one G

theorem genObsConj_add (p q : genObs G) :
    genObsConj G (p + q) = genObsConj G p + genObsConj G q := by
  apply Subtype.ext
  exact genConj_add G _ _

theorem genObsConj_mul (p q : genObs G) :
    genObsConj G (p * q) = genObsConj G p * genObsConj G q := by
  apply Subtype.ext
  exact genConj_mul G _ _

theorem genObsConj_smul (c : ℂ) (p : genObs G) :
    genObsConj G (c • p) = (starRingEnd ℂ) c • genObsConj G p := by
  apply Subtype.ext
  exact genConj_smul G c _

noncomputable def genObsTransformPre
    (R : Matrix (Fin 4) (Fin 4) ℝ) : Subalgebra ℂ (genPoly G) where
  carrier := {q | genTransformPoly R q ∈ genObs G}
  mul_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [genTransformPoly_prod]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [genTransformPoly_one_poly]
    exact Subalgebra.one_mem _
  add_mem' := fun ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [map_zero]
    exact Subalgebra.zero_mem _
  algebraMap_mem' := fun c => by
    simp only [Set.mem_setOf_eq]
    rw [genTransformPoly_algebraMap]
    exact Subalgebra.algebraMap_mem _ _

theorem genObsGen_le_transformPre (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genObsGen G ⊆ genObsTransformPre G R := by
  intro p hp
  rcases hp with ⟨m, T, Φ, rfl⟩ | ⟨Φ, Ψ, rfl⟩
  · show genTransformPoly R (genInvContract G m T (fun k => (Φ k : genAmb G))) ∈ genObs G
    rw [genTransformLie_invContract]
    exact genInvContract_mem_genObs G m T (fun k =>
      ⟨genTransformLie G R (Φ k : genAmb G),
        genLieGen_transform_stable G R (Φ k : genAmb G) (Φ k).property⟩)
  · show genTransformPoly R (genTracePair G (Φ : genAmb G) (Ψ : genAmb G)) ∈ genObs G
    rw [genTransformLie_trace_pair]
    exact genTracePair_mem_genObs G
      ⟨genTransformLie G R (Φ : genAmb G),
        genLieGen_transform_stable G R (Φ : genAmb G) Φ.property⟩
      ⟨genTransformLie G R (Ψ : genAmb G),
        genLieGen_transform_stable G R (Ψ : genAmb G) Ψ.property⟩

theorem genTransformPoly_mem_genObs (R : Matrix (Fin 4) (Fin 4) ℝ) (p : genObs G) :
    genTransformPoly R (p : genPoly G) ∈ genObs G := by
  have hle : genObs G ≤ genObsTransformPre G R :=
    Algebra.adjoin_le (genObsGen_le_transformPre G R)
  exact hle p.property

noncomputable def genObsTransform (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genObs G →ₗ[ℂ] genObs G :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (genObs G))
    ((genTransformPoly R).comp ((genObs G).val.toLinearMap))
    (fun p => genTransformPoly_mem_genObs G R p)

theorem genObsTransform_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (p : genObs G) :
    ((genObsTransform G R) p : genPoly G) = genTransformPoly R (p : genPoly G) := rfl

noncomputable def genObsTracePair (Φ Ψ : genLieGen G) : genObs G :=
  ⟨genTracePair G (Φ : genAmb G) (Ψ : genAmb G), genTracePair_mem_genObs G Φ Ψ⟩

theorem genObsTracePair_apply (Φ Ψ : genLieGen G) :
    (genObsTracePair G Φ Ψ : genPoly G)
      = genTracePair G (Φ : genAmb G) (Ψ : genAmb G) := rfl

noncomputable def genObsInvContract (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) :
    MultilinearMap ℂ (fun _ : Fin m => genLieGen G) (genObs G) :=
  MultilinearMap.codRestrict
    (MultilinearMap.compLinearMap (genInvContract G m T)
      (fun _ => (genLieGen G).subtype))
    (Subalgebra.toSubmodule (genObs G))
    (fun Φ => genInvContract_mem_genObs G m T Φ)

theorem genObsInvContract_apply (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) (Φ : Fin m → genLieGen G) :
    ((genObsInvContract G m T) Φ : genPoly G)
      = genInvContract G m T (fun k => (Φ k : genAmb G)) := rfl

def genLieGenGaugeAct (_g : G) (Φ : genLieGen G) : genLieGen G :=
  ⟨Φ.val, Φ.property⟩

theorem genLieGenGaugeAct_one (Φ : genLieGen G) : genLieGenGaugeAct G 1 Φ = Φ := rfl

theorem genLieGenGaugeAct_mul (g h : G) (Φ : genLieGen G) :
    genLieGenGaugeAct G (g * h) Φ = genLieGenGaugeAct G g (genLieGenGaugeAct G h Φ) := rfl

noncomputable def genObsFilt (d : ℕ) : Submodule ℂ (genObs G) :=
  Submodule.comap ((genObs G).val.toLinearMap) (genPolyFilt G d)

theorem mem_genObsFilt_iff (d : ℕ) (P : genObs G) :
    P ∈ genObsFilt G d ↔ classicalDim (genRank G) (P : genPoly G) ≤ d :=
  Submodule.mem_comap.trans (mem_genPolyFilt_iff G d _)

theorem genObsFilt_mono : Monotone (genObsFilt G) := fun _ _ h P hP =>
  (mem_genObsFilt_iff G _ P).mpr (le_trans ((mem_genObsFilt_iff G _ P).mp hP) h)

theorem genObs_nontrivial : (1 : genObs G) ≠ 0 := by
  intro h
  have h1 : ((1 : genObs G) : genPoly G) = ((0 : genObs G) : genPoly G) := by rw [h]
  exact one_ne_zero h1

theorem genObs_coe_smul (c : ℂ) (p : genObs G) :
    ((c • p : genObs G) : genPoly G) = c • ((p : genObs G) : genPoly G) := rfl

theorem genObs_coe_sum {ι : Type*} (s : Finset ι) (f : ι → genObs G) :
    ((∑ i ∈ s, f i : genObs G) : genPoly G) = ∑ i ∈ s, ((f i : genObs G) : genPoly G) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Subalgebra.coe_zero, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Subalgebra.coe_add, ih, Finset.sum_insert hi]

theorem genLieGenCoeSum {ι : Type*} (s : Finset ι) (f : ι → genLieGen G) :
    (((∑ i ∈ s, f i : genLieGen G) : genAmb G))
      = ∑ i ∈ s, ((f i : genLieGen G) : genAmb G) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Submodule.coe_zero, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Submodule.coe_add, ih, Finset.sum_insert hi]

end ObsLayer

/-! ### 6. Minkowski Helpers, `genTrFSq`, `genStressEnergy`, and Perturbative Data -/

section StressEnergyAndPerturbativeLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

theorem toCoords_vec4 (t x y z : ℝ) :
    toCoords (vec4 t x y z) = (![t, x, y, z] : Fin 4 → ℝ) := by
  rw [vec4, ofCoords, toCoords, Equiv.apply_symm_apply]

theorem minkowskiMetric_diag (w : Fin 4) :
    minkowskiMetric w w = (![1, -1, -1, -1] : Fin 4 → ℝ) w := by
  show Matrix.diagonal (toCoords (vec4 1 (-1) (-1) (-1))) w w
    = (![1, -1, -1, -1] : Fin 4 → ℝ) w
  rw [Matrix.diagonal_apply, if_pos rfl, toCoords_vec4]

theorem minkowskiMetric_diag_zero : minkowskiMetric 0 0 = 1 := by
  rw [minkowskiMetric_diag]
  simp

theorem minkowskiMetric_diag_one : minkowskiMetric 1 1 = -1 := by
  rw [minkowskiMetric_diag]
  simp

theorem minkowskiMetric_diag_ne_zero (w : Fin 4) :
    ((minkowskiMetric w w : ℝ) : ℂ) ≠ 0 := by
  rw [minkowskiMetric_diag]
  fin_cases w <;> simp

theorem minkowskiMetric_symm (w1 w2 : Fin 4) :
    minkowskiMetric w1 w2 = minkowskiMetric w2 w1 := by
  show Matrix.diagonal (toCoords (vec4 1 (-1) (-1) (-1))) w1 w2
    = Matrix.diagonal (toCoords (vec4 1 (-1) (-1) (-1))) w2 w1
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : w1 = w2
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem minkowskiMetric_diag_sq (w : Fin 4) :
    minkowskiMetric w w * minkowskiMetric w w = 1 := by
  rw [minkowskiMetric_diag]
  fin_cases w <;> simp

theorem minkowskiMetric_offdiag {w1 w2 : Fin 4} (h : w1 ≠ w2) :
    minkowskiMetric w1 w2 = 0 := by
  show Matrix.diagonal (toCoords (vec4 1 (-1) (-1) (-1))) w1 w2 = 0
  rw [Matrix.diagonal_apply, if_neg h]

private theorem coeff_triple_ne (m : Jet (genRank G) →₀ ℕ)
    (u1 u2 u3 : Jet (genRank G))
    (h : Finsupp.single u1 1 + Finsupp.single u2 1 + Finsupp.single u3 1 ≠ m) :
    MvPolynomial.coeff m
        ((MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 :
          CoordPoly (genRank G))) = 0 := by
  rw [show (MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 :
      CoordPoly (genRank G))
    = MvPolynomial.monomial
        (Finsupp.single u1 1 + Finsupp.single u2 1 + Finsupp.single u3 1) (1 : ℂ) from by
      rw [show MvPolynomial.X u1 = MvPolynomial.monomial (Finsupp.single u1 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u2 = MvPolynomial.monomial (Finsupp.single u2 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u3 = MvPolynomial.monomial (Finsupp.single u3 1) (1 : ℂ) from rfl,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp]
  rw [MvPolynomial.coeff_monomial, if_neg h]

private theorem coeff_quad_ne (m : Jet (genRank G) →₀ ℕ)
    (u1 u2 u3 u4 : Jet (genRank G))
    (h : (Finsupp.single u1 1 + Finsupp.single u2 1)
        + (Finsupp.single u3 1 + Finsupp.single u4 1) ≠ m) :
    MvPolynomial.coeff m
        (((MvPolynomial.X u1 * MvPolynomial.X u2)
          * (MvPolynomial.X u3 * MvPolynomial.X u4) : CoordPoly (genRank G))) = 0 := by
  rw [show ((MvPolynomial.X u1 * MvPolynomial.X u2)
      * (MvPolynomial.X u3 * MvPolynomial.X u4) : CoordPoly (genRank G))
    = MvPolynomial.monomial
        ((Finsupp.single u1 1 + Finsupp.single u2 1)
          + (Finsupp.single u3 1 + Finsupp.single u4 1)) (1 : ℂ) from by
      rw [show MvPolynomial.X u1 = MvPolynomial.monomial (Finsupp.single u1 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u2 = MvPolynomial.monomial (Finsupp.single u2 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u3 = MvPolynomial.monomial (Finsupp.single u3 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u4 = MvPolynomial.monomial (Finsupp.single u4 1) (1 : ℂ) from rfl,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp]
  rw [MvPolynomial.coeff_monomial, if_neg h]

theorem genTracePair_F_coeff_zero (μ ν μ' ν' : Fin 4) (a0 : Fin (genRank G))
    (hm : ¬((μ' = μ ∧ ν' = ν) ∨ (μ' = ν ∧ ν' = μ))) :
    MvPolynomial.coeff (Finsupp.single (ν, a0, shiftJet μ 0) 2)
      (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν')) = 0 := by
  classical
  set m := Finsupp.single (ν, a0, shiftJet μ 0) 2 with hmdef
  have hshiftinj : ∀ ρ σ : Fin 4, shiftJet ρ 0 = shiftJet σ 0 → ρ = σ := by
    intro ρ σ hs
    have h1 := congrFun hs σ
    simp only [shiftJet, Function.update_apply, Pi.zero_apply] at h1
    rw [if_pos trivial] at h1
    by_cases hcase : σ = ρ
    · exact hcase.symm
    · rw [if_neg hcase, Nat.zero_add] at h1
      exact absurd h1 (by norm_num)
  have hneP : ∀ a : Fin (genRank G),
      (ν', a, shiftJet μ' 0) ≠ (ν, a0, shiftJet μ 0) := by
    intro a hh
    have h1 : ν' = ν := congrArg
      (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.1) hh
    have h2 : shiftJet μ' 0 = shiftJet μ 0 := congrArg
      (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.2.2) hh
    exact hm (Or.inl ⟨hshiftinj μ' μ h2, h1⟩)
  have hneQ : ∀ b : Fin (genRank G),
      (μ', b, shiftJet ν' 0) ≠ (ν, a0, shiftJet μ 0) := by
    intro b hh
    have h1 : μ' = ν := congrArg
      (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.1) hh
    have h2 : shiftJet ν' 0 = shiftJet μ 0 := congrArg
      (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.2.2) hh
    exact hm (Or.inr ⟨h1, hshiftinj ν' μ h2⟩)
  have hneA : ∀ (w : Fin 4) (c : Fin (genRank G)),
      (w, c, (0 : Fin 4 → ℕ)) ≠ (ν, a0, shiftJet μ 0) := by
    intro w c hh
    exact shiftJet_zero_ne μ (congrArg
      (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.2.2) hh).symm
  have hFk : ∀ k : Fin (genRank G),
      (genF0 G (AcoordL G) μ' ν') (genE G k)
        = coordDeriv μ' ((AcoordL G ν') (genE G k))
          - coordDeriv ν' ((AcoordL G μ') (genE G k))
          + (genBrk G (AcoordL G μ') (AcoordL G ν')) (genE G k) := by
    intro k
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
  have hA : ∀ k : Fin (genRank G),
      coordDeriv μ' ((AcoordL G ν') (genE G k))
        = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
            (MvPolynomial.X (ν', a, shiftJet μ' 0) : CoordPoly (genRank G)) := by
    intro k
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  have hB : ∀ k : Fin (genRank G),
      coordDeriv ν' ((AcoordL G μ') (genE G k))
        = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
            (MvPolynomial.X (μ', a, shiftJet ν' 0) : CoordPoly (genRank G)) := by
    intro k
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  have hC : ∀ k : Fin (genRank G),
      (genBrk G (AcoordL G μ') (AcoordL G ν')) (genE G k)
        = ∑ i, ∑ j, ((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
            ((AcoordL G μ') (genE G i) * (AcoordL G ν') (genE G j)) :=
    fun k => genBrk_apply G _ _ _
  have hPP : ∀ (i j : Fin (genRank G)),
      (AcoordL G μ') (genE G i) * (AcoordL G ν') (genE G j)
        = ∑ b, ∑ c, ((((genBasis G).repr (genE G i) b : ℝ) : ℂ) *
            (((genBasis G).repr (genE G j) c : ℝ) : ℂ)) •
              ((MvPolynomial.X (μ', b, (0 : Fin 4 → ℕ)) *
                MvPolynomial.X (ν', c, (0 : Fin 4 → ℕ)) :
                  CoordPoly (genRank G))) := by
    intro i j
    rw [AcoordL_apply, AcoordL_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [smul_mul_smul]
  rw [genTracePair, coeff_sum' (genRank G) m]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hFk k]
  set P : CoordPoly (genRank G) :=
    coordDeriv μ' ((AcoordL G ν') (genE G k)) with hP
  set Q : CoordPoly (genRank G) :=
    coordDeriv ν' ((AcoordL G μ') (genE G k)) with hQ
  set R : CoordPoly (genRank G) :=
    (genBrk G (AcoordL G μ') (AcoordL G ν')) (genE G k) with hR
  have hXP : ∀ (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ))
      (i j : Fin (genRank G)),
      MvPolynomial.coeff m
        (MvPolynomial.X u * ((AcoordL G μ') (genE G i) * (AcoordL G ν') (genE G j)) :
          CoordPoly (genRank G)) = 0 := by
    intro u i j
    rw [hPP i j, Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_X3 (ν, a0, shiftJet μ 0) (μ', b, (0 : Fin 4 → ℕ))
        (ν', c, (0 : Fin 4 → ℕ)) u (Or.inl (hneA μ' b)), mul_zero]
  have hPX : ∀ (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ))
      (i j : Fin (genRank G)),
      MvPolynomial.coeff m
        (((AcoordL G μ') (genE G i) * (AcoordL G ν') (genE G j)) * MvPolynomial.X u :
          CoordPoly (genRank G)) = 0 := by
    intro u i j
    rw [mul_comm ((AcoordL G μ') (genE G i) * (AcoordL G ν') (genE G j))
      (MvPolynomial.X u)]
    exact hXP u i j
  have hPPz : MvPolynomial.coeff m (P * P) = 0 := by
    rw [hP, hA k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (fun hh => hneP a ((single_add_single_eq_single2 _ _ _).mp hh).1),
      mul_zero]
  have hPQ : MvPolynomial.coeff m (P * Q) = 0 := by
    rw [hP, hQ, hA k, hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (fun hh => hneQ a' ((single_add_single_eq_single2 _ _ _).mp hh).2),
      mul_zero]
  have hQP : MvPolynomial.coeff m (Q * P) = 0 := by
    rw [hQ, hP, hB k, hA k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (fun hh => hneQ a ((single_add_single_eq_single2 _ _ _).mp hh).1),
      mul_zero]
  have hQQ : MvPolynomial.coeff m (Q * Q) = 0 := by
    rw [hQ, hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (fun hh => hneQ a ((single_add_single_eq_single2 _ _ _).mp hh).1),
      mul_zero]
  have hPR : MvPolynomial.coeff m (P * R) = 0 := by
    rw [hP, hA k, hR, hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hXP (ν', a, shiftJet μ' 0) i j, mul_zero]
  have hRP : MvPolynomial.coeff m (R * P) = 0 := by
    rw [hR, hC k, hP, hA k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_mul, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hPX (ν', a, shiftJet μ' 0) i j, mul_zero]
  have hQR : MvPolynomial.coeff m (Q * R) = 0 := by
    rw [hQ, hB k, hR, hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hXP (μ', a, shiftJet ν' 0) i j, mul_zero]
  have hRQ : MvPolynomial.coeff m (R * Q) = 0 := by
    rw [hR, hC k, hQ, hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_mul, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hPX (μ', a, shiftJet ν' 0) i j, mul_zero]
  have hRR : MvPolynomial.coeff m (R * R) = 0 := by
    rw [hR, hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [hPP i j, hPP i' j']
    simp only [Finset.smul_sum]
    rw [Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Finset.sum_mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [smul_mul_smul, smul_mul_smul, smul_smul, MvPolynomial.coeff_smul,
      smul_eq_mul,
      ← mul_assoc (MvPolynomial.X (μ', b, (0 : Fin 4 → ℕ)) *
          MvPolynomial.X (ν', c, (0 : Fin 4 → ℕ)))
        (MvPolynomial.X (μ', b', (0 : Fin 4 → ℕ)))
        (MvPolynomial.X (ν', c', (0 : Fin 4 → ℕ))),
      coeff_X4 (ν, a0, shiftJet μ 0) (μ', b, (0 : Fin 4 → ℕ))
        (ν', c, (0 : Fin 4 → ℕ)) (μ', b', (0 : Fin 4 → ℕ))
        (ν', c', (0 : Fin 4 → ℕ)) (Or.inl (hneA μ' b)), mul_zero]
  rw [show (P - Q + R) * (P - Q + R)
      = P * P - P * Q + P * R - Q * P + Q * Q - Q * R + R * P - R * Q + R * R from by
    ring]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub]
  rw [hPPz, hPQ, hPR, hQP, hQQ, hQR, hRP, hRQ, hRR]
  ring

noncomputable def genClassicalDimObs (P : genObs G) : ℕ :=
  classicalDim (genRank G) (P : genPoly G)

noncomputable def genTrFSq : genObs G :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ ν) (genF0_carrier G μ ν)

theorem genTrFSq_def : genTrFSq G =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
        genObsTracePair G (genF0_carrier G μ ν) (genF0_carrier G μ ν) := rfl

theorem genTrFSq_val :
    (genTrFSq G : genPoly G)
      = ∑ μ : Fin 4, ∑ ν : Fin 4,
          (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
            genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν) := by
  rw [genTrFSq]
  refine Eq.trans (genObs_coe_sum G Finset.univ (fun μ => ∑ ν : Fin 4,
    (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ ν) (genF0_carrier G μ ν))) ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Eq.trans (genObs_coe_sum G Finset.univ (fun ν =>
    (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ ν) (genF0_carrier G μ ν))) ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [genObs_coe_smul, genObsTracePair_apply]
  rfl

theorem genTrFSq_coeff (a0 : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (1, a0, shiftJet 0 0) 2) (genTrFSq G : genPoly G)
      = ((-2 : ℝ) : ℂ) *
        (((∑ k : Fin (genRank G),
              ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ)) : ℝ) : ℂ) := by
  classical
  set m : Jet (genRank G) →₀ ℕ := Finsupp.single (1, a0, shiftJet 0 0) 2 with hmdef
  set X := ∑ k : Fin (genRank G),
      ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) with hXdef
  have hXc : ((X : ℝ) : ℂ) = ∑ k : Fin (genRank G),
      (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
    rw [hXdef, Complex.ofReal_sum]
  have hswap : ∀ α β : Fin 4,
      genTracePair G (genF0 G (AcoordL G) α β) (genF0 G (AcoordL G) α β)
        = genTracePair G (genF0 G (AcoordL G) β α) (genF0 G (AcoordL G) β α) := by
    intro α β
    rw [genTracePair, genTracePair]
    exact Finset.sum_congr rfl fun k _ => by
      rw [genF0_antisymm G α β, LinearMap.neg_apply, neg_mul_neg]
  have htermT : ∀ μ ν : Fin 4, (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) →
      ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν))
      = ((-1 : ℝ) : ℂ) * ((X : ℝ) : ℂ) := by
    intro μ ν hmatch
    rcases hmatch with ⟨h0, h1'⟩ | ⟨h1'', h0'⟩
    · rw [hmdef, h0, h1', genTracePair_F_coeff G 0 1 (by decide) a0, hXc,
        minkowskiMetric_diag_zero, minkowskiMetric_diag_one]
      norm_num
    · rw [hmdef, h1'', h0', hswap 1 0, genTracePair_F_coeff G 0 1 (by decide) a0, hXc,
        minkowskiMetric_diag_one, minkowskiMetric_diag_zero]
      norm_num
  have htermF : ∀ μ ν : Fin 4, ¬((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) →
      ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν))
      = 0 := by
    intro μ ν hmatch
    rw [hmdef, genTracePair_F_coeff_zero G 0 1 μ ν a0 hmatch, mul_zero]
  have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4,
      MvPolynomial.coeff m
        ((((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
          genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν)))
      = ((-2 : ℝ) : ℂ) * ((X : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_four, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [htermF 0 0 (by decide), htermT 0 1 (by decide), htermF 0 2 (by decide),
      htermF 0 3 (by decide), htermT 1 0 (by decide), htermF 1 1 (by decide),
      htermF 1 2 (by decide), htermF 1 3 (by decide), htermF 2 0 (by decide),
      htermF 2 1 (by decide), htermF 2 2 (by decide), htermF 2 3 (by decide),
      htermF 3 0 (by decide), htermF 3 1 (by decide), htermF 3 2 (by decide),
      htermF 3 3 (by decide)]
    simp only [zero_add, add_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_inj]
    ring
  rw [genTrFSq_val]
  simp only [coeff_sum' (genRank G) m]
  rw [hsum]

theorem genTrFSq_coeff_ex (hr : 0 < genRank G) :
    ∃ u : Jet (genRank G), wtE (Finsupp.single u 2) = 4 ∧
      MvPolynomial.coeff (Finsupp.single u 2) (genTrFSq G : genPoly G) ≠ 0 := by
  obtain ⟨a0, ha0⟩ := exists_repr_ne_zero G (genE G ⟨0, hr⟩) (genE_ne_zero G ⟨0, hr⟩)
  refine ⟨(1, a0, shiftJet 0 0), ?_, ?_⟩
  · rw [wtE_single]
    have h2 := wtE_shift_single G 0 1 a0
    rw [wtE_single, one_mul] at h2
    rw [h2]
  · have hpos : (0 : ℝ) < ∑ k : Fin (genRank G),
        (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 := by
      have h1 : (0 : ℝ) ≤ ∑ k : Fin (genRank G),
          (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have h2 : (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
          (genBasis G).repr (genE G ⟨0, hr⟩) a0
          ≤ ∑ k : Fin (genRank G),
            (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 :=
        Finset.single_le_sum
          (f := fun k => (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0)
          (fun k _ => mul_self_nonneg _) (Finset.mem_univ _)
      have h3 : (0 : ℝ) < (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
          (genBasis G).repr (genE G ⟨0, hr⟩) a0 :=
        mul_self_pos.mpr ha0
      linarith
    have hc := genTrFSq_coeff G a0
    rw [hc]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

theorem genTrFSq_ne_zero : genTrFSq G ≠ 0 := by
  intro hzero
  have hr : 0 < genRank G := genRank_pos G
  obtain ⟨u, _, hucoeff⟩ := genTrFSq_coeff_ex G hr
  refine hucoeff ?_
  have hv : (genTrFSq G : genPoly G) = 0 := by rw [hzero]; rfl
  rw [hv, MvPolynomial.coeff_zero]

theorem genTrFSq_dim : classicalDim (genRank G) (genTrFSq G : genPoly G) = 4 := by
  classical
  have hr : 0 < genRank G := genRank_pos G
  obtain ⟨u, huwt, hucoeff⟩ := genTrFSq_coeff_ex G hr
  have hu : classicalDim (genRank G) (genTrFSq G : genPoly G) ≤ 4 := by
    rw [genTrFSq_val]
    refine le_trans (classicalDim_sum_le Finset.univ _) ?_
    refine Finset.sup_le fun μ _ => ?_
    refine le_trans (classicalDim_sum_le Finset.univ _) ?_
    refine Finset.sup_le fun ν _ => ?_
    by_cases hμν : μ = ν
    · rw [← hμν, genF0_diag_zero G]
      simp only [genTracePair, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
        smul_zero, classicalDim_zero (genRank G)]
      omega
    · have hgne : ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) ≠ 0 := by
        have h1 : ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)
            = ((minkowskiMetric μ μ : ℝ) : ℂ) * ((minkowskiMetric ν ν : ℝ) : ℂ) :=
          Complex.ofReal_mul _ _
        rw [h1]
        exact mul_ne_zero (minkowskiMetric_diag_ne_zero μ)
          (minkowskiMetric_diag_ne_zero ν)
      rw [classicalDim_smul (genRank G) hgne]
      exact le_of_eq (genTracePair_F_dim G μ ν hμν)
  have hmem : Finsupp.single u 2 ∈ (genTrFSq G : genPoly G).support :=
    MvPolynomial.mem_support_iff.mpr hucoeff
  have hw := wtE_le_classicalDim (genRank G) hmem
  rw [huwt] at hw
  exact le_antisymm hu hw

theorem genTrFSq_dim_obs : genClassicalDimObs G (genTrFSq G) = 4 := genTrFSq_dim G

theorem genTrFSq_self_conj : genObsConj G (genTrFSq G) = genTrFSq G := by
  classical
  have hcs : ∀ (r : ℝ) (p : genPoly G),
      genConj G (((r : ℝ) : ℂ) • p) = ((r : ℝ) : ℂ) • genConj G p := by
    intro r p
    rw [genConj_smul, starRingEnd_ofReal']
  have hF0c : ∀ μ ν : Fin 4, genConjAmb G (genF0 G (AcoordL G) μ ν)
      = genF0 G (AcoordL G) μ ν := by
    intro μ ν
    refine LinearMap.ext fun X => ?_
    rw [genConjAmb_apply]
    exact genConj_genF0_AcoordL G μ ν X
  apply Subtype.ext
  show genConj G (genTrFSq G : genPoly G) = (genTrFSq G : genPoly G)
  rw [genTrFSq_val]
  rw [genConj_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [genConj_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hcs, genConj_tracePair, hF0c μ ν]

theorem genTracePair_F2_cross_coeff (μ ν α : Fin 4) (a0 : Fin (genRank G))
    (hμα : α ≠ μ) (hαν : α ≠ ν) :
    MvPolynomial.coeff (Finsupp.single (α, a0, shiftJet μ 0) 1
        + Finsupp.single (α, a0, shiftJet ν 0) 1)
      (genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α))
      = ∑ k : Fin (genRank G),
        (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
  classical
  by_cases hμν : μ = ν
  · subst hμν
    have hsum : Finsupp.single (α, a0, shiftJet μ 0) 1
        + Finsupp.single (α, a0, shiftJet μ 0) 1
        = Finsupp.single (α, a0, shiftJet μ 0) 2 := by
      ext b
      by_cases hb : b = (α, a0, shiftJet μ 0)
      · subst hb; simp
      · simp [hb]
    rw [hsum, genTracePair_F_coeff G μ α (Ne.symm hμα) a0]
  · set m : Jet (genRank G) →₀ ℕ :=
      Finsupp.single (α, a0, shiftJet μ 0) 1
        + Finsupp.single (α, a0, shiftJet ν 0) 1 with hmdef
    have hshift : ∀ ρ σ : Fin 4, shiftJet ρ 0 = shiftJet σ 0 → ρ = σ := by
      intro ρ σ hh
      by_cases hρσ : σ = ρ
      · exact hρσ.symm
      · exfalso
        have h2 : (shiftJet ρ 0) σ = (shiftJet σ 0) σ := congrFun hh σ
        simp [shiftJet, hρσ] at h2
    have hg12 : (α, a0, shiftJet μ 0) ≠ (α, a0, shiftJet ν 0) := by
      intro hh
      exact hμν (hshift μ ν (congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh))
    have hmz : ∀ ρ : Fin 4, ρ ≠ α → ∀ (a : Fin (genRank G)) (t : Fin 4 → ℕ),
        m (ρ, a, t) = 0 := by
      intro ρ hρ a t
      rw [hmdef, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      have h1 : (α, a0, shiftJet μ 0) ≠ (ρ, a, t) := fun hh =>
        hρ (congrArg (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm
      have h2 : (α, a0, shiftJet ν 0) ≠ (ρ, a, t) := fun hh =>
        hρ (congrArg (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm
      rw [if_neg h1, if_neg h2]
      norm_num
    have hFk : ∀ k : Fin (genRank G),
        (genF0 G (AcoordL G) μ α) (genE G k)
          = coordDeriv μ ((AcoordL G α) (genE G k))
            - coordDeriv α ((AcoordL G μ) (genE G k))
            + (genBrk G (AcoordL G μ) (AcoordL G α)) (genE G k) := by
      intro k
      rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
    have hFk' : ∀ k : Fin (genRank G),
        (genF0 G (AcoordL G) ν α) (genE G k)
          = coordDeriv ν ((AcoordL G α) (genE G k))
            - coordDeriv α ((AcoordL G ν) (genE G k))
            + (genBrk G (AcoordL G ν) (AcoordL G α)) (genE G k) := by
      intro k
      rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
    have hAd : ∀ (ρ σ : Fin 4) (k : Fin (genRank G)),
        coordDeriv ρ ((AcoordL G σ) (genE G k))
          = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
              (MvPolynomial.X (σ, a, shiftJet ρ 0) : CoordPoly (genRank G)) := by
      intro ρ σ k
      rw [AcoordL_apply, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
    have hBr : ∀ (ρ σ : Fin 4) (k : Fin (genRank G)),
        (genBrk G (AcoordL G ρ) (AcoordL G σ)) (genE G k)
          = ∑ i, ∑ j, ((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
              ((AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)) :=
      fun ρ σ k => genBrk_apply G (AcoordL G ρ) (AcoordL G σ) (genE G k)
    have hPP : ∀ (ρ σ : Fin 4) (i j : Fin (genRank G)),
        (AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)
          = ∑ b, ∑ c, ((((genBasis G).repr (genE G i) b : ℝ) : ℂ) *
              (((genBasis G).repr (genE G j) c : ℝ) : ℂ)) •
                ((MvPolynomial.X (ρ, b, (0 : Fin 4 → ℕ)) *
                  MvPolynomial.X (σ, c, (0 : Fin 4 → ℕ)) :
                    CoordPoly (genRank G))) := by
      intro ρ σ i j
      rw [AcoordL_apply, AcoordL_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        rw [smul_mul_smul]
    have hXR : ∀ (ρ σ : Fin 4) (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ))
        (i j : Fin (genRank G)), ρ ≠ σ → ρ ≠ α →
        (∀ b : Fin (genRank G), u ≠ (ρ, b, (0 : Fin 4 → ℕ))) →
        MvPolynomial.coeff m
          (MvPolynomial.X u * ((AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)) :
            CoordPoly (genRank G)) = 0 := by
      intro ρ σ u i j hρσ hρa hu
      rw [hPP ρ σ i j, Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mul_smul_comm, MvPolynomial.coeff_smul, ← mul_assoc]
      refine smul_eq_zero.mpr (Or.inr ?_)
      refine coeff_triple_ne G m u (ρ, b, (0 : Fin 4 → ℕ)) (σ, c, (0 : Fin 4 → ℕ)) ?_
      intro hcon
      have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
        s ((ρ, b, (0 : Fin 4 → ℕ)) : Jet (genRank G))) hcon
      simp only [] at h1
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
        Finsupp.single_apply, Finsupp.single_apply] at h1
      rw [if_neg (hu b), if_pos rfl,
        if_neg (by intro hh; exact hρσ (congrArg
          (fun w : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => w.1) hh).symm),
        hmz ρ hρa b (0 : Fin 4 → ℕ)] at h1
      norm_num at h1
    rw [genTracePair, coeff_sum' (genRank G) m]
    have hterm : ∀ k : Fin (genRank G),
        MvPolynomial.coeff m
          ((genF0 G (AcoordL G) μ α) (genE G k) * (genF0 G (AcoordL G) ν α) (genE G k))
          = ((↑((genBasis G).repr (genE G k) a0) : ℂ)) *
            ((↑((genBasis G).repr (genE G k) a0) : ℂ)) := by
      intro k
      rw [hFk k, hFk' k]
      set P : CoordPoly (genRank G) :=
        coordDeriv μ ((AcoordL G α) (genE G k)) with hPdef
      set Q : CoordPoly (genRank G) :=
        coordDeriv α ((AcoordL G μ) (genE G k)) with hQdef
      set R : CoordPoly (genRank G) :=
        (genBrk G (AcoordL G μ) (AcoordL G α)) (genE G k) with hRdef
      set P' : CoordPoly (genRank G) :=
        coordDeriv ν ((AcoordL G α) (genE G k)) with hP'def
      set Q' : CoordPoly (genRank G) :=
        coordDeriv α ((AcoordL G ν) (genE G k)) with hQ'def
      set R' : CoordPoly (genRank G) :=
        (genBrk G (AcoordL G ν) (AcoordL G α)) (genE G k) with hR'def
      have hPPc : MvPolynomial.coeff m (P * P')
          = ((↑((genBasis G).repr (genE G k) a0) : ℂ)) *
            ((↑((genBasis G).repr (genE G k) a0) : ℂ)) := by
        rw [hPdef, hP'def, hAd μ α k, hAd ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        rw [Finset.sum_eq_single a0]
        · rw [coeff_sum' (genRank G) m]
          rw [Finset.sum_eq_single a0]
          · rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
              if_pos rfl, mul_one]
          · intro a' _ ha'
            have hne : Finsupp.single (α, a0, shiftJet μ 0) 1
                + Finsupp.single (α, a', shiftJet ν 0) 1 ≠ m := by
              intro hcon
              have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
                s ((α, a', shiftJet ν 0) : Jet (genRank G))) hcon
              simp only [] at h1
              rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
                Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
                Finsupp.single_apply] at h1
              rw [if_neg (fun hh : (α, a0, shiftJet μ 0) = (α, a', shiftJet ν 0) =>
                    ha' (congrArg
                      (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.1)
                        hh).symm),
                if_pos rfl,
                if_neg (fun hh : (α, a0, shiftJet ν 0) = (α, a', shiftJet ν 0) =>
                    ha' (congrArg
                      (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.1)
                        hh).symm)] at h1
              norm_num at h1
            rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
              if_neg hne, mul_zero]
          · intro hcon
            exact absurd (Finset.mem_univ a0) hcon
        · intro a _ ha
          have hne : ∀ a' : Fin (genRank G), Finsupp.single (α, a, shiftJet μ 0) 1
              + Finsupp.single (α, a', shiftJet ν 0) 1 ≠ m := by
            intro a' hcon
            have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
              s ((α, a0, shiftJet μ 0) : Jet (genRank G))) hcon
            simp only [] at h1
            rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
              Finsupp.single_apply] at h1
            rw [if_neg (by intro hh; exact ha (congrArg
                (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.1) hh)),
              if_neg (show (α, a', shiftJet ν 0) ≠ (α, a0, shiftJet μ 0) from by
                intro hh
                exact hμν (hshift ν μ (congrArg
                  (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2)
                    hh)).symm),
              if_pos rfl, if_neg (Ne.symm hg12)] at h1
            norm_num at h1
          rw [coeff_sum' (genRank G) m]
          refine Finset.sum_eq_zero fun a' _ => ?_
          rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
            if_neg (hne a'), mul_zero]
        · intro hcon
          exact absurd (Finset.mem_univ a0) hcon
      have hPQc : MvPolynomial.coeff m (P * Q') = 0 := by
        rw [hPdef, hQ'def, hAd μ α k, hAd α ν k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        have hne : Finsupp.single (α, a, shiftJet μ 0) 1
            + Finsupp.single (ν, a', shiftJet α 0) 1 ≠ m := by
          intro hcon
          have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
            s ((ν, a', shiftJet α 0) : Jet (genRank G))) hcon
          simp only [] at h1
          rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply] at h1
          rw [if_neg (by intro hh; exact hαν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_pos rfl, if_neg (by intro hh; exact hαν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_neg (by intro hh; exact hαν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh))] at h1
          norm_num at h1
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
          if_neg hne, mul_zero]
      have hQPc : MvPolynomial.coeff m (Q * P') = 0 := by
        rw [hQdef, hP'def, hAd α μ k, hAd ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        have hne : Finsupp.single (μ, a, shiftJet α 0) 1
            + Finsupp.single (α, a', shiftJet ν 0) 1 ≠ m := by
          intro hcon
          have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
            s ((μ, a, shiftJet α 0) : Jet (genRank G))) hcon
          simp only [] at h1
          rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply] at h1
          rw [if_pos rfl, if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh))] at h1
          norm_num at h1
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
          if_neg hne, mul_zero]
      have hQQc : MvPolynomial.coeff m (Q * Q') = 0 := by
        rw [hQdef, hQ'def, hAd α μ k, hAd α ν k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        have hne : Finsupp.single (μ, a, shiftJet α 0) 1
            + Finsupp.single (ν, a', shiftJet α 0) 1 ≠ m := by
          intro hcon
          have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
            s ((μ, a, shiftJet α 0) : Jet (genRank G))) hcon
          simp only [] at h1
          rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply] at h1
          rw [if_pos rfl, if_neg (by intro hh; exact hμν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm),
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh))] at h1
          norm_num at h1
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X,
          if_neg hne, mul_zero]
      have hPRc : MvPolynomial.coeff m (P * R') = 0 := by
        rw [hPdef, hR'def, hAd μ α k, hBr ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.mul_sum, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
          hXR ν α (α, a, shiftJet μ 0) i j (Ne.symm hαν) (Ne.symm hαν)
            (fun b hh => hαν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
          mul_zero]
      have hRPc : MvPolynomial.coeff m (R * P') = 0 := by
        rw [hRdef, hP'def, hBr μ α k, hAd ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [Finset.sum_mul, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_mul_smul,
          mul_comm ((AcoordL G μ) (genE G i) * (AcoordL G α) (genE G j))
            (MvPolynomial.X (α, a', shiftJet ν 0)),
          MvPolynomial.coeff_smul, smul_eq_mul,
          hXR μ α (α, a', shiftJet ν 0) i j (Ne.symm hμα) (Ne.symm hμα)
            (fun b hh => hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
          mul_zero]
      have hQRc : MvPolynomial.coeff m (Q * R') = 0 := by
        rw [hQdef, hR'def, hAd α μ k, hBr ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.mul_sum, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
          hXR ν α (μ, a, shiftJet α 0) i j (Ne.symm hαν) (Ne.symm hαν)
            (fun b hh => shiftJet_zero_ne α (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh)),
          mul_zero]
      have hRQc : MvPolynomial.coeff m (R * Q') = 0 := by
        rw [hRdef, hQ'def, hBr μ α k, hAd α ν k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [Finset.sum_mul, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_mul_smul,
          mul_comm ((AcoordL G μ) (genE G i) * (AcoordL G α) (genE G j))
            (MvPolynomial.X (ν, a', shiftJet α 0)),
          MvPolynomial.coeff_smul, smul_eq_mul,
          hXR μ α (ν, a', shiftJet α 0) i j (Ne.symm hμα) (Ne.symm hμα)
            (fun b hh => shiftJet_zero_ne α (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh)),
          mul_zero]
      have hRRc : MvPolynomial.coeff m (R * R') = 0 := by
        rw [hRdef, hR'def, hBr μ α k, hBr ν α k, Finset.sum_mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [Finset.sum_mul_sum, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [hPP μ α i j, Finset.smul_sum, Finset.sum_mul,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.smul_sum, Finset.sum_mul, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hPP ν α i' j', Finset.smul_sum, Finset.mul_sum,
          coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [Finset.smul_sum, Finset.mul_sum, coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun c' _ => ?_
        rw [smul_mul_smul, smul_mul_smul, ← smul_assoc, MvPolynomial.coeff_smul,
          smul_eq_mul]
        refine mul_eq_zero.mpr (Or.inr ?_)
        refine coeff_quad_ne G m (μ, b, (0 : Fin 4 → ℕ)) (α, c, (0 : Fin 4 → ℕ))
          (ν, b', (0 : Fin 4 → ℕ)) (α, c', (0 : Fin 4 → ℕ)) ?_
        intro hcon
        have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
          s ((μ, b, (0 : Fin 4 → ℕ)) : Jet (genRank G))) hcon
        simp only [] at h1
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
          Finsupp.single_apply] at h1
        rw [if_pos rfl,
          if_neg (by intro hh; exact hμα (congrArg
            (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
          if_neg (by intro hh; exact hμν (congrArg
            (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm),
          if_neg (by intro hh; exact hμα (congrArg
            (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
          hmz μ (Ne.symm hμα) b (0 : Fin 4 → ℕ)] at h1
        norm_num at h1
      rw [show (P - Q + R) * (P' - Q' + R')
          = P * P' - P * Q' + P * R' - Q * P' + Q * Q' - Q * R'
            + R * P' - R * Q' + R * R' from by ring]
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub]
      rw [hPPc, hPQc, hPRc, hQPc, hQQc, hQRc, hRPc, hRQc, hRRc]
      ring
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (hterm k).trans (Complex.ofReal_mul _ _).symm

theorem genTracePair_F2_cross_coeff_zero (μ ν α α' : Fin 4)
    (a0 : Fin (genRank G))
    (hμν : μ ≠ ν) (hμα : α ≠ μ) (hαν : α ≠ ν) (hαα' : α' ≠ α) :
    MvPolynomial.coeff (Finsupp.single (α', a0, shiftJet μ 0) 1
        + Finsupp.single (α', a0, shiftJet ν 0) 1)
      (genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α))
      = 0 := by
  classical
  set m : Jet (genRank G) →₀ ℕ :=
    Finsupp.single (α', a0, shiftJet μ 0) 1
      + Finsupp.single (α', a0, shiftJet ν 0) 1 with hmdef
  have hshift : ∀ ρ σ : Fin 4, shiftJet ρ 0 = shiftJet σ 0 → ρ = σ := by
    intro ρ σ hh
    by_cases hρσ : σ = ρ
    · exact hρσ.symm
    · exfalso
      have h2 : (shiftJet ρ 0) σ = (shiftJet σ 0) σ := congrFun hh σ
      simp [shiftJet, hρσ] at h2
  have hshift0 : ∀ ρ : Fin 4, (0 : Fin 4 → ℕ) ≠ shiftJet ρ 0 := by
    intro ρ hh
    have h1 := congrArg (fun f : Fin 4 → ℕ => f ρ) hh
    simp [shiftJet] at h1
  have hna : ∀ (a : Fin (genRank G))
      (v : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ)),
      Finsupp.single (α, a, shiftJet μ 0) 1 + Finsupp.single v 1 ≠ m := by
    intro a v hcon
    have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
        s ((α, a, shiftJet μ 0) : Jet (genRank G))) hcon
    simp only [] at h1
    rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply] at h1
    have hn3 : ¬((α', a0, shiftJet μ 0) = (α, a, shiftJet μ 0)) :=
      fun hh => hαα' (congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)
    have hn4 : ¬((α', a0, shiftJet ν 0) = (α, a, shiftJet μ 0)) :=
      fun hh => hαα' (congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)
    rw [if_pos rfl, if_neg hn3, if_neg hn4] at h1
    split_ifs at h1
  have hma : ∀ (a : Fin (genRank G))
      (v : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ)),
      Finsupp.single (μ, a, shiftJet α 0) 1 + Finsupp.single v 1 ≠ m := by
    intro a v hcon
    have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
        s ((μ, a, shiftJet α 0) : Jet (genRank G))) hcon
    simp only [] at h1
    rw [hmdef, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply] at h1
    have hn3 : ¬((α', a0, shiftJet μ 0) = (μ, a, shiftJet α 0)) :=
      fun hh => hμα ((hshift μ α (congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh)).symm)
    have hn4 : ¬((α', a0, shiftJet ν 0) = (μ, a, shiftJet α 0)) :=
      fun hh => hαν ((hshift ν α (congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh)).symm)
    rw [if_pos rfl, if_neg hn3, if_neg hn4] at h1
    split_ifs at h1
  have hmz0 : ∀ ρ : Fin 4, (ρ = μ ∨ ρ = ν ∨ ρ = α) → ∀ b : Fin (genRank G),
      m (ρ, b, (0 : Fin 4 → ℕ)) = 0 := by
    intro ρ _hρ b
    rw [hmdef]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    rw [if_neg (fun hh => hshift0 μ ((congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh).symm)),
      if_neg (fun hh => hshift0 ν ((congrArg
        (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.2.2) hh).symm))]
    norm_num
  have hFk : ∀ k : Fin (genRank G),
      (genF0 G (AcoordL G) μ α) (genE G k)
        = coordDeriv μ ((AcoordL G α) (genE G k))
          - coordDeriv α ((AcoordL G μ) (genE G k))
          + (genBrk G (AcoordL G μ) (AcoordL G α)) (genE G k) := by
    intro k
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
  have hFk' : ∀ k : Fin (genRank G),
      (genF0 G (AcoordL G) ν α) (genE G k)
        = coordDeriv ν ((AcoordL G α) (genE G k))
          - coordDeriv α ((AcoordL G ν) (genE G k))
          + (genBrk G (AcoordL G ν) (AcoordL G α)) (genE G k) := by
    intro k
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
  have hAd : ∀ (ρ σ : Fin 4) (k : Fin (genRank G)),
      coordDeriv ρ ((AcoordL G σ) (genE G k))
        = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
            (MvPolynomial.X (σ, a, shiftJet ρ 0) : CoordPoly (genRank G)) := by
    intro ρ σ k
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  have hBr : ∀ (ρ σ : Fin 4) (k : Fin (genRank G)),
      (genBrk G (AcoordL G ρ) (AcoordL G σ)) (genE G k)
        = ∑ i, ∑ j, ((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
            ((AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)) :=
    fun ρ σ k => genBrk_apply G (AcoordL G ρ) (AcoordL G σ) (genE G k)
  have hPP : ∀ (ρ σ : Fin 4) (i j : Fin (genRank G)),
      (AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)
        = ∑ b, ∑ c, ((((genBasis G).repr (genE G i) b : ℝ) : ℂ) *
            (((genBasis G).repr (genE G j) c : ℝ) : ℂ)) •
              ((MvPolynomial.X (ρ, b, (0 : Fin 4 → ℕ)) *
                MvPolynomial.X (σ, c, (0 : Fin 4 → ℕ)) :
                  CoordPoly (genRank G))) := by
    intro ρ σ i j
    rw [AcoordL_apply, AcoordL_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [smul_mul_smul]
  have hXR : ∀ (ρ σ : Fin 4) (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ))
      (i j : Fin (genRank G)), ρ ≠ σ → (ρ = μ ∨ ρ = ν ∨ ρ = α) →
      (∀ b : Fin (genRank G), u ≠ (ρ, b, (0 : Fin 4 → ℕ))) →
      MvPolynomial.coeff m
        (MvPolynomial.X u * ((AcoordL G ρ) (genE G i) * (AcoordL G σ) (genE G j)) :
          CoordPoly (genRank G)) = 0 := by
    intro ρ σ u i j hρσ hρ hu
    rw [hPP ρ σ i j, Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_triple_ne G m (ρ, b, (0 : Fin 4 → ℕ)) (σ, c, (0 : Fin 4 → ℕ)) u
        (by
          intro hcon
          have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
            s ((ρ, b, (0 : Fin 4 → ℕ)) : Jet (genRank G))) hcon
          simp only [] at h1
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.single_apply] at h1
          rw [if_pos rfl,
            if_neg (by intro hh; exact hρσ (congrArg
              (fun w : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => w.1) hh).symm),
            if_neg (hu b), hmz0 ρ hρ b] at h1
          norm_num at h1),
      mul_zero]
  rw [genTracePair, coeff_sum' (genRank G) m]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hFk k, hFk' k]
  set P : CoordPoly (genRank G) :=
    coordDeriv μ ((AcoordL G α) (genE G k)) with hPdef
  set Q : CoordPoly (genRank G) :=
    coordDeriv α ((AcoordL G μ) (genE G k)) with hQdef
  set R : CoordPoly (genRank G) :=
    (genBrk G (AcoordL G μ) (AcoordL G α)) (genE G k) with hRdef
  set P' : CoordPoly (genRank G) :=
    coordDeriv ν ((AcoordL G α) (genE G k)) with hP'def
  set Q' : CoordPoly (genRank G) :=
    coordDeriv α ((AcoordL G ν) (genE G k)) with hQ'def
  set R' : CoordPoly (genRank G) :=
    (genBrk G (AcoordL G ν) (AcoordL G α)) (genE G k) with hR'def
  have hPPc : MvPolynomial.coeff m (P * P') = 0 := by
    rw [hPdef, hP'def, hAd μ α k, hAd ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (hna a (α, a', shiftJet ν 0)), mul_zero]
  have hPQc : MvPolynomial.coeff m (P * Q') = 0 := by
    rw [hPdef, hQ'def, hAd μ α k, hAd α ν k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (hna a (ν, a', shiftJet α 0)), mul_zero]
  have hQPc : MvPolynomial.coeff m (Q * P') = 0 := by
    rw [hQdef, hP'def, hAd α μ k, hAd ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (hma a (α, a', shiftJet ν 0)), mul_zero]
  have hQQc : MvPolynomial.coeff m (Q * Q') = 0 := by
    rw [hQdef, hQ'def, hAd α μ k, hAd α ν k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
      if_neg (hma a (ν, a', shiftJet α 0)), mul_zero]
  have hPRc : MvPolynomial.coeff m (P * R') = 0 := by
    rw [hPdef, hR'def, hAd μ α k, hBr ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hXR ν α (α, a, shiftJet μ 0) i j (Ne.symm hαν)
        (Or.inr (Or.inl rfl))
        (fun b hh => hαν (congrArg
          (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
      mul_zero]
  have hRPc : MvPolynomial.coeff m (R * P') = 0 := by
    rw [hRdef, hP'def, hBr μ α k, hAd ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Finset.sum_mul, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul,
      mul_comm ((AcoordL G μ) (genE G i) * (AcoordL G α) (genE G j))
        (MvPolynomial.X (α, a', shiftJet ν 0)),
      MvPolynomial.coeff_smul, smul_eq_mul,
      hXR μ α (α, a', shiftJet ν 0) i j (Ne.symm hμα)
        (Or.inl rfl)
        (fun b hh => hμα (congrArg
          (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
      mul_zero]
  have hQRc : MvPolynomial.coeff m (Q * R') = 0 := by
    rw [hQdef, hR'def, hAd α μ k, hBr ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      hXR ν α (μ, a, shiftJet α 0) i j (Ne.symm hαν)
        (Or.inr (Or.inl rfl))
        (fun b hh => hμν (congrArg
          (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
      mul_zero]
  have hRQc : MvPolynomial.coeff m (R * Q') = 0 := by
    rw [hRdef, hQ'def, hBr μ α k, hAd α ν k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Finset.sum_mul, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun a' _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul,
      mul_comm ((AcoordL G μ) (genE G i) * (AcoordL G α) (genE G j))
        (MvPolynomial.X (ν, a', shiftJet α 0)),
      MvPolynomial.coeff_smul, smul_eq_mul,
      hXR μ α (ν, a', shiftJet α 0) i j (Ne.symm hμα)
        (Or.inl rfl)
        (fun b hh => hμν (congrArg
          (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm),
      mul_zero]
  have hRRc : MvPolynomial.coeff m (R * R') = 0 := by
    rw [hRdef, hR'def, hBr μ α k, hBr ν α k, Finset.sum_mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun i' _ => ?_
    refine Finset.sum_eq_zero fun j' _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hPP μ α i j, Finset.smul_sum, Finset.sum_mul,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [hPP ν α i' j', Finset.smul_sum, Finset.mul_sum,
      coeff_sum' (genRank G) m]
    refine Finset.sum_eq_zero fun b' _ => ?_
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [smul_smul, smul_smul, smul_mul_smul, MvPolynomial.coeff_smul,
      smul_eq_mul,
      coeff_quad_ne G m (μ, b, (0 : Fin 4 → ℕ)) (α, c, (0 : Fin 4 → ℕ))
        (ν, b', (0 : Fin 4 → ℕ)) (α, c', (0 : Fin 4 → ℕ))
        (by
          intro hcon
          have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ =>
            s ((μ, b, (0 : Fin 4 → ℕ)) : Jet (genRank G))) hcon
          simp only [] at h1
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
            Finsupp.single_apply] at h1
          rw [if_pos rfl,
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            if_neg (by intro hh; exact hμν (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh).symm),
            if_neg (by intro hh; exact hμα (congrArg
              (fun u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => u.1) hh)),
            hmz0 μ (Or.inl rfl) b] at h1
          norm_num at h1),
      mul_zero]
  rw [show (P - Q + R) * (P' - Q' + R')
      = P * P' - P * Q' + P * R' - Q * P' + Q * Q' - Q * R'
        + R * P' - R * Q' + R * R' from by ring]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub]
  rw [hPPc, hPQc, hPRc, hQPc, hQQc, hQRc, hRPc, hRQc, hRRc]
  ring

theorem genTrFSq_coeff_gen (μ α : Fin 4) (a0 : Fin (genRank G))
    (hμα : α ≠ μ) :
    MvPolynomial.coeff (Finsupp.single (α, a0, shiftJet μ 0) 2)
        (genTrFSq G : genPoly G)
      = ((2 : ℝ) : ℂ) *
        (((minkowskiMetric μ μ * minkowskiMetric α α : ℝ) : ℂ)) *
        (((∑ k : Fin (genRank G),
              ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ)) : ℝ) : ℂ) := by
  classical
  set m : Jet (genRank G) →₀ ℕ := Finsupp.single (α, a0, shiftJet μ 0) 2 with hmdef
  set X := ∑ k : Fin (genRank G),
      ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) with hXdef
  have hXc : ((X : ℝ) : ℂ) = ∑ k : Fin (genRank G),
      (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
    rw [hXdef, Complex.ofReal_sum]
  have hswap : ∀ β γ : Fin 4,
      genTracePair G (genF0 G (AcoordL G) β γ) (genF0 G (AcoordL G) β γ)
        = genTracePair G (genF0 G (AcoordL G) γ β) (genF0 G (AcoordL G) γ β) := by
    intro β γ
    rw [genTracePair, genTracePair]
    exact Finset.sum_congr rfl fun k _ => by
      rw [genF0_antisymm G β γ, LinearMap.neg_apply, neg_mul_neg]
  have hgA : ∀ μ' ν' : Fin 4, μ' = μ → ν' = α →
      ((minkowskiMetric μ' μ' * minkowskiMetric ν' ν' : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν'))
      = (((minkowskiMetric μ μ * minkowskiMetric α α : ℝ) : ℂ)) * ((X : ℝ) : ℂ) := by
    intro μ' ν' h1 h2
    rw [h1, h2]
    rw [genTracePair_F_coeff G μ α (Ne.symm hμα) a0, hXc]
  have hgB : ∀ μ' ν' : Fin 4, μ' = α → ν' = μ →
      ((minkowskiMetric μ' μ' * minkowskiMetric ν' ν' : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν'))
      = (((minkowskiMetric α α * minkowskiMetric μ μ : ℝ) : ℂ)) * ((X : ℝ) : ℂ) := by
    intro μ' ν' h1 h2
    rw [h1, h2, hswap α μ]
    rw [genTracePair_F_coeff G μ α (Ne.symm hμα) a0, hXc]
  have hg0 : ∀ μ' ν' : Fin 4,
      ¬((μ' = μ ∧ ν' = α) ∨ (μ' = α ∧ ν' = μ)) →
      ((minkowskiMetric μ' μ' * minkowskiMetric ν' ν' : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν'))
      = 0 := by
    intro μ' ν' h
    rw [genTracePair_F_coeff_zero G μ α μ' ν' a0 h, mul_zero]
  have hsum : (∑ μ' : Fin 4, ∑ ν' : Fin 4,
      ((minkowskiMetric μ' μ' * minkowskiMetric ν' ν' : ℝ) : ℂ) *
        MvPolynomial.coeff m
          (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν')))
      = (((minkowskiMetric μ μ * minkowskiMetric α α : ℝ) : ℂ)) * ((X : ℝ) : ℂ)
        + (((minkowskiMetric α α * minkowskiMetric μ μ : ℝ) : ℂ)) * ((X : ℝ) : ℂ) := by
    classical
    have hinner : ∀ μ' : Fin 4, (∑ ν' : Fin 4,
        ((minkowskiMetric μ' μ' * minkowskiMetric ν' ν' : ℝ) : ℂ) *
          MvPolynomial.coeff m
            (genTracePair G (genF0 G (AcoordL G) μ' ν') (genF0 G (AcoordL G) μ' ν')))
        = (if μ' = μ then
            (((minkowskiMetric μ μ * minkowskiMetric α α : ℝ) : ℂ)) * ((X : ℝ) : ℂ)
          else (0 : ℂ))
          + (if μ' = α then
            (((minkowskiMetric α α * minkowskiMetric μ μ : ℝ) : ℂ)) * ((X : ℝ) : ℂ)
          else (0 : ℂ)) := by
      intro μ'
      by_cases h1 : μ' = μ
      · rw [h1]
        rw [Finset.sum_eq_single α]
        · rw [if_pos rfl, if_neg (Ne.symm hμα), add_zero]
          exact hgA μ α rfl rfl
        · intro ν' _ hν'
          exact hg0 μ ν' (by
            intro hcon
            rcases hcon with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact absurd hc2 hν'
            · exact absurd hc1 (Ne.symm hμα))
        · simp
      · by_cases h2 : μ' = α
        · rw [h2]
          rw [Finset.sum_eq_single μ]
          · rw [if_neg hμα, if_pos rfl, zero_add]
            exact hgB α μ rfl rfl
          · intro ν' _ hν'
            exact hg0 α ν' (by
              intro hcon
              rcases hcon with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · exact absurd hc1 hμα
              · exact absurd hc2 hν')
          · simp
        · rw [Finset.sum_eq_zero (fun ν' _ => hg0 μ' ν' (by
            intro hcon
            rcases hcon with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact absurd hc1 h1
            · exact absurd hc1 h2)),
          if_neg h1, if_neg h2, add_zero]
    rw [Finset.sum_congr rfl (fun μ' _ => hinner μ')]
    rw [Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ μ
        (fun _ => (((minkowskiMetric μ μ * minkowskiMetric α α : ℝ) : ℂ)) * ((X : ℝ) : ℂ)),
      Finset.sum_ite_eq' Finset.univ α
        (fun _ => (((minkowskiMetric α α * minkowskiMetric μ μ : ℝ) : ℂ)) * ((X : ℝ) : ℂ))]
    simp
  rw [genTrFSq_val]
  simp only [coeff_sum' (genRank G) m, MvPolynomial.coeff_smul, smul_eq_mul]
  rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
  ring

noncomputable def genStressEnergy (μ ν : Fin 4) : genObs G :=
  ∑ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ α) (genF0_carrier G ν α)
    + (((minkowskiMetric μ ν / 4 : ℝ) : ℂ)) • genTrFSq G

theorem genStressEnergy_def (μ ν : Fin 4) : genStressEnergy G μ ν =
    ∑ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ α) (genF0_carrier G ν α)
    + (((minkowskiMetric μ ν / 4 : ℝ) : ℂ)) • genTrFSq G := rfl

theorem genStressEnergy_val (μ ν : Fin 4) :
    (genStressEnergy G μ ν : genPoly G)
      = ∑ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) •
          genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α)
        + (((minkowskiMetric μ ν / 4 : ℝ) : ℂ)) • (genTrFSq G : genPoly G) := by
  rw [genStressEnergy_def, Subalgebra.coe_add, genObs_coe_sum G Finset.univ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun α _ => ?_) ?_
  · rw [genObs_coe_smul, genObsTracePair_apply]
    rfl
  · rw [genObs_coe_smul]

theorem genStressEnergy_coeff_diag (μ α₀ : Fin 4) (a0 : Fin (genRank G))
    (hμα₀ : α₀ ≠ μ) :
    MvPolynomial.coeff (Finsupp.single (α₀, a0, shiftJet μ 0) 2)
        (genStressEnergy G μ μ : genPoly G)
      = ((-(minkowskiMetric α₀ α₀ / 2) : ℝ) : ℂ) *
        (((∑ k : Fin (genRank G),
              ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ)) : ℝ) : ℂ) := by
  classical
  set m : Jet (genRank G) →₀ ℕ := Finsupp.single (α₀, a0, shiftJet μ 0) 2 with hmdef
  set X := ∑ k : Fin (genRank G),
      ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) with hXdef
  have hXc : ((X : ℝ) : ℂ) = ∑ k : Fin (genRank G),
      (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
    rw [hXdef, Complex.ofReal_sum]
  rw [genStressEnergy_val]
  simp only [coeff_sum' (genRank G) m, MvPolynomial.coeff_add,
    MvPolynomial.coeff_smul, smul_eq_mul]
  have hTP : (∑ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) *
      MvPolynomial.coeff m
        (genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) μ α)))
      = (((-minkowskiMetric α₀ α₀ : ℝ) : ℂ)) * ((X : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single α₀]
    · rw [genTracePair_F_coeff G μ α₀ (Ne.symm hμα₀) a0, hXc]
    · intro α _ hα
      by_cases hαμ : α = μ
      · subst hαμ
        rw [genF0_diag_zero G, genTracePair_zero_left, MvPolynomial.coeff_zero,
          mul_zero]
      · rw [genTracePair_F_coeff_zero G μ α₀ μ α a0 (by
          intro hcon
          rcases hcon with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
          · exact absurd hc2 hα
          · exact absurd hc1 (Ne.symm hμα₀)), mul_zero]
    · simp
  have hTr : (((minkowskiMetric μ μ / 4 : ℝ) : ℂ)) *
      MvPolynomial.coeff m ((genTrFSq G : genPoly G))
      = (((minkowskiMetric μ μ / 4 : ℝ) : ℂ)) * (((2 : ℝ) : ℂ) *
        (((minkowskiMetric μ μ * minkowskiMetric α₀ α₀ : ℝ) : ℂ)) * ((X : ℝ) : ℂ)) := by
    rw [genTrFSq_coeff_gen G μ α₀ a0 hμα₀, ← hXdef]
  rw [hTP, hTr]
  have hdiv : ((minkowskiMetric μ μ / 4 : ℝ) : ℂ)
      = ((minkowskiMetric μ μ : ℝ) : ℂ) / ((4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
  have hsq : ((minkowskiMetric μ μ : ℝ) : ℂ) * ((minkowskiMetric μ μ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj]
    exact minkowskiMetric_diag_sq μ
  rw [hdiv, Complex.ofReal_mul]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hsq2 : ((minkowskiMetric μ μ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [sq]; exact hsq
  rcases sq_eq_one_iff.mp hsq2 with h1 | h1
  · rw [h1]
    ring
  · rw [h1]
    ring

theorem genStressEnergy_coeff_cross (μ ν α₀ : Fin 4) (a0 : Fin (genRank G))
    (hμν : μ ≠ ν) (hμα₀ : α₀ ≠ μ) (hνα₀ : α₀ ≠ ν) :
    MvPolynomial.coeff (Finsupp.single (α₀, a0, shiftJet μ 0) 1
        + Finsupp.single (α₀, a0, shiftJet ν 0) 1)
        (genStressEnergy G μ ν : genPoly G)
      = (((-minkowskiMetric α₀ α₀ : ℝ) : ℂ)) *
        (((∑ k : Fin (genRank G),
              ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ)) : ℝ) : ℂ) := by
  classical
  set m : Jet (genRank G) →₀ ℕ :=
    Finsupp.single (α₀, a0, shiftJet μ 0) 1
      + Finsupp.single (α₀, a0, shiftJet ν 0) 1 with hmdef
  set X := ∑ k : Fin (genRank G),
      ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) with hXdef
  have hXc : ((X : ℝ) : ℂ) = ∑ k : Fin (genRank G),
      (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
    rw [hXdef, Complex.ofReal_sum]
  rw [genStressEnergy_val]
  simp only [coeff_sum' (genRank G) m, MvPolynomial.coeff_add,
    MvPolynomial.coeff_smul, smul_eq_mul]
  have hTP : (∑ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) *
      MvPolynomial.coeff m
        (genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α)))
      = (((-minkowskiMetric α₀ α₀ : ℝ) : ℂ)) * ((X : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single α₀]
    · rw [genTracePair_F2_cross_coeff G μ ν α₀ a0 hμα₀ hνα₀, hXc]
    · intro α _ hα
      by_cases hαμ : α = μ
      · subst hαμ
        rw [genF0_diag_zero G, genTracePair_zero_left, MvPolynomial.coeff_zero,
          mul_zero]
      · by_cases hαν : α = ν
        · subst hαν
          rw [genF0_diag_zero G, genTracePair_zero_right, MvPolynomial.coeff_zero,
            mul_zero]
        · rw [genTracePair_F2_cross_coeff_zero G μ ν α α₀ a0 hμν hαμ hαν
            (Ne.symm hα), mul_zero]
    · simp
  have hTr : (((minkowskiMetric μ ν / 4 : ℝ) : ℂ)) *
      MvPolynomial.coeff m ((genTrFSq G : genPoly G)) = 0 := by
    have hmz : (((minkowskiMetric μ ν / 4 : ℝ) : ℂ)) = 0 := by
      rw [minkowskiMetric_offdiag (show μ ≠ ν from hμν)]
      simp
    rw [hmz, zero_mul]
  rw [hTP, hTr, add_zero]

theorem genStressEnergy_dim (μ ν : Fin 4) :
    classicalDim (genRank G) (genStressEnergy G μ ν : genPoly G) = 4 := by
  classical
  have hr : 0 < genRank G := genRank_pos G
  obtain ⟨a0, ha0⟩ := exists_repr_ne_zero G (genE G ⟨0, hr⟩) (genE_ne_zero G ⟨0, hr⟩)
  have hXpos : (0 : ℝ) < ∑ k : Fin (genRank G),
      (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 := by
    have h2 : (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
        (genBasis G).repr (genE G ⟨0, hr⟩) a0
        ≤ ∑ k : Fin (genRank G),
          (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 :=
      Finset.single_le_sum
        (f := fun k => (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ _)
    have h3 : (0 : ℝ) < (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
        (genBasis G).repr (genE G ⟨0, hr⟩) a0 :=
      mul_self_pos.mpr ha0
    linarith
  have hle : classicalDim (genRank G) (genStressEnergy G μ ν : genPoly G) ≤ 4 := by
    rw [genStressEnergy_val]
    refine le_trans (classicalDim_add_le (genRank G) _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans (classicalDim_sum_le Finset.univ _) ?_
      refine Finset.sup_le fun α _ => ?_
      by_cases hαμ : α = μ
      · subst hαμ
        rw [genF0_diag_zero G, genTracePair_zero_left, smul_zero,
          classicalDim_zero (genRank G)]
        omega
      · by_cases hαν : α = ν
        · subst hαν
          rw [genF0_diag_zero G, genTracePair_zero_right, smul_zero,
            classicalDim_zero (genRank G)]
          omega
        · have hc : ((-minkowskiMetric α α : ℝ) : ℂ) ≠ 0 := by
            rw [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
            exact Complex.ofReal_ne_zero.mp (minkowskiMetric_diag_ne_zero α)
          rw [classicalDim_smul (genRank G) hc]
          have h1 := genTracePair_dim_le G (genF0 G (AcoordL G) μ α)
            (genF0 G (AcoordL G) ν α)
          have h2 := genDim_F G μ α (Ne.symm hαμ)
          have h3 := genDim_F G ν α (Ne.symm hαν)
          omega
    · by_cases hμν : μ = ν
      · have hc : ((minkowskiMetric μ ν / 4 : ℝ) : ℂ) ≠ 0 := by
          subst hμν
          rw [ne_eq, Complex.ofReal_eq_zero]
          exact div_ne_zero (Complex.ofReal_ne_zero.mp (minkowskiMetric_diag_ne_zero μ))
            (by norm_num)
        rw [classicalDim_smul (genRank G) hc, genTrFSq_dim G]
      · have h0 : ((minkowskiMetric μ ν / 4 : ℝ) : ℂ) = 0 := by
          rw [minkowskiMetric_offdiag hμν]
          norm_num
        rw [h0, zero_smul, classicalDim_zero (genRank G)]
        omega
  by_cases hμν : μ = ν
  · subst hμν
    obtain ⟨α₀, hα₀μ⟩ : ∃ α₀ : Fin 4, α₀ ≠ μ := by
      by_cases h : μ = 0
      · subst h
        exact ⟨1, by decide⟩
      · exact ⟨0, Ne.symm h⟩
    have hc : MvPolynomial.coeff (Finsupp.single (α₀, a0, shiftJet μ 0) 2)
        (genStressEnergy G μ μ : genPoly G) ≠ 0 := by
      rw [genStressEnergy_coeff_diag G μ α₀ a0 hα₀μ]
      refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (ne_of_gt hXpos))
      rw [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
      exact div_ne_zero (Complex.ofReal_ne_zero.mp (minkowskiMetric_diag_ne_zero α₀))
        (by norm_num)
    have hmem : Finsupp.single (α₀, a0, shiftJet μ 0) 2
        ∈ (genStressEnergy G μ μ : genPoly G).support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hvar : wtVar (α₀, a0, shiftJet μ 0) = 2 := by
      have h2 := wtE_shift_single G μ α₀ a0
      rw [wtE_single, one_mul] at h2
      exact h2
    have hw := wtE_le_classicalDim (genRank G) hmem
    rw [wtE_single, hvar] at hw
    norm_num at hw
    exact le_antisymm hle hw
  · obtain ⟨α₀, hα₀μ, hα₀ν⟩ : ∃ α₀ : Fin 4, α₀ ≠ μ ∧ α₀ ≠ ν := by
      by_cases hμ0 : μ = 0
      · by_cases hν1 : ν = 1
        · subst hμ0; subst hν1
          exact ⟨2, by decide⟩
        · subst hμ0
          exact ⟨1, by decide, Ne.symm hν1⟩
      · by_cases hν0 : ν = 0
        · by_cases hμ1 : μ = 1
          · subst hν0; subst hμ1
            exact ⟨2, by decide⟩
          · subst hν0
            exact ⟨1, Ne.symm hμ1, by decide⟩
        · exact ⟨0, Ne.symm hμ0, Ne.symm hν0⟩
    have hc : MvPolynomial.coeff (Finsupp.single (α₀, a0, shiftJet μ 0) 1
        + Finsupp.single (α₀, a0, shiftJet ν 0) 1)
        (genStressEnergy G μ ν : genPoly G) ≠ 0 := by
      rw [genStressEnergy_coeff_cross G μ ν α₀ a0 hμν hα₀μ hα₀ν]
      refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (ne_of_gt hXpos))
      rw [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
      exact Complex.ofReal_ne_zero.mp (minkowskiMetric_diag_ne_zero α₀)
    have hmem : Finsupp.single (α₀, a0, shiftJet μ 0) 1
        + Finsupp.single (α₀, a0, shiftJet ν 0) 1
        ∈ (genStressEnergy G μ ν : genPoly G).support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hw := wtE_le_classicalDim (genRank G) hmem
    have hw1 : wtE (Finsupp.single (α₀, a0, shiftJet μ 0) 1) = 2 :=
      wtE_shift_single G μ α₀ a0
    have hw2 : wtE (Finsupp.single (α₀, a0, shiftJet ν 0) 1) = 2 :=
      wtE_shift_single G ν α₀ a0
    rw [wtE_add, hw1, hw2] at hw
    norm_num at hw
    exact le_antisymm hle hw

theorem genStressEnergy_self_conj (μ ν : Fin 4) :
    genObsConj G (genStressEnergy G μ ν) = genStressEnergy G μ ν := by
  classical
  have hcs : ∀ (r : ℝ) (p : genPoly G),
      genConj G (((r : ℝ) : ℂ) • p) = ((r : ℝ) : ℂ) • genConj G p := by
    intro r p
    rw [genConj_smul, starRingEnd_ofReal']
  have hF0c : ∀ β γ : Fin 4, genConjAmb G (genF0 G (AcoordL G) β γ)
      = genF0 G (AcoordL G) β γ := by
    intro β γ
    refine LinearMap.ext fun X => ?_
    rw [genConjAmb_apply]
    exact genConj_genF0_AcoordL G β γ X
  have hTrc : genConj G ((genTrFSq G : genObs G) : genPoly G)
      = ((genTrFSq G : genObs G) : genPoly G) :=
    congrArg Subtype.val (genTrFSq_self_conj G)
  apply Subtype.ext
  show genConj G ((genStressEnergy G μ ν : genObs G) : genPoly G)
    = ((genStressEnergy G μ ν : genObs G) : genPoly G)
  rw [genStressEnergy_val, genConj_add, genConj_sum]
  have h1 : ∀ α : Fin 4, genConj G (((-minkowskiMetric α α : ℝ) : ℂ) •
      genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α))
      = (((-minkowskiMetric α α : ℝ) : ℂ)) •
        genTracePair G (genF0 G (AcoordL G) μ α) (genF0 G (AcoordL G) ν α) := by
    intro α
    rw [hcs, genConj_tracePair, hF0c μ α, hF0c ν α]
  rw [Finset.sum_congr rfl (fun α _ => h1 α), hcs, hTrc]

theorem genStressEnergy_00_nonzero : genStressEnergy G 0 0 ≠ 0 := by
  classical
  have hr : 0 < genRank G := genRank_pos G
  obtain ⟨a0, ha0⟩ := exists_repr_ne_zero G (genE G ⟨0, hr⟩) (genE_ne_zero G ⟨0, hr⟩)
  have hXpos : (0 : ℝ) < ∑ k : Fin (genRank G),
      (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 := by
    have h2 : (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
        (genBasis G).repr (genE G ⟨0, hr⟩) a0
        ≤ ∑ k : Fin (genRank G),
          (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 :=
      Finset.single_le_sum
        (f := fun k => (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ _)
    have h3 : (0 : ℝ) < (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
        (genBasis G).repr (genE G ⟨0, hr⟩) a0 :=
      mul_self_pos.mpr ha0
    linarith
  intro hzero
  have hv : (genStressEnergy G 0 0 : genPoly G) = 0 := by rw [hzero]; rfl
  have hc := genStressEnergy_coeff_diag G 0 1 a0 (by decide)
  rw [hv, MvPolynomial.coeff_zero] at hc
  rcases mul_eq_zero.mp hc.symm with h1 | h2
  · rw [minkowskiMetric_diag_one] at h1
    norm_num at h1
  · have hX : ((∑ k : Fin (genRank G),
        ((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ)) : ℝ) = 0 := by
      rw [Complex.ofReal_eq_zero] at h2
      exact h2
    linarith

theorem genStressEnergy_symm (μ ν : Fin 4) :
    genStressEnergy G μ ν = genStressEnergy G ν μ := by
  rw [genStressEnergy_def, genStressEnergy_def]
  have h1 : ∀ α : Fin 4, (((-minkowskiMetric α α : ℝ) : ℂ)) •
      genObsTracePair G (genF0_carrier G μ α) (genF0_carrier G ν α)
      = (((-minkowskiMetric α α : ℝ) : ℂ)) •
        genObsTracePair G (genF0_carrier G ν α) (genF0_carrier G μ α) :=
    fun α => by
      congr 1
      apply Subtype.ext
      rw [genObsTracePair_apply, genObsTracePair_apply, genTracePair_symm]
  rw [Finset.sum_congr rfl (fun α _ => h1 α), minkowskiMetric_symm μ ν]

noncomputable def genUvCoeff : genObs G → ℝ :=
  fun _ => ((48 : ℝ) * (Module.finrank ℝ (LieCarrier G) : ℝ)) / (Real.pi ^ 4)

theorem genUvCoeff_pos (P : genObs G) : 0 < genUvCoeff G P := by
  have h1 : 1 < Module.finrank ℝ (LieCarrier G) := finrank_lie_gt_one (G := G)
  refine div_pos ?_ ?_
  · exact mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  · positivity

theorem genUvCoeff_tr_F_sq_eq :
    genUvCoeff G (genTrFSq G)
      = ((48 : ℝ) * (Module.finrank ℝ (LieCarrier G) : ℝ)) / (Real.pi ^ 4) :=
  rfl

/-- Degree-slice ℓ² coefficient mass: sum of squared coefficient norms over the
top-weight monomials of `P`, i.e. the monomials whose weight equals the classical
dimension of `P`. This is the mass that survives the short-distance ray collapse. -/
noncomputable def genQuadForm (P : genObs G) : ℝ :=
  ∑ j ∈ P.val.support.filter (fun j => wtE j = genClassicalDimObs G P),
    ‖P.val.coeff j‖ ^ 2

theorem genQuadForm_pos (P : genObs G) (hP : P ≠ 0) :
    0 < genQuadForm G P := by
  have hval : P.val ≠ 0 := fun h => hP (Subtype.ext h)
  have hsup : P.val.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr ?_
    intro hempty
    refine hval ?_
    have has := MvPolynomial.as_sum P.val
    rw [has, hempty]
    simp
  obtain ⟨j₀, hj₀⟩ := hsup
  have himg_ne : (P.val.support.image (fun β => wtE β)).Nonempty :=
    ⟨wtE j₀, Finset.mem_image.mpr ⟨j₀, hj₀, rfl⟩⟩
  have hmax_mem := Finset.max'_mem (P.val.support.image (fun β => wtE β)) himg_ne
  obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hmax_mem
  have hsup_eq : P.val.support.sup (fun β => wtE β) = wtE j := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun β hβ => ?_
      refine (Finset.le_max' (P.val.support.image (fun β => wtE β))
        (wtE β) (Finset.mem_image.mpr ⟨β, hβ, rfl⟩)).trans ?_
      rw [hje]
    · exact Finset.le_sup (f := fun β => wtE β) hj
  have hmem : j ∈ P.val.support.filter (fun j => wtE j = genClassicalDimObs G P) := by
    refine Finset.mem_filter.mpr ⟨hj, ?_⟩
    show wtE j = classicalDim (genRank G) (P : genPoly G)
    exact hsup_eq.symm
  have hcoeff : P.val.coeff j ≠ 0 := (MvPolynomial.mem_support_iff).mp hj
  have hterm : 0 < ‖P.val.coeff j‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcoeff) 2
  have hle := Finset.single_le_sum
    (f := fun i : Jet (genRank G) →₀ ℕ => ‖P.val.coeff i‖ ^ 2)
    (fun i _ => pow_nonneg (norm_nonneg _) 2) hmem
  exact lt_of_lt_of_le hterm hle

theorem genQuadForm_smul (c : ℂ) (hc : c ≠ 0) (P : genObs G) :
    genQuadForm G (c • P) = ‖c‖ ^ 2 * genQuadForm G P := by
  have hcoe : ((c • P : genObs G) : genPoly G) = c • P.val :=
    Subalgebra.coe_smul (genObs G) c P
  have hsup : ((c • P : genObs G) : genPoly G).support = P.val.support := by
    rw [hcoe, MvPolynomial.support_smul_eq hc]
  have hdim : genClassicalDimObs G (c • P) = genClassicalDimObs G P := by
    show classicalDim (genRank G) ((c • P : genObs G) : genPoly G)
      = classicalDim (genRank G) ((P : genObs G) : genPoly G)
    simp only [classicalDim, hsup]
  have hq : ∀ j : Jet (genRank G) →₀ ℕ,
      ((c • P : genObs G) : genPoly G).coeff j = c * P.val.coeff j := by
    intro j
    rw [hcoe, MvPolynomial.coeff_smul, smul_eq_mul]
  calc genQuadForm G (c • P)
      = ∑ j ∈ ((c • P : genObs G) : genPoly G).support.filter
          (fun j => wtE j = genClassicalDimObs G (c • P)),
          ‖((c • P : genObs G) : genPoly G).coeff j‖ ^ 2 := rfl
    _ = ∑ j ∈ P.val.support.filter (fun j => wtE j = genClassicalDimObs G P),
          (‖c‖ ^ 2 * ‖P.val.coeff j‖ ^ 2) := by
          refine Finset.sum_congr ?_ fun j _ => ?_
          · rw [hsup, hdim]
          · rw [hq j, norm_mul]
            ring
    _ = ‖c‖ ^ 2 * ∑ j ∈ P.val.support.filter (fun j => wtE j = genClassicalDimObs G P),
          ‖P.val.coeff j‖ ^ 2 :=
        Eq.symm (Finset.mul_sum _ _ _)

noncomputable def genUvCoeffH : genObs G → ℝ :=
  fun P => genUvCoeff G P * (genQuadForm G P / genQuadForm G (genTrFSq G))

theorem genUvCoeffH_pos (P : genObs G) (hP : P ≠ 0) :
    0 < genUvCoeffH G P :=
  mul_pos (genUvCoeff_pos G P)
    (div_pos (genQuadForm_pos G P hP)
      (genQuadForm_pos G (genTrFSq G) (genTrFSq_ne_zero G)))

theorem genUvCoeffH_tr_F_sq_eq :
    genUvCoeffH G (genTrFSq G)
      = ((48 : ℝ) * (Module.finrank ℝ (LieCarrier G) : ℝ)) / (Real.pi ^ 4) := by
  have hq : genQuadForm G (genTrFSq G) ≠ 0 :=
    ne_of_gt (genQuadForm_pos G (genTrFSq G) (genTrFSq_ne_zero G))
  have h1 : genUvCoeffH G (genTrFSq G)
      = genUvCoeff G (genTrFSq G)
        * (genQuadForm G (genTrFSq G) / genQuadForm G (genTrFSq G)) := rfl
  rw [h1, genUvCoeff_tr_F_sq_eq, div_self hq, mul_one]

theorem genUvCoeffH_smul (z : ℂ) (hz : z ≠ 0) (P : genObs G) :
    genUvCoeffH G (z • P) = ‖z‖ ^ 2 * genUvCoeffH G P := by
  have hq : genQuadForm G (genTrFSq G) ≠ 0 :=
    ne_of_gt (genQuadForm_pos G (genTrFSq G) (genTrFSq_ne_zero G))
  show genUvCoeff G (z • P)
      * (genQuadForm G (z • P) / genQuadForm G (genTrFSq G))
    = ‖z‖ ^ 2 * (genUvCoeff G P
      * (genQuadForm G P / genQuadForm G (genTrFSq G)))
  rw [genQuadForm_smul G z hz P]
  have huv : genUvCoeff G (z • P) = genUvCoeff G P := rfl
  rw [huv]
  field_simp

noncomputable def genAnomalousExponent : genObs G → ℝ := fun _ => 0

theorem genAnomalous_tr_F_sq : genAnomalousExponent G (genTrFSq G) = 0 := rfl

theorem genAnomalous_stress_energy (μ ν : Fin 4) :
    genAnomalousExponent G (genStressEnergy G μ ν) = 0 := rfl

noncomputable def genOpeCoeff (P Q R : genObs G) (z : EuclideanSpace4) : ℂ :=
  ((‖z‖ : ℝ) : ℂ) ^ (((genClassicalDimObs G R : ℤ) - (genClassicalDimObs G P : ℤ))
    - (genClassicalDimObs G Q : ℤ))

theorem genOpeCoeff_scaling (P Q R : genObs G) (scale : ℝ) (z : EuclideanSpace4)
    (hscale : 0 < scale) :
    genOpeCoeff G P Q R (scale • z)
      = ((scale : ℝ) : ℂ) ^ ((genClassicalDimObs G R : ℤ)
          - (genClassicalDimObs G P : ℤ) - (genClassicalDimObs G Q : ℤ))
        * genOpeCoeff G P Q R z := by
  rw [genOpeCoeff, norm_smul, Real.norm_eq_abs, abs_of_pos hscale,
    Complex.ofReal_mul, mul_zpow]
  rw [genOpeCoeff]

theorem coord_jet_universal_obs (jet : List (Fin 4) → Fin 4 → (LieCarrier G →ₗ[ℝ] ℂ))
    (hjet : ∀ (α β : List (Fin 4)), α.Perm β → jet α = jet β) :
    ∃ (ev : genPoly G →+* ℂ),
      (∀ c : ℂ, ev (algebraMap ℂ (genPoly G) c) = c) ∧
      (∀ (α : List (Fin 4)) (ν : Fin 4) (X : LieCarrier G),
        ev (α.foldr (fun ρ (P : genPoly G) => coordDeriv ρ P) (AcoordL G ν X))
          = jet α ν X) :=
  coord_jet_universal G jet hjet

theorem coordPoly_generated_obs (S : Subalgebra ℂ (genPoly G))
    (hA : ∀ (μ : Fin 4) (X : LieCarrier G), AcoordL G μ X ∈ S)
    (hD : ∀ (μ : Fin 4) (f : genPoly G), f ∈ S → coordDeriv μ f ∈ S) :
    S = ⊤ :=
  coordPoly_generated G S hA hD

end StressEnergyAndPerturbativeLayer

end

end Judge.DeepMindGeneralCurvOps
