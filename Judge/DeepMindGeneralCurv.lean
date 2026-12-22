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
import Judge.DeepMindGeneralCurvOps

/-!
# General Compact Simple Lie Group Classical Layer, Part 3: Transfer & Full Record

This file proves the record-level transfer theorems on `genObs G` and `genLieGen G`
and assembles the canonical `CurvaturePolynomialAlgebra G` instance `generalCurvRecord`
for an arbitrary `[CompactSimpleLieGroup G]`, using zero `sorry` and only standard axioms.
-/

namespace Judge.DeepMindGeneralCurv

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieConsequences
  Judge.DeepMindLieTopology Judge.DeepMindLieAdCont Judge.DeepMindLieHaar
  Judge.DeepMindLieBracket Judge.DeepMindLieKilling Judge.DeepMindLieTriple
  Judge.DeepMindCurvCoord Judge.DeepMindGeneralCurvBase Judge.DeepMindGeneralCurvOps
open scoped InnerProductSpace Real Topology Matrix BigOperators

set_option maxHeartbeats 2000000

noncomputable section

section RecordTransferLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-! ### Part 1: Classical-dimension laws on `genObs G` -/

theorem genClassicalDimObs_zero : genClassicalDimObs G 0 = 0 := by
  show classicalDim (genRank G) ((0 : genObs G) : genPoly G) = 0
  rw [Subalgebra.coe_zero]
  exact classicalDim_zero (genRank G)

theorem genClassicalDimObs_one : genClassicalDimObs G 1 = 0 := by
  show classicalDim (genRank G) ((1 : genObs G) : genPoly G) = 0
  rw [Subalgebra.coe_one]
  exact classicalDim_one (genRank G)

theorem genClassicalDimObs_conj (P : genObs G) :
    genClassicalDimObs G (genObsConj G P) = genClassicalDimObs G P := by
  show classicalDim (genRank G) (genConj G ((P : genObs G) : genPoly G))
    = classicalDim (genRank G) ((P : genObs G) : genPoly G)
  exact genClassicalDim_conj G _

theorem genClassicalDimObs_smul (c : ℂ) (hc : c ≠ 0) (P : genObs G) :
    genClassicalDimObs G (c • P) = genClassicalDimObs G P := by
  show classicalDim (genRank G) ((c • (P : genObs G) : genObs G) : genPoly G) = _
  rw [show ((c • (P : genObs G) : genObs G) : genPoly G) = c • ((P : genObs G) : genPoly G)
    from rfl, classicalDim_smul (genRank G) hc]
  rfl

theorem genClassicalDimObs_add_le (P Q : genObs G) :
    genClassicalDimObs G (P + Q)
      ≤ max (genClassicalDimObs G P) (genClassicalDimObs G Q) := by
  show classicalDim (genRank G) (((P : genObs G) + (Q : genObs G) : genObs G) : genPoly G)
    ≤ max (classicalDim (genRank G) ((P : genObs G) : genPoly G))
      (classicalDim (genRank G) ((Q : genObs G) : genPoly G))
  rw [Subalgebra.coe_add]
  exact classicalDim_add_le (genRank G) _ _

theorem genClassicalDimObs_mul_le (P Q : genObs G) :
    genClassicalDimObs G (P * Q)
      ≤ genClassicalDimObs G P + genClassicalDimObs G Q := by
  show classicalDim (genRank G) (((P : genObs G) * (Q : genObs G) : genObs G) : genPoly G)
    ≤ classicalDim (genRank G) ((P : genObs G) : genPoly G)
      + classicalDim (genRank G) ((Q : genObs G) : genPoly G)
  rw [Subalgebra.coe_mul]
  exact classicalDim_mul_le (genRank G) _ _

theorem genClassicalDimObs_mul (P Q : genObs G) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (_hPQ : P * Q ≠ 0) :
    genClassicalDimObs G (P * Q) = genClassicalDimObs G P + genClassicalDimObs G Q := by
  show classicalDim (genRank G) (((P : genObs G) * (Q : genObs G) : genObs G) : genPoly G)
    = classicalDim (genRank G) ((P : genObs G) : genPoly G)
      + classicalDim (genRank G) ((Q : genObs G) : genPoly G)
  rw [Subalgebra.coe_mul]
  exact classicalDim_mul (genRank G) (fun hz => hP (Subtype.ext hz))
    (fun hz => hQ (Subtype.ext hz))

theorem mem_genObsFilt_iff_dim_le (d : ℕ) (P : genObs G) :
    P ∈ genObsFilt G d ↔ genClassicalDimObs G P ≤ d :=
  mem_genObsFilt_iff G d P

/-! ### Part 2: `genF0_carrier`, covariant derivative, Lie filtration, generation -/

theorem genF0_carrier_antisymm_eq (μ ν : Fin 4) :
    genF0_carrier G μ ν = -genF0_carrier G ν μ := by
  refine Subtype.ext ?_
  show genF0 G (AcoordL G) μ ν = -(genF0 G (AcoordL G) ν μ)
  exact genF0_antisymm G μ ν

theorem genF0_carrier_ne_zero (μ ν : Fin 4) (hμν : μ ≠ ν) :
    genF0_carrier G μ ν ≠ 0 := by
  intro h
  exact genF0_ne_zero G μ ν hμν (congrArg Subtype.val h)

theorem genF0_carrier_comp_injective (μ ν : Fin 4) (hμν : μ ≠ ν) :
    Function.Injective (genLieGenComp G (genF0_carrier G μ ν)) := by
  intro X Y hXY
  refine genF0_injective G μ ν hμν ?_
  rw [← genF0_carrier_apply G μ ν X, ← genF0_carrier_apply G μ ν Y]
  exact hXY

theorem genClassicalDimLie_covDeriv_le (μ : Fin 4) (Φ : genLieGen G) :
    genDim G ((genLieGenCovDeriv G μ) Φ) ≤ genDim G Φ + 1 :=
  genDim_carrier_covDeriv_le G μ Φ

theorem genClassicalDimLie_covDeriv (μ : Fin 4) (Φ : genLieGen G)
    (hcv : (genLieGenCovDeriv G μ Φ : genAmb G) ≠ 0) :
    genDim G ((genLieGenCovDeriv G μ) Φ) = genDim G Φ + 1 :=
  genDim_carrier_covDeriv G μ Φ hcv

theorem genLieGenCovDeriv_leibniz (μ : Fin 4) (A B : genLieGen G) :
    (genLieGenCovDeriv G μ) (⁅A, B⁆)
      = ⁅genLieGenCovDeriv G μ A, B⁆ + ⁅A, genLieGenCovDeriv G μ B⁆ := by
  apply Subtype.ext
  show genCovC G μ (genBrk G (A : genAmb G) (B : genAmb G))
    = genBrk G (genCovC G μ (A : genAmb G)) (B : genAmb G)
      + genBrk G (A : genAmb G) (genCovC G μ (B : genAmb G))
  exact genCovC_leibniz G μ (A : genAmb G) (B : genAmb G)

theorem genLieGenCovDeriv_ricci (μ ν : Fin 4) (A : genLieGen G) :
    (genLieGenCovDeriv G μ) ((genLieGenCovDeriv G ν) A)
      - (genLieGenCovDeriv G ν) ((genLieGenCovDeriv G μ) A)
      = ⁅genF0_carrier G μ ν, A⁆ := by
  apply Subtype.ext
  show genCovC G μ (genCovC G ν (A : genAmb G))
    - genCovC G ν (genCovC G μ (A : genAmb G))
    = genBrk G (genF0 G (AcoordL G) μ ν) (A : genAmb G)
  exact genCovC_ricci G μ ν (A : genAmb G)

theorem genLieGenCovDeriv_bianchi_comp (l μ ν : Fin 4) (X : LieCarrier G) :
    genLieGenComp G ((genLieGenCovDeriv G l) (genF0_carrier G μ ν)
      + (genLieGenCovDeriv G μ) (genF0_carrier G ν l)
      + (genLieGenCovDeriv G ν) (genF0_carrier G l μ)) X = 0 := by
  have hmap : genLieGenComp G ((genLieGenCovDeriv G l) (genF0_carrier G μ ν)
      + (genLieGenCovDeriv G μ) (genF0_carrier G ν l)
      + (genLieGenCovDeriv G ν) (genF0_carrier G l μ))
    = genCovC G l (genF0 G (AcoordL G) μ ν)
      + genCovC G μ (genF0 G (AcoordL G) ν l)
      + genCovC G ν (genF0 G (AcoordL G) l μ) := rfl
  rw [hmap, LinearMap.congr_fun (genCovC_bianchi G l μ ν) X, LinearMap.zero_apply]

theorem genLieGenCovDeriv_bianchi (l μ ν : Fin 4) :
    (genLieGenCovDeriv G l) (genF0_carrier G μ ν)
      + (genLieGenCovDeriv G μ) (genF0_carrier G ν l)
      + (genLieGenCovDeriv G ν) (genF0_carrier G l μ) = 0 := by
  refine genLieGenComp_injective G (LinearMap.ext fun X => ?_)
  rw [genLieGenCovDeriv_bianchi_comp G l μ ν X, genLieGenComp_apply,
    Submodule.coe_zero, LinearMap.zero_apply]

noncomputable def genLieFilt (d : ℕ) : Submodule ℂ (genLieGen G) where
  carrier := {Φ | genDim G (Φ : genAmb G) ≤ d}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Submodule.coe_zero, genDim_zero]
    exact Nat.zero_le d
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_setOf_eq, Submodule.coe_add] at hA hB ⊢
    exact le_trans (genDim_add_le G _ _) (max_le hA hB)
  smul_mem' := fun c {A} hA => by
    simp only [Set.mem_setOf_eq, Submodule.coe_smul] at hA ⊢
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, genDim_zero]; exact Nat.zero_le d
    · rw [genDim_smul G c hc]; exact hA

theorem genLieFilt_mono : Monotone (genLieFilt G) := fun _ _ h _ hΦ =>
  le_trans hΦ h

theorem mem_genLieFilt_iff_dim_le (d : ℕ) (Φ : genLieGen G) :
    Φ ∈ genLieFilt G d ↔ genDim G (Φ : genAmb G) ≤ d := Iff.rfl

theorem genClassicalDimLie_bracket_le (A B : genLieGen G) :
    genDim G ((⁅A, B⁆ : genLieGen G) : genAmb G)
      ≤ genDim G (A : genAmb G) + genDim G (B : genAmb G) := by
  show genDim G (genBrk G (A : genAmb G) (B : genAmb G)) ≤ _
  exact genDim_brk_le G _ _

theorem genLieGen_generated (S : Submodule ℂ (genLieGen G))
    (hF : ∀ μ ν : Fin 4, genF0_carrier G μ ν ∈ S)
    (hD : ∀ μ : Fin 4, ∀ Φ ∈ S, (genLieGenCovDeriv G μ) Φ ∈ S)
    (hB : ∀ A B : genLieGen G, A ∈ S → B ∈ S → (⁅A, B⁆ : genLieGen G) ∈ S) :
    S = ⊤ := by
  have hmem : ∀ x : genAmb G, x ∈ genLieGen G →
      x ∈ S.map (genLieGen G).subtype := by
    intro x hx
    exact genLieGen_minimal (G := G) (S := S.map (genLieGen G).subtype)
      (fun μ ν => Submodule.mem_map.mpr ⟨genF0_carrier G μ ν, hF μ ν, rfl⟩)
      (fun μ Φ hΦ => by
        rcases Submodule.mem_map.mp hΦ with ⟨Ψ, hΨ, rfl⟩
        exact Submodule.mem_map.mpr ⟨(genLieGenCovDeriv G μ) Ψ, hD μ Ψ hΨ,
          genLieGenCovDeriv_apply G μ Ψ⟩)
      (fun C D hC hD2 => by
        rcases Submodule.mem_map.mp hC with ⟨A', hA', rfl⟩
        rcases Submodule.mem_map.mp hD2 with ⟨B', hB', rfl⟩
        exact Submodule.mem_map.mpr ⟨⁅A', B'⁆, hB A' B' hA' hB',
          genLieGenBracket_apply G A' B'⟩)
      hx
  ext x
  refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
  rcases Submodule.mem_map.mp (hmem (x : genAmb G) x.property) with ⟨y, hy, hxy⟩
  have hxy' : x = y := Subtype.ext hxy.symm
  exact hxy' ▸ hy

/-! ### Part 3: Observable pairings, contractions, generation, and master comparator -/

theorem genObsTracePair_add_left (X1 X2 Y : genLieGen G) :
    genObsTracePair G (X1 + X2) Y
      = genObsTracePair G X1 Y + genObsTracePair G X2 Y := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_add, genObsTracePair_apply, genObsTracePair_apply,
    genObsTracePair_apply, Submodule.coe_add]
  exact genTracePair_add_left G (X1 : genAmb G) (X2 : genAmb G) (Y : genAmb G)

theorem genObsTracePair_smul_left (c : ℂ) (X Y : genLieGen G) :
    genObsTracePair G (c • X) Y = c • genObsTracePair G X Y := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_smul, genObsTracePair_apply, genObsTracePair_apply,
    Submodule.coe_smul]
  exact genTracePair_smul_left G c (X : genAmb G) (Y : genAmb G)

theorem genObsTracePair_symm (X Y : genLieGen G) :
    genObsTracePair G X Y = genObsTracePair G Y X := by
  refine Subtype.ext ?_
  rw [genObsTracePair_apply, genObsTracePair_apply]
  exact genTracePair_symm G (X : genAmb G) (Y : genAmb G)

theorem genObsTracePair_ad_invariant (A X Y : genLieGen G) :
    genObsTracePair G ⁅A, X⁆ Y + genObsTracePair G X ⁅A, Y⁆ = 0 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_add, genObsTracePair_apply, genObsTracePair_apply,
    genLieGenBracket_apply, genLieGenBracket_apply]
  exact genTracePair_ad_invariant G (A : genAmb G) (X : genAmb G) (Y : genAmb G)

theorem genObsInvContract_ad_invariant (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (A : genLieGen G) (Φ : Fin m → genLieGen G) :
    ∑ k : Fin m, (genObsInvContract G m T) (Function.update Φ k ⁅A, Φ k⁆) = 0 := by
  classical
  refine Subtype.ext ?_
  rw [genObs_coe_sum G Finset.univ
    (fun k => (genObsInvContract G m T) (Function.update Φ k ⁅A, Φ k⁆))]
  simp only [genObsInvContract_apply]
  have hu : ∀ k : Fin m, (fun j : Fin m =>
      ((Function.update Φ k ⁅A, Φ k⁆ j : genLieGen G) : genAmb G))
      = Function.update (fun j : Fin m => ((Φ j : genLieGen G) : genAmb G)) k
          ((⁅A, Φ k⁆ : genLieGen G) : genAmb G) := by
    intro k
    funext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  simp only [hu, genLieGenBracket_apply]
  exact genInvContract_ad_invariant G m T hT (A : genAmb G)
    (fun j : Fin m => ((Φ j : genLieGen G) : genAmb G))

theorem genObsConj_invContract_F (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (μ ν : Fin m → Fin 4) :
    genObsConj G ((genObsInvContract G m T) (fun k => genF0_carrier G (μ k) (ν k)))
      = (genObsInvContract G m T) (fun k => genF0_carrier G (μ k) (ν k)) := by
  refine Subtype.ext ?_
  show genConj G (((genObsInvContract G m T)
      (fun k => genF0_carrier G (μ k) (ν k))) : genPoly G)
    = ((genObsInvContract G m T) (fun k => genF0_carrier G (μ k) (ν k)))
  rw [genObsInvContract_apply]
  exact genConj_invContract_F G m T hT μ ν

theorem genObs_generated_by_inv_contract (S : Submodule ℂ (genObs G))
    (h1 : (1 : genObs G) ∈ S)
    (hTP : ∀ Φ Ψ : genLieGen G, genObsTracePair G Φ Ψ ∈ S)
    (hIC : ∀ (m : ℕ) (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
      (Φ : Fin m → genLieGen G), (genObsInvContract G m T) Φ ∈ S)
    (hmul : ∀ P Q : genObs G, P ∈ S → Q ∈ S → P * Q ∈ S) : S = ⊤ := by
  classical
  set Tsub : Submodule ℂ (genPoly G) := S.map ((genObs G).val.toLinearMap)
  have hgen : ∀ x ∈ genObsGen G, x ∈ Tsub := by
    rintro x (⟨m, T, Φ, rfl⟩ | ⟨Φ, Ψ, rfl⟩)
    · exact Submodule.mem_map.mpr ⟨(genObsInvContract G m T) Φ, hIC m T Φ, rfl⟩
    · exact Submodule.mem_map.mpr ⟨genObsTracePair G Φ Ψ, hTP Φ Ψ, rfl⟩
  have hone : (1 : genPoly G) ∈ Tsub :=
    Submodule.mem_map.mpr ⟨(1 : genObs G), h1, rfl⟩
  have hmulT : ∀ P Q, P ∈ Tsub → Q ∈ Tsub → P * Q ∈ Tsub := by
    intro P Q hP hQ
    rcases Submodule.mem_map.mp hP with ⟨p, hp, rfl⟩
    rcases Submodule.mem_map.mp hQ with ⟨q, hq, rfl⟩
    exact Submodule.mem_map.mpr ⟨p * q, hmul p q hp hq, rfl⟩
  refine Submodule.eq_top_iff'.mpr fun P => ?_
  have hPmem : (P : genPoly G) ∈ Algebra.adjoin ℂ (genObsGen G) := P.property
  have hPv : (P : genPoly G) ∈ Tsub := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Tsub) ?_ ?_ ?_ ?_ hPmem
    · exact hgen
    · intro r
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ hone
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro x y _ _ hx hy
      exact hmulT x y hx hy
  rcases Submodule.mem_map.mp hPv with ⟨p, hp, hpv⟩
  exact (Subtype.ext hpv) ▸ hp

theorem genF_and_trace_from_Lie :
    ∃ (d : ℕ) (B : Fin d → LieCarrier G),
      0 < d ∧
      (∀ i j : Fin d, lieInner G (B i) (B j) = if i = j then 1 else 0) ∧
      (∀ X : LieCarrier G, X = ∑ i : Fin d, (lieInner G X (B i) : ℝ) • B i) ∧
      (∀ (μ ν : Fin 4) (X : LieCarrier G),
        genLieGenComp G (genF0_carrier G μ ν) X
          = coordDeriv μ ((AcoordL G ν) X) - coordDeriv ν ((AcoordL G μ) X)
            + ∑ i : Fin d, ∑ j : Fin d,
              ((lieInner G X ⁅B i, B j⁆ : ℝ) : ℂ) •
                ((AcoordL G μ) (B i) * (AcoordL G ν) (B j))) ∧
      (∀ (μ : Fin 4) (Φ : genLieGen G) (X : LieCarrier G),
        genLieGenComp G ((genLieGenCovDeriv G μ) Φ) X
          = coordDeriv μ ((Φ : genAmb G) X)
            + ∑ i : Fin d, ∑ j : Fin d,
              ((lieInner G X ⁅B i, B j⁆ : ℝ) : ℂ) •
                ((AcoordL G μ) (B i) * (Φ : genAmb G) (B j))) ∧
      (∀ (Φ Ψ : genLieGen G) (X : LieCarrier G),
        genLieGenComp G (⁅Φ, Ψ⁆) X
          = ∑ i : Fin d, ∑ j : Fin d,
            ((lieInner G X ⁅B i, B j⁆ : ℝ) : ℂ) •
              ((Φ : genAmb G) (B i) * (Ψ : genAmb G) (B j))) ∧
      (∀ (Φ Ψ : genLieGen G),
        ((genObsTracePair G Φ Ψ) : genPoly G)
          = ∑ i : Fin d, ∑ j : Fin d,
            ((lieInner G (B i) (B j) : ℝ) : ℂ) •
              ((Φ : genAmb G) (B i) * (Ψ : genAmb G) (B j))) ∧
      (∀ (m : ℕ) (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
        (hT : ∀ (g : G) (v : Fin m → LieCarrier G),
          T (fun k => adjG g (v k)) = T v)
        (Φ : Fin m → genLieGen G),
        (((genObsInvContract G m T) Φ) : genPoly G)
          = ∑ idx : Fin m → Fin d,
            ((T fun k => B (idx k) : ℝ) : ℂ) •
              ∏ k : Fin m, (Φ k : genAmb G) (B (idx k))) := by
  refine ⟨genRank G, genE G, genRank_pos G, genInner_delta G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    have hexp : ∑ i : Fin (genRank G), lieInner G (genE G i) X • genE G i = X :=
      gen_expansion G X
    symm
    refine Eq.trans ?_ hexp
    exact Finset.sum_congr rfl fun i _ => by rw [lieInner_symm]
  · intro μ ν X
    show (genDeriv G μ (AcoordL G ν)) X - (genDeriv G ν (AcoordL G μ)) X
        + (genBrk G (AcoordL G μ) (AcoordL G ν)) X
      = coordDeriv μ ((AcoordL G ν) X) - coordDeriv ν ((AcoordL G μ) X)
        + ∑ i : Fin (genRank G), ∑ j : Fin (genRank G),
          ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
            ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j))
    rw [genDeriv_apply, genDeriv_apply, genBrk_apply]
  · intro μ Φ X
    show (genDeriv G μ (Φ : genAmb G)) X
        + (genBrk G (AcoordL G μ) (Φ : genAmb G)) X
      = coordDeriv μ ((Φ : genAmb G) X)
        + ∑ i : Fin (genRank G), ∑ j : Fin (genRank G),
          ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
            ((AcoordL G μ) (genE G i) * (Φ : genAmb G) (genE G j))
    rw [genDeriv_apply, genBrk_apply]
  · intro Φ Ψ X
    show (genBrk G (Φ : genAmb G) (Ψ : genAmb G)) X
      = ∑ i : Fin (genRank G), ∑ j : Fin (genRank G),
        ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
          ((Φ : genAmb G) (genE G i) * (Ψ : genAmb G) (genE G j))
    exact genBrk_apply G _ _ X
  · intro Φ Ψ
    show genTracePair G (Φ : genAmb G) (Ψ : genAmb G)
      = ∑ i : Fin (genRank G), ∑ j : Fin (genRank G),
        ((lieInner G (genE G i) (genE G j) : ℝ) : ℂ) •
          ((Φ : genAmb G) (genE G i) * (Ψ : genAmb G) (genE G j))
    rw [genTracePair]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [genInner_delta G, if_pos rfl]
      simp
    · intro j _ hj
      rw [genInner_delta G, if_neg (Ne.symm hj)]
      simp
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro m T hT Φ
    show genInvContract G m T (fun k => (Φ k : genAmb G))
      = ∑ idx : Fin m → Fin (genRank G),
        ((T fun k => genE G (idx k) : ℝ) : ℂ) •
          ∏ k : Fin m, (Φ k : genAmb G) (genE G (idx k))
    exact genInvContract_apply G m T _

/-! ### Part 4: Lorentz transforms on `genLieGen G` and `genObs G` -/

noncomputable def genLieGenTransform (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genLieGen G →ₗ[ℂ] genLieGen G :=
  LinearMap.codRestrict (genLieGen G)
    ((genTransformLieC G R).comp (genLieGen G).subtype)
    (fun Φ => genLieGen_transform_stable G R (Φ : genAmb G) Φ.property)

theorem genLieGenTransform_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ : genLieGen G) :
    ((genLieGenTransform G R Φ : genLieGen G) : genAmb G)
      = genTransformLie G R (Φ : genAmb G) := rfl

theorem genLieGenTransform_id :
    genLieGenTransform G (1 : Matrix (Fin 4) (Fin 4) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun Φ => Subtype.ext ?_
  show genTransformLie G (1 : Matrix (Fin 4) (Fin 4) ℝ) (Φ : genAmb G) = (Φ : genAmb G)
  rw [genTransformLie_id G, LinearMap.id_apply]

theorem genLieGenTransform_mul (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) :
    genLieGenTransform G (R1 * R2)
      = (genLieGenTransform G R1).comp (genLieGenTransform G R2) := by
  refine LinearMap.ext fun Φ => Subtype.ext ?_
  show genTransformLie G (R1 * R2) (Φ : genAmb G)
    = genTransformLie G R1 (genTransformLie G R2 (Φ : genAmb G))
  rw [genTransformLie_mul_matrices G R1 R2]
  rfl

theorem genLieGenTransform_F (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    genLieGenTransform G R (genF0_carrier G μ ν)
      = ∑ ρ : Fin 4, ∑ κ : Fin 4,
          ((R ρ μ * R κ ν : ℝ) : ℂ) • genF0_carrier G ρ κ := by
  refine Subtype.ext ?_
  rw [genLieGenTransform_apply]
  have hrhs : (((∑ ρ : Fin 4, ∑ κ : Fin 4,
      ((R ρ μ * R κ ν : ℝ) : ℂ) • genF0_carrier G ρ κ : genLieGen G) : genAmb G)
      = ∑ ρ : Fin 4, ∑ κ : Fin 4,
          ((R ρ μ * R κ ν : ℝ) : ℂ) • (genF0 G (AcoordL G) ρ κ : genAmb G)) := by
    rw [genLieGenCoeSum G Finset.univ (fun ρ : Fin 4 =>
      ∑ κ : Fin 4, ((R ρ μ * R κ ν : ℝ) : ℂ) • genF0_carrier G ρ κ)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [genLieGenCoeSum G Finset.univ
      (fun κ : Fin 4 => ((R ρ μ * R κ ν : ℝ) : ℂ) • genF0_carrier G ρ κ)]
    exact Finset.sum_congr rfl fun κ _ => by rw [Submodule.coe_smul]; rfl
  rw [hrhs]
  exact genTransformLie_F G R μ ν

theorem genLieGenTransform_covDeriv (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4)
    (Φ : genLieGen G) :
    genLieGenTransform G R ((genLieGenCovDeriv G μ) Φ)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) •
          (genLieGenCovDeriv G ρ) (genLieGenTransform G R Φ) := by
  have hrhs : (((∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) •
      (genLieGenCovDeriv G ρ) (genLieGenTransform G R Φ) : genLieGen G) : genAmb G)
      = ∑ ρ : Fin 4, ((R ρ μ : ℝ) : ℂ) •
          genCovC G ρ (genTransformLie G R (Φ : genAmb G))) := by
    rw [genLieGenCoeSum G Finset.univ (fun ρ : Fin 4 => ((R ρ μ : ℝ) : ℂ) •
      (genLieGenCovDeriv G ρ) (genLieGenTransform G R Φ))]
    exact Finset.sum_congr rfl fun ρ _ => by
      rw [Submodule.coe_smul, genLieGenCovDeriv_apply, genLieGenTransform_apply]
  refine Subtype.ext ?_
  rw [genLieGenTransform_apply, genLieGenCovDeriv_apply, hrhs]
  exact genTransformLie_covC G R μ (Φ : genAmb G)

theorem genLieGenTransform_brk (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ Ψ : genLieGen G) :
    genLieGenTransform G R ⁅Φ, Ψ⁆
      = ⁅genLieGenTransform G R Φ, genLieGenTransform G R Ψ⁆ := by
  refine Subtype.ext ?_
  rw [genLieGenBracket_apply, genLieGenTransform_apply, genLieGenTransform_apply,
    genLieGenTransform_apply, genLieGenBracket_apply]
  exact genTransformLie_brk G R (Φ : genAmb G) (Ψ : genAmb G)

theorem genObsTransform_id :
    genObsTransform G (1 : Matrix (Fin 4) (Fin 4) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [genObsTransform_apply, genTransformPoly_id]
  rfl

theorem genObsTransform_mul (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ) :
    genObsTransform G (R1 * R2)
      = (genObsTransform G R1).comp (genObsTransform G R2) := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [genObsTransform_apply, LinearMap.comp_apply, genObsTransform_apply,
    genObsTransform_apply]
  show genTransformPoly (R1 * R2) (P : genPoly G)
    = genTransformPoly R1 (genTransformPoly R2 (P : genPoly G))
  rw [genTransformPoly_mul_matrices, LinearMap.comp_apply]

theorem genObsTransform_one (R : Matrix (Fin 4) (Fin 4) ℝ) :
    genObsTransform G R 1 = 1 := by
  refine Subtype.ext ?_
  show genTransformPoly R ((1 : genObs G) : genPoly G) = ((1 : genObs G) : genPoly G)
  rw [Subalgebra.coe_one, genTransformPoly_one_poly]

theorem genObsTransform_prod (R : Matrix (Fin 4) (Fin 4) ℝ) (P Q : genObs G) :
    genObsTransform G R (P * Q) = genObsTransform G R P * genObsTransform G R Q := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, genObsTransform_apply, genObsTransform_apply,
    genObsTransform_apply, Subalgebra.coe_mul, genTransformPoly_prod]

theorem genObsTransform_dim (R : Matrix (Fin 4) (Fin 4) ℝ) (P : genObs G) :
    genClassicalDimObs G (genObsTransform G R P) ≤ genClassicalDimObs G P :=
  genTransformPoly_dim R (P : genPoly G)

theorem genObsTransform_trace_pair (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ Ψ : genLieGen G) :
    genObsTransform G R (genObsTracePair G Φ Ψ)
      = genObsTracePair G (genLieGenTransform G R Φ) (genLieGenTransform G R Ψ) := by
  refine Subtype.ext ?_
  rw [genObsTransform_apply, genObsTracePair_apply, genObsTracePair_apply,
    genLieGenTransform_apply, genLieGenTransform_apply]
  exact genTransformLie_trace_pair G R (Φ : genAmb G) (Ψ : genAmb G)

theorem genObsTransform_inv_contract (R : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) (Φ : Fin m → genLieGen G) :
    genObsTransform G R ((genObsInvContract G m T) Φ)
      = (genObsInvContract G m T) (fun k => genLieGenTransform G R (Φ k)) := by
  refine Subtype.ext ?_
  rw [genObsTransform_apply, genObsInvContract_apply, genObsInvContract_apply]
  exact (genTransformLie_invContract G R m T (fun k => ((Φ k : genLieGen G) : genAmb G))).trans
    (congrArg (genInvContract G m T)
      (funext fun k => genLieGenTransform_apply G R (Φ k)))

end RecordTransferLayer

/-! ### Coherence bridges: normed-parented Lie ring on the carrier -/

/-- The `Zero` projected from `instLieRingCarrier G` equals the ambient
`NormedAddCommGroup` zero on `LieCarrier G`. -/
theorem carrier_zero_eq (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] :
    (instLieRingCarrier G).toAddCommGroup.zero
      = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero := by
  have hza : (instLieRingCarrier G).toAddCommGroup.add
      (instLieRingCarrier G).toAddCommGroup.zero
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
    = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero :=
    (instLieRingCarrier G).toAddCommGroup.zero_add _
  have hz2 : (instNormedAddCommGroupCarrier G).toAddCommGroup.add
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
    = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero :=
    (instNormedAddCommGroupCarrier G).toAddCommGroup.add_zero _
  exact add_right_cancel_iff.mp (((carrier_add_agree _ _).symm.trans hza).trans hz2.symm)

/-- `LieRing (LieCarrier G)` re-parented on the ambient `NormedAddCommGroup`:
same bracket as `instLieRingCarrier G`, normed addition, so that every
`→ₗ[ℝ]` built on the normed spine typechecks against record field types. -/
noncomputable def lieRingCarrierN (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] : LieRing (LieCarrier G) where
  __ := (instNormedAddCommGroupCarrier G).toAddCommGroup
  bracket := fun X Y => ⁅X, Y⁆
  add_lie := fun x y z => by
    refine Eq.trans (congrArg (fun W => ⁅W, z⁆) (carrier_add_agree x y).symm) ?_
    refine Eq.trans ((instLieRingCarrier G).add_lie x y z) ?_
    exact carrier_add_agree ⁅x, z⁆ ⁅y, z⁆
  lie_add := fun x y z => by
    refine Eq.trans (congrArg (fun W => ⁅x, W⁆) (carrier_add_agree y z).symm) ?_
    refine Eq.trans ((instLieRingCarrier G).lie_add x y z) ?_
    exact carrier_add_agree ⁅x, y⁆ ⁅x, z⁆
  lie_self := fun x => by
    refine Eq.trans ((instLieRingCarrier G).lie_self x) ?_
    exact carrier_zero_eq G
  leibniz_lie := fun x y z => by
    refine Eq.trans ((instLieRingCarrier G).leibniz_lie x y z) ?_
    exact carrier_add_agree ⁅⁅x, y⁆, z⁆ ⁅y, ⁅x, z⁆⁆

/-- `LieAlgebra ℝ (LieCarrier G)` over the normed-parented ring: same bracket,
normed scalar multiplication and addition. -/
noncomputable def lieAlgebraCarrierN (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] : @LieAlgebra ℝ (LieCarrier G) Real.commRing (lieRingCarrierN G) :=
  @LieAlgebra.mk ℝ (LieCarrier G) Real.commRing (lieRingCarrierN G)
    (instNormedSpaceCarrier G).toModule
    (fun t x y => carrier_lie_smul_right t x y)

/-! ### Full Canonical `CurvaturePolynomialAlgebra G` Instance -/

set_option maxHeartbeats 1500000 in
/-- Canonical, `sorry`-free `CurvaturePolynomialAlgebra G` instance for an arbitrary
`[CompactSimpleLieGroup G]`, using the transform-invariant constant UV coefficient
`genUvCoeff G` and intrinsic minimal Killing-Casimir invariant `casimirAdjoint G`. -/
noncomputable instance generalCurvRecord (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : CurvaturePolynomialAlgebra G where
  Poly := genObs G
  commRing := inferInstance
  algebra := inferInstance
  nontrivial := ⟨⟨1, 0, genObs_nontrivial G⟩⟩
  conj := genObsConj G
  conj_involutive := genObsConj_involutive G
  conj_one := genObsConj_one G
  conj_add := genObsConj_add G
  conj_mul := genObsConj_mul G
  conj_smul := genObsConj_smul G
  polyFiltration := genObsFilt G
  polyFiltration_mono := genObsFilt_mono G
  classicalDim := genClassicalDimObs G
  dim_zero := genClassicalDimObs_zero G
  dim_one := genClassicalDimObs_one G
  dim_conj := genClassicalDimObs_conj G
  dim_smul := fun c P hc => genClassicalDimObs_smul G c hc P
  mem_polyFiltration_iff_dim_le := mem_genObsFilt_iff_dim_le G
  dim_add_le := genClassicalDimObs_add_le G
  dim_mul_le := genClassicalDimObs_mul_le G
  dim_mul := genClassicalDimObs_mul G
  Lie := LieCarrier G
  lieRingLie := lieRingCarrierN G
  lieAlgebraLie := lieAlgebraCarrierN G
  finDimLie := inferInstance
  topologicalSpaceLie := inferInstance
  t2SpaceLie := inferInstance
  topologicalAddGroupLie := inferInstance
  continuousSMulLie := inferInstance
  adjoint_action := adjG (G := G)
  adjoint_action_one := adjG_one
  adjoint_action_mul := adjG_mul
  adjoint_action_bracket := adjG_bracket
  lie_inner := lieInner G
  lie_inner_symm := inner_symm G
  lie_inner_pos := inner_pos G
  lie_inner_ad_inv := inner_ad_inv G
  su2_triple := su2_triple_exists_min G
  casimir_adjoint := casimirAdjoint G
  casimir_adjoint_pos := casimirAdjoint_ge_two G
  killing_casimir_identity := killing_casimir_identity_general
  exp := expG
  exp_zero := expG_zero
  exp_add_of_commute := expG_add_of_commute G
  exp_continuous := expG_continuous
  exp_local_homeomorph := exp_local_homeomorph G
  exp_one_param_bijection := expG_one_param_bijection
  exp_adjoint_conj := expG_adjoint_conj
  hasDerivAt_adjoint_exp := hasDerivAt_adjG_exp
  beta_b0 := betaB0 G
  beta_b0_eq := betaB0_eq G
  beta_b0_pos := betaB0_pos G
  CoordPoly := CoordPoly (genRank G)
  commRingCoord := inferInstance
  algebraCoord := inferInstance
  coordDeriv := fun ρ => coordDeriv (n := genRank G) ρ
  coordDeriv_comm := fun μ ν f => coordDeriv_comm (n := genRank G) μ ν f
  coordDeriv_leibniz := fun μ f g => coordDeriv_leibniz (n := genRank G) μ f g
  A_coord := AcoordL G
  coord_jet_universal := coord_jet_universal_obs G
  CoordPoly_generated := coordPoly_generated_obs G
  poly_to_coord := (genObs G).val
  poly_to_coord_injective := fun a b h => Subtype.ext h
  poly_to_coord_algebraMap := fun c => by simp
  LiePoly := genLieGen G
  addCommGroupLie := inferInstance
  moduleLie := inferInstance
  bracketLiePoly := inferInstance
  lie_comp := (genLieComp G).comp (Submodule.subtype (genLieGen G))
  lie_comp_injective := fun A B hAB => Subtype.ext hAB
  gauge_action := fun _ => LinearMap.id
  gauge_action_one := fun X => rfl
  gauge_action_mul := fun g h X => rfl
  lieFiltration := genLieFilt G
  lieFiltration_mono := genLieFilt_mono G
  classicalDimLie := fun A => genDim G (A : genAmb G)
  dimLie_zero := genDim_zero G
  classicalDimLie_smul := fun c A hc => genDim_smul G c hc (A : genAmb G)
  classicalDimLie_add_le := fun A B =>
    genDim_add_le G (A : genAmb G) (B : genAmb G)
  mem_lieFiltration_iff_dim_le := mem_genLieFilt_iff_dim_le G
  classicalDimLie_bracket_le := genClassicalDimLie_bracket_le G
  F := genF0_carrier G
  F_antisymm := genF0_carrier_antisymm_eq G
  F_dim := genDim_F G
  F_nonzero := genF0_carrier_ne_zero G
  F_comp := fun μ ν => genLieGenComp G (genF0_carrier G μ ν)
  F_comp_def := fun μ ν X => rfl
  F_comp_antisymm := genF0_carrier_antisymm G
  F_comp_injective := genF0_carrier_comp_injective G
  covDeriv := genLieGenCovDeriv G
  covDeriv_dim_le := genClassicalDimLie_covDeriv_le G
  covDeriv_dim := fun μ X hX hcv =>
    genClassicalDimLie_covDeriv G μ X (fun hz => hcv (Subtype.ext hz))
  covDeriv_gauge_equivariant := fun g μ X => rfl
  covDeriv_lie_leibniz := genLieGenCovDeriv_leibniz G
  bianchi_identity_comp := genLieGenCovDeriv_bianchi_comp G
  bianchi_identity := genLieGenCovDeriv_bianchi G
  ricci_commutator := genLieGenCovDeriv_ricci G
  LiePoly_generated := genLieGen_generated G
  trace_pair := genObsTracePair G
  trace_pair_add_left := genObsTracePair_add_left G
  trace_pair_smul_left := genObsTracePair_smul_left G
  trace_pair_symm := genObsTracePair_symm G
  trace_pair_gauge_invariant := fun g X Y => rfl
  trace_pair_ad_invariant := genObsTracePair_ad_invariant G
  inv_contract := genObsInvContract G
  inv_contract_gauge_invariant := fun m T hT g Φ => rfl
  inv_contract_ad_invariant := genObsInvContract_ad_invariant G
  F_and_trace_from_Lie := genF_and_trace_from_Lie G
  trace_pair_dim_le := fun X Y =>
    genTracePair_dim_le G (X : genAmb G) (Y : genAmb G)
  trace_pair_F_dim := genTracePair_F_dim G
  inv_contract_dim_le := fun m T hT Φ =>
    genInvContract_dim_le G m T (fun k => (Φ k : genAmb G))
  inv_contract_F_dim := fun m T hT μ ν hne hnez =>
    genInvContract_F_dim G m T μ ν (fun hc => hnez
      (Subtype.ext (by
        show genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k))
          = ((0 : genObs G) : genPoly G)
        rw [hc, Subalgebra.coe_zero])))
  Poly_generated_by_inv_contract := fun S h1 hTP hIC hmul =>
    genObs_generated_by_inv_contract G S h1 hTP hIC hmul
  transformLie := genLieGenTransform G
  transformLie_id := genLieGenTransform_id G
  transformLie_mul := fun R1 R2 _ _ => genLieGenTransform_mul G R1 R2
  transformLie_F := fun R μ ν _ => genLieGenTransform_F G R μ ν
  transformLie_covDeriv := fun R μ Φ _ => genLieGenTransform_covDeriv G R μ Φ
  transformLie_bracket := genLieGenTransform_brk G
  transform := genObsTransform G
  transform_id := genObsTransform_id G
  transform_mul := fun R1 R2 _ _ => genObsTransform_mul G R1 R2
  transform_one := genObsTransform_one G
  transform_prod := genObsTransform_prod G
  transform_trace_pair := genObsTransform_trace_pair G
  transform_inv_contract := genObsTransform_inv_contract G
  transform_dim := genObsTransform_dim G
  conj_inv_contract_F := genObsConj_invContract_F G
  tr_F_sq := genTrFSq G
  tr_F_sq_nonzero := genTrFSq_ne_zero G
  tr_F_sq_dim := genTrFSq_dim G
  tr_F_sq_self_conj := genTrFSq_self_conj G
  tr_F_sq_def := genTrFSq_def G
  stress_energy := genStressEnergy G
  stress_energy_symm := genStressEnergy_symm G
  stress_energy_dim := genStressEnergy_dim G
  stress_energy_00_nonzero := genStressEnergy_00_nonzero G
  stress_energy_self_conj := genStressEnergy_self_conj G
  stress_energy_def := genStressEnergy_def G
  dim_gauge := Module.finrank ℝ (LieCarrier G)
  uv_two_point_coeff := genUvCoeffH G
  uv_two_point_coeff_pos := fun P hP => genUvCoeffH_pos G P hP
  uv_two_point_tr_F_sq_eq := genUvCoeffH_tr_F_sq_eq G
  anomalous_exponent := genAnomalousExponent G
  anomalous_tr_F_sq := genAnomalous_tr_F_sq G
  anomalous_stress_energy := genAnomalous_stress_energy G
  ope_coeff := genOpeCoeff G
  ope_coeff_scaling := genOpeCoeff_scaling G

end  -- noncomputable section

end Judge.DeepMindGeneralCurv

#print axioms Judge.DeepMindGeneralCurv.generalCurvRecord
#print axioms Judge.DeepMindGeneralCurv.genF_and_trace_from_Lie
#print axioms Judge.DeepMindGeneralCurv.genLieGenTransform_F
#print axioms Judge.DeepMindGeneralCurv.genObsTransform_trace_pair
