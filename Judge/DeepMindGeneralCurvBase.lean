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

/-!
# General Compact Simple Lie Group Classical Layer, Part 1: Base, Coordinate, Ambient, and LieGen Layers

This file constructs the Lie-theoretic bridge, coordinate differential polynomial algebra,
ambient polynomial Lie algebra, covariant derivatives, curvature, gauge action, trace pairing,
higher Ad(G)-invariant multilinear contractions, and generated differential Lie subalgebra
for an arbitrary `[CompactSimpleLieGroup G]`, with zero `sorry` and only standard axioms.
-/

namespace Judge.DeepMindGeneralCurvBase

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieConsequences
  Judge.DeepMindLieTopology Judge.DeepMindLieAdCont Judge.DeepMindLieHaar
  Judge.DeepMindLieBracket Judge.DeepMindLieKilling Judge.DeepMindLieTriple
  Judge.DeepMindCurvCoord
open scoped InnerProductSpace Real Topology Matrix BigOperators

set_option maxHeartbeats 2000000

noncomputable section

/-! ### 1. Lie-Theoretic Bridge for General `[CompactSimpleLieGroup G]` -/

section LieBridge

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

theorem adjoint_one (X : LieCarrier G) : adjG (G := G) (1 : G) X = X := by
  rw [adjG_one, LinearMap.id_apply]

theorem adjoint_mul (g h : G) (X : LieCarrier G) :
    adjG (G := G) (g * h) X = adjG g (adjG h X) :=
  adjG_mul g h X

theorem adjoint_bracket (g : G) (X Y : LieCarrier G) :
    adjG (G := G) g ⁅X, Y⁆ = ⁅adjG g X, adjG g Y⁆ :=
  adjG_bracket g X Y

theorem inner_symm (X Y : LieCarrier G) : lieInner G X Y = lieInner G Y X :=
  lieInner_symm X Y

theorem inner_pos (X : LieCarrier G) (hX : X ≠ 0) : 0 < lieInner G X X :=
  lieInner_pos X hX

theorem inner_ad_inv (g : G) (X Y : LieCarrier G) :
    lieInner G (adjG g X) (adjG g Y) = lieInner G X Y :=
  lieInner_ad_inv g X Y

theorem exp_local_homeomorph :
    ∃ (U : Set (LieCarrier G)) (V : Set G),
      IsOpen U ∧ (0 : LieCarrier G) ∈ U ∧ IsOpen V ∧ (1 : G) ∈ V ∧
      Set.BijOn expG U V ∧ ContinuousOn expG U ∧
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set (LieCarrier G)⦄, IsOpen O → x ∈ O →
        expG '' (U ∩ O) ∈ nhds (expG x) := by
  obtain ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, _, _, _, hOpenMap⟩ :=
    expG_local_homeo (G := G)
  exact ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, expG_continuous.continuousOn, hOpenMap⟩

/-- `avONB G i` viewed as a plain element of `LieCarrier G`. -/
def avCarrierE (i : Fin (Module.finrank ℝ (LieIP G))) : LieCarrier G :=
  (avONB G i : LieCarrier G)

theorem expG_add_of_commute (X Y : LieCarrier G) (hcomm : ⁅X, Y⁆ = 0) :
    expG (X + Y) = expG X * expG Y := by
  have hYX : ⁅Y, X⁆ = 0 := by
    have hsk : ⁅Y, X⁆ = -⁅X, Y⁆ := lie_skew_carrier Y X
    rw [hsk, hcomm, neg_zero]
  have hcomm_exp : ∀ s t : ℝ, expG (s • X) * expG (t • Y) = expG (t • Y) * expG (s • X) := by
    intro s t
    have hadj : adjG (expG (t • Y)) (s • X) = s • X := by
      rw [map_smul, adjG_exp_smul_eq Y X hYX t]
    have hconj := expG_adjoint_conj (expG (t • Y)) (s • X)
    rw [hadj] at hconj
    calc expG (s • X) * expG (t • Y)
        = (expG (t • Y) * expG (s • X) * (expG (t • Y))⁻¹) * expG (t • Y) := by
            rw [← hconj]
      _ = expG (t • Y) * expG (s • X) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
  let γ : Multiplicative ℝ →* G :=
    { toFun := fun a => expG ((Multiplicative.toAdd a) • X) * expG ((Multiplicative.toAdd a) • Y)
      map_one' := by simp [zero_smul, expG_zero]
      map_mul' := fun a b => by
        simp only [toAdd_mul, expG_add]
        calc (expG (Multiplicative.toAdd a • X) * expG (Multiplicative.toAdd b • X)) *
              (expG (Multiplicative.toAdd a • Y) * expG (Multiplicative.toAdd b • Y))
            = expG (Multiplicative.toAdd a • X) *
                (expG (Multiplicative.toAdd b • X) * expG (Multiplicative.toAdd a • Y)) *
                expG (Multiplicative.toAdd b • Y) := by simp only [mul_assoc]
          _ = expG (Multiplicative.toAdd a • X) *
                (expG (Multiplicative.toAdd a • Y) * expG (Multiplicative.toAdd b • X)) *
                expG (Multiplicative.toAdd b • Y) := by
                  rw [hcomm_exp (Multiplicative.toAdd b) (Multiplicative.toAdd a)]
          _ = (expG (Multiplicative.toAdd a • X) * expG (Multiplicative.toAdd a • Y)) *
                (expG (Multiplicative.toAdd b • X) * expG (Multiplicative.toAdd b • Y)) := by
                  simp only [mul_assoc] }
  have hγ_cont : Continuous γ := by
    have hc1 : Continuous (fun a : Multiplicative ℝ => expG ((Multiplicative.toAdd a) • X)) :=
      expG_continuous.comp (continuous_toAdd.smul continuous_const)
    have hc2 : Continuous (fun a : Multiplicative ℝ => expG ((Multiplicative.toAdd a) • Y)) :=
      expG_continuous.comp (continuous_toAdd.smul continuous_const)
    exact hc1.mul hc2
  obtain ⟨Z, hZ, -⟩ := expG_one_param_bijection γ hγ_cont
  have hZ_eq : ∀ t : ℝ, expG (t • Z) = expG (t • X) * expG (t • Y) := fun t => by
    have h1 := hZ t
    dsimp [γ] at h1
    simpa [toAdd_ofAdd] using h1.symm
  have hbr_eq : ∀ W : LieCarrier G, ⁅Z, W⁆ = ⁅X + Y, W⁆ := by
    intro W
    have hLHS : HasDerivAt (fun t : ℝ => adjG (expG (t • Z)) W) ⁅Z, W⁆ 0 :=
      hasDerivAt_adjG_exp Z W
    have hcurve : (fun t : ℝ => adjG (expG (t • Z)) W) =
        fun t : ℝ => ∑ i : Fin (Module.finrank ℝ (LieIP G)),
          avFormL (G := G) (avONB G i : LieCarrier G) (adjG (expG (t • Y)) W) •
            adjG (expG (t • X)) (avONB G i : LieCarrier G) := by
      funext t
      have hexp := (avONB_expansion (G := G) (adjG (expG (t • Y)) W)).symm
      rw [hZ_eq t, adjG_mul]
      conv_lhs => rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, avFormL_apply]
    have hterm : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
        HasDerivAt (fun t : ℝ =>
          avFormL (G := G) (avCarrierE G i) (adjG (expG (t • Y)) W) •
            adjG (expG (t • X)) (avCarrierE G i))
          (avForm (G := G) (avCarrierE G i) ⁅Y, W⁆ • avCarrierE G i +
            avForm (G := G) (avCarrierE G i) W • ⁅X, avCarrierE G i⁆) 0 := by
      intro i
      have hc : HasDerivAt (fun t : ℝ => avFormL (G := G) (avONB G i : LieCarrier G) (adjG (expG (t • Y)) W))
          (avFormL (G := G) (avONB G i : LieCarrier G) ⁅Y, W⁆) 0 :=
        hasDerivAt_clm_comp_const (avFormL (G := G) (avONB G i : LieCarrier G)) (hasDerivAt_adjG_exp Y W)
      have hv : HasDerivAt (fun t : ℝ => adjG (expG (t • X)) (avONB G i : LieCarrier G))
          ⁅X, (avONB G i : LieCarrier G)⁆ 0 :=
        hasDerivAt_adjG_exp X (avONB G i : LieCarrier G)
      have hsm := hc.smul hv
      simp only [zero_smul, expG_zero, adjG_one, LinearMap.id_apply, avFormL_apply] at hsm
      rw [add_comm] at hsm
      exact hsm
    have hsumDeriv : ∀ s : Finset (Fin (Module.finrank ℝ (LieIP G))),
        HasDerivAt (fun t : ℝ => ∑ i ∈ s,
          avFormL (G := G) (avCarrierE G i) (adjG (expG (t • Y)) W) •
            adjG (expG (t • X)) (avCarrierE G i))
          (∑ i ∈ s,
            (avForm (G := G) (avCarrierE G i) ⁅Y, W⁆ • avCarrierE G i +
              avForm (G := G) (avCarrierE G i) W • ⁅X, avCarrierE G i⁆)) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const (0 : ℝ) (0 : LieCarrier G)
      | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hterm a).add ih
    have hRHS : HasDerivAt (fun t : ℝ => adjG (expG (t • Z)) W)
        (∑ i : Fin (Module.finrank ℝ (LieIP G)),
          (avForm (G := G) (avCarrierE G i) ⁅Y, W⁆ • avCarrierE G i +
            avForm (G := G) (avCarrierE G i) W • ⁅X, avCarrierE G i⁆)) 0 := by
      rw [hcurve]
      exact hsumDeriv Finset.univ
    have huniq := hLHS.unique hRHS
    rw [Finset.sum_add_distrib] at huniq
    have hYsum : (∑ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) (avCarrierE G i) ⁅Y, W⁆ • avCarrierE G i) = ⁅Y, W⁆ :=
      avONB_expansion (G := G) ⁅Y, W⁆
    have hXsum : (∑ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) (avCarrierE G i) W • ⁅X, avCarrierE G i⁆) = ⁅X, W⁆ := by
      have hsumLie : ∀ s : Finset (Fin (Module.finrank ℝ (LieIP G))),
          (∑ i ∈ s, avForm (G := G) (avCarrierE G i) W • ⁅X, avCarrierE G i⁆)
            = ⁅X, ∑ i ∈ s, avForm (G := G) (avCarrierE G i) W • avCarrierE G i⁆ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [lie_zero_carrier]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add9, carrier_lie_smul_right, ih]
      rw [hsumLie Finset.univ]
      exact congrArg (fun Y : LieCarrier G => ⁅X, Y⁆) (avONB_expansion (G := G) W)
    rw [hYsum, hXsum, add_comm, ← add_lie9] at huniq
    exact huniq
  have hdiff : ∀ W : LieCarrier G, ⁅Z - (X + Y), W⁆ = 0 := fun W => by
    have key : ⁅X + Y + -(X + Y), W⁆ = ⁅(0 : LieCarrier G), W⁆ :=
      congrArg (fun U : LieCarrier G => ⁅U, W⁆) (add_neg_cancel (X + Y))
    rw [add_lie9, zero_lie_carrier] at key
    have hneg : ⁅-(X + Y), W⁆ = -⁅X + Y, W⁆ := eq_neg_of_add_eq_zero_right key
    rw [sub_eq_add_neg, add_lie9, hneg, hbr_eq W, add_neg_cancel]
  have hZeq : Z = X + Y := sub_eq_zero.mp (eq_zero_of_forall_bracket_zero hdiff)
  have h1 := hZ_eq 1
  rw [one_smul, one_smul, one_smul, hZeq] at h1
  exact h1

end LieBridge

/-! ### 2. Inner-Product Type Synonym & Orthonormal Basis for `lieInner G` -/

section LieONBSection

/-- Type synonym for `LieCarrier G` equipped with the normalized inner product
`lieInner G`, avoiding instance clashes on `LieCarrier G`. -/
def LieInnerSpace (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] : Type :=
  LieCarrier G

noncomputable instance instAddCommGroupLieInnerSpace
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    AddCommGroup (LieInnerSpace G) :=
  inferInstanceAs (AddCommGroup (LieCarrier G))

noncomputable instance instModuleLieInnerSpace
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    Module ℝ (LieInnerSpace G) :=
  inferInstanceAs (Module ℝ (LieCarrier G))

noncomputable instance instFiniteDimensionalLieInnerSpace
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    FiniteDimensional ℝ (LieInnerSpace G) :=
  inferInstanceAs (FiniteDimensional ℝ (LieCarrier G))

theorem lieInner_zero_left {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Y : LieCarrier G) : lieInner G 0 Y = 0 := by
  simp

theorem lieInner_nonneg {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (X : LieCarrier G) : 0 ≤ lieInner G X X := by
  by_cases hX : X = 0
  · subst hX; rw [lieInner_zero_left]
  · exact (lieInner_pos X hX).le

noncomputable def lieInnerCore (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    InnerProductSpace.Core ℝ (LieInnerSpace G) where
  inner X Y := lieInner G X Y
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    exact lieInner_symm Y X
  re_inner_nonneg X := by
    show 0 ≤ RCLike.re (lieInner G X X)
    simp only [RCLike.re_to_real]
    exact lieInner_nonneg X
  add_left X Y Z := by simp
  smul_left X Y r := by simp
  definite X h := by
    by_contra hX
    exact absurd h (ne_of_gt (lieInner_pos X hX))

noncomputable instance instNormedAddCommGroupLieInnerSpace
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    NormedAddCommGroup (LieInnerSpace G) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (LieInnerSpace G) _ _ _ (lieInnerCore G)

noncomputable instance instInnerProductSpaceLieInnerSpace
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    InnerProductSpace ℝ (LieInnerSpace G) :=
  InnerProductSpace.ofCore (lieInnerCore G).toCore

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

theorem lieInner_inner_eq (X Y : LieInnerSpace G) : ⟪X, Y⟫_ℝ = lieInner G X Y := rfl

noncomputable def genRank : ℕ := Module.finrank ℝ (LieInnerSpace G)

theorem genRank_eq : genRank G = Module.finrank ℝ (LieCarrier G) := rfl

theorem genRank_pos : 0 < genRank G := by
  rw [genRank_eq]
  exact lt_trans zero_lt_one (finrank_lie_gt_one (G := G))

noncomputable def lieONB : OrthonormalBasis (Fin (genRank G)) ℝ (LieInnerSpace G) :=
  stdOrthonormalBasis ℝ (LieInnerSpace G)

noncomputable def genE (i : Fin (genRank G)) : LieCarrier G :=
  lieONB G i

noncomputable def genBasis : Module.Basis (Fin (genRank G)) ℝ (LieCarrier G) :=
  (lieONB G).toBasis

theorem genBasis_apply (i : Fin (genRank G)) : genBasis G i = genE G i := by
  rfl

theorem genONB_orthonormal : Orthonormal ℝ (fun i : Fin (genRank G) => (lieONB G i : LieInnerSpace G)) :=
  (lieONB G).orthonormal

theorem genInner_delta (i j : Fin (genRank G)) :
    lieInner G (genE G i) (genE G j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (genONB_orthonormal G) i j

theorem gen_expansion (X : LieCarrier G) :
    ∑ i : Fin (genRank G), lieInner G (genE G i) X • genE G i = X := by
  simpa [lieInner_inner_eq, genE] using (lieONB G).sum_repr' (X : LieInnerSpace G)

theorem gen_expansion' (X : LieCarrier G) :
    X = ∑ i : Fin (genRank G), lieInner G X (genE G i) • genE G i := by
  symm
  refine Eq.trans ?_ (gen_expansion G X)
  exact Finset.sum_congr rfl fun i _ => by rw [lieInner_symm]

theorem genInner_parseval (u v : LieCarrier G) :
    lieInner G u v = ∑ b : Fin (genRank G), lieInner G u (genE G b) * lieInner G (genE G b) v := by
  have hexp := gen_expansion G v
  calc lieInner G u v
      = lieInner G u (∑ b, lieInner G (genE G b) v • genE G b) := by rw [hexp]
    _ = ∑ b, lieInner G u (lieInner G (genE G b) v • genE G b) := by rw [map_sum]
    _ = ∑ b, lieInner G (genE G b) v * lieInner G u (genE G b) :=
          Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
    _ = ∑ b, lieInner G u (genE G b) * lieInner G (genE G b) v :=
          Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem genInner_parseval' (u v : LieCarrier G) :
    ∑ b : Fin (genRank G), lieInner G (genE G b) u * lieInner G (genE G b) v = lieInner G u v := by
  calc ∑ b, lieInner G (genE G b) u * lieInner G (genE G b) v
      = ∑ b, lieInner G u (genE G b) * lieInner G (genE G b) v :=
          Finset.sum_congr rfl fun b _ => by rw [lieInner_symm]
    _ = lieInner G u v := (genInner_parseval G u v).symm

theorem genInner_invariance (C X Y : LieCarrier G) :
    lieInner G ⁅C, X⁆ Y + lieInner G X ⁅C, Y⁆ = 0 := by
  have hC : (0 : ℝ) < (casimirAdjoint G : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (casimirAdjoint_ge_two G))
  have hsk := killingForm_skew_ad C X Y
  simp only [lieInner_apply]
  have h1 : (casimirAdjoint G : ℝ)⁻¹ * (-killingForm ⁅C, X⁆ Y) +
      (casimirAdjoint G : ℝ)⁻¹ * (-killingForm X ⁅C, Y⁆) =
      (casimirAdjoint G : ℝ)⁻¹ * (-(killingForm ⁅C, X⁆ Y + killingForm X ⁅C, Y⁆)) := by ring
  rw [h1, hsk, neg_zero, mul_zero]

theorem genInner_bracket_invariance (A B C : LieCarrier G) :
    lieInner G ⁅A, B⁆ C = lieInner G A ⁅B, C⁆ := by
  have h1 := genInner_invariance G B A C
  have h2 : ⁅B, A⁆ = -⁅A, B⁆ := lie_skew_carrier B A
  rw [h2, map_neg, LinearMap.neg_apply] at h1
  linarith

theorem gen_bracket_antisymm (X Y : LieCarrier G) : ⁅X, Y⁆ = -⁅Y, X⁆ :=
  lie_skew_carrier X Y

theorem genE_ne_zero (i : Fin (genRank G)) : genE G i ≠ 0 := by
  intro h
  have h1 := genInner_delta G i i
  rw [if_pos rfl, h, lieInner_zero_left] at h1
  norm_num at h1

theorem genBasis_repr_genE (k a : Fin (genRank G)) :
    (genBasis G).repr (genE G k) a = if a = k then 1 else 0 := by
  rw [← genBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem genBasis_repr_eq_inner (X : LieCarrier G) (i : Fin (genRank G)) :
    (genBasis G).repr X i = lieInner G (genE G i) X := by
  have hexp : ∑ j : Fin (genRank G), lieInner G (genE G j) X • genBasis G j = X := by
    simp_rw [genBasis_apply]
    exact gen_expansion G X
  nth_rw 1 [← hexp]
  rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp [Finset.sum_ite_eq']

end LieONBSection

/-! ### 3. Coordinate Polynomial Layer for `LieCarrier G` -/

section CoordinateLayer

open BigOperators MvPolynomial List

def flattenIdx {m : ℕ} (α : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun ν => List.replicate (α ν) ν

theorem count_flatMap_replicate {m : ℕ} (l : List (Fin m)) (α : Fin m → ℕ) (μ : Fin m) :
    (l.flatMap fun ν => List.replicate (α ν) ν).count μ
      = (l.map (fun ν => if ν = μ then α μ else 0)).sum := by
  induction l with
  | nil => simp
  | cons ν t ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]
    by_cases h : ν = μ
    · subst h; simp
    · simp [List.count_replicate, h]

theorem count_flattenIdx {m : ℕ} (α : Fin m → ℕ) (μ : Fin m) :
    (flattenIdx α).count μ = α μ := by
  rw [flattenIdx, count_flatMap_replicate, ← Fin.sum_univ_def,
    Finset.sum_eq_single μ (fun ν _ hν => if_neg hν) (fun hc => absurd (Finset.mem_univ μ) hc),
    if_pos rfl]

theorem flattenIdx_countFun_perm {m : ℕ} (l : List (Fin m)) :
    flattenIdx (fun μ => l.count μ) ~ l :=
  List.perm_iff_count.mpr fun μ => count_flattenIdx (fun μ => l.count μ) μ

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

noncomputable def AcoordFun (μ : Fin 4) (X : LieCarrier G) : CoordPoly (genRank G) :=
  ∑ a, (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (μ, a, 0)

theorem AcoordFun_add (μ : Fin 4) (X Y : LieCarrier G) :
    AcoordFun G μ (X + Y) = AcoordFun G μ X + AcoordFun G μ Y := by
  simp only [AcoordFun, map_add, Finsupp.add_apply, Complex.ofReal_add,
    add_smul, Finset.sum_add_distrib]

theorem AcoordFun_smul (μ : Fin 4) (r : ℝ) (X : LieCarrier G) :
    AcoordFun G μ (r • X) = (r : ℂ) • AcoordFun G μ X := by
  simp only [AcoordFun, map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    smul_smul, Finset.smul_sum]

noncomputable def AcoordL (μ : Fin 4) : LieCarrier G →ₗ[ℝ] CoordPoly (genRank G) where
  toFun := AcoordFun G μ
  map_add' := AcoordFun_add G μ
  map_smul' := AcoordFun_smul G μ

theorem AcoordL_apply (μ : Fin 4) (X : LieCarrier G) :
    AcoordL G μ X = ∑ a, (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (μ, a, 0) := rfl

theorem AcoordL_genE (μ : Fin 4) (k : Fin (genRank G)) :
    AcoordL G μ (genE G k) = MvPolynomial.X (μ, k, 0) := by
  rw [AcoordL_apply]
  rw [Finset.sum_eq_single k]
  · rw [genBasis_repr_genE, if_pos rfl, Complex.ofReal_one, one_smul]
  · intro a _ ha
    rw [genBasis_repr_genE, if_neg ha, Complex.ofReal_zero, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem coordDeriv_X {n : ℕ} (μ : Fin 4) (w : Jet n) :
    coordDeriv μ (MvPolynomial.X w) = MvPolynomial.X (raiseVar μ w) := by
  show coordDerivD μ (MvPolynomial.X w) = _
  rw [coordDerivD_X]
  rfl

theorem coordDeriv_jet {n : ℕ} (μ : Fin 4) (ν : Fin 4) (a : Fin n) (α : Fin 4 → ℕ) :
    coordDeriv μ (MvPolynomial.X (ν, a, α)) = MvPolynomial.X (ν, a, shiftJet μ α) := by
  rw [coordDeriv_X]

theorem foldr_coordDeriv_X {n : ℕ} (l : List (Fin 4)) (ν : Fin 4) (a : Fin n)
    (α : Fin 4 → ℕ) :
    l.foldr (fun ρ (P : CoordPoly n) => coordDeriv ρ P) (MvPolynomial.X (ν, a, α))
      = MvPolynomial.X (ν, a, fun ρ => l.count ρ + α ρ) := by
  induction l with
  | nil =>
    refine congrArg (fun β : Fin 4 → ℕ => MvPolynomial.X (ν, a, β)) ?_
    funext ρ
    simp
  | cons ρ t ih =>
    rw [List.foldr_cons, ih, coordDeriv_jet]
    refine congrArg (fun β : Fin 4 → ℕ => MvPolynomial.X (ν, a, β)) ?_
    funext σ
    by_cases hσ : σ = ρ
    · subst hσ; simp [shiftJet, List.count_cons_self]; omega
    · simp only [shiftJet, Function.update_apply, if_neg hσ,
        List.count_cons_of_ne (Ne.symm hσ)]

theorem foldr_coordDeriv_Acoord (l : List (Fin 4)) (ν : Fin 4) (X : LieCarrier G) :
    l.foldr (fun ρ (P : CoordPoly (genRank G)) => coordDeriv ρ P) (AcoordL G ν X)
      = ∑ a, (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (ν, a, fun ρ => l.count ρ) := by
  induction l with
  | nil =>
    rw [AcoordL_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg
      (fun β : Fin 4 → ℕ => (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (ν, a, β)) ?_
    funext ρ
    rfl
  | cons ρ t ih =>
    rw [List.foldr_cons, ih, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, coordDeriv_jet]
    refine congrArg (fun β : Fin 4 → ℕ =>
      (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (ν, a, β)) ?_
    funext σ
    by_cases hσ : σ = ρ
    · subst hσ; simp [shiftJet, List.count_cons_self]
    · simp only [shiftJet, Function.update_apply, if_neg hσ,
        List.count_cons_of_ne (Ne.symm hσ)]

noncomputable def jetEval (jet : List (Fin 4) → Fin 4 → (LieCarrier G →ₗ[ℝ] ℂ))
    (w : Jet (genRank G)) : ℂ :=
  jet (flattenIdx w.2.2) w.1 (genBasis G w.2.1)

theorem coord_jet_universal (jet : List (Fin 4) → Fin 4 → (LieCarrier G →ₗ[ℝ] ℂ))
    (hsymm : ∀ (α β : List (Fin 4)), α.Perm β → jet α = jet β) :
    ∃ ev : CoordPoly (genRank G) →+* ℂ,
      (∀ c : ℂ, ev (algebraMap ℂ _ c) = c) ∧
      (∀ (α : List (Fin 4)) (ν : Fin 4) (X : LieCarrier G),
        ev (α.foldr (fun ρ (P : CoordPoly (genRank G)) => coordDeriv ρ P) (AcoordL G ν X))
          = jet α ν X) := by
  refine ⟨MvPolynomial.eval (jetEval G jet), fun c => by
    show MvPolynomial.eval (jetEval G jet) (MvPolynomial.C c) = c
    exact MvPolynomial.eval_C (f := jetEval G jet) c, ?_⟩
  intro α ν X
  rw [foldr_coordDeriv_Acoord]
  rw [_root_.map_sum (MvPolynomial.eval (jetEval G jet))
      (fun a => (((genBasis G).repr X a : ℝ) : ℂ) • MvPolynomial.X (ν, a, fun ρ => α.count ρ))
      Finset.univ]
  simp only [MvPolynomial.smul_eq_C_mul, _root_.map_mul,
    MvPolynomial.eval_C (f := jetEval G jet), MvPolynomial.eval_X (f := jetEval G jet)]
  have hsmul : ∀ a : Fin (genRank G),
      (((genBasis G).repr X a : ℝ) : ℂ) * jetEval G jet (ν, a, fun ρ => α.count ρ)
        = jet (flattenIdx (fun ρ => α.count ρ)) ν
            (((genBasis G).repr X a : ℝ) • genBasis G a) := by
    intro a
    rw [show jetEval G jet (ν, a, fun ρ => α.count ρ)
        = jet (flattenIdx (fun ρ => α.count ρ)) ν (genBasis G a) from rfl,
      _root_.map_smul (jet (flattenIdx (fun ρ => α.count ρ)) ν), Complex.real_smul]
  rw [Finset.sum_congr rfl fun a _ => hsmul a]
  calc ∑ a, jet (flattenIdx (fun ρ => α.count ρ)) ν
          (((genBasis G).repr X a : ℝ) • genBasis G a)
      = jet (flattenIdx (fun ρ => α.count ρ)) ν
          (∑ a', (((genBasis G).repr X a' : ℝ)) • genBasis G a') :=
        (_root_.map_sum (jet (flattenIdx (fun ρ => α.count ρ)) ν)
          (fun a => ((genBasis G).repr X a : ℝ) • genBasis G a) Finset.univ).symm
    _ = jet (flattenIdx (fun ρ => α.count ρ)) ν X := by rw [Module.Basis.sum_repr]
    _ = jet α ν X := congrArg (fun f => f ν X) (hsymm _ _ (flattenIdx_countFun_perm α))

theorem coordPoly_generated (S : Subalgebra ℂ (CoordPoly (genRank G)))
    (hA : ∀ (μ : Fin 4) (X : LieCarrier G), AcoordL G μ X ∈ S)
    (hD : ∀ (μ : Fin 4) (f : CoordPoly (genRank G)), f ∈ S → coordDeriv μ f ∈ S) :
    S = ⊤ := by
  refine le_antisymm le_top ?_
  have hX : ∀ w : Jet (genRank G), MvPolynomial.X w ∈ S := by
    rintro ⟨ν, a, α⟩
    have h0 : MvPolynomial.X (ν, a, 0) ∈ S := by
      have hAa := hA ν (genBasis G a)
      have heq : AcoordL G ν (genBasis G a) = MvPolynomial.X (ν, a, 0) := by
        rw [AcoordL_apply, Module.Basis.repr_self, Finset.sum_eq_single a
          (fun b' _ hb' => by simp [hb'])
          (fun hc => absurd (Finset.mem_univ a) hc)]
        simp
      rw [← heq]; exact hAa
    have hfold : ∀ l : List (Fin 4),
        l.foldr (fun ρ (P : CoordPoly (genRank G)) => coordDeriv ρ P)
          (MvPolynomial.X (ν, a, 0)) ∈ S := by
      intro l
      induction l with
      | nil => simpa using h0
      | cons ρ t ih => rw [List.foldr_cons]; exact hD ρ _ ih
    have hrun : MvPolynomial.X (ν, a, α)
        = (flattenIdx α).foldr (fun ρ (P : CoordPoly (genRank G)) => coordDeriv ρ P)
            (MvPolynomial.X (ν, a, 0)) := by
      rw [foldr_coordDeriv_X]
      refine congrArg (fun β : Fin 4 → ℕ => MvPolynomial.X (ν, a, β)) ?_
      funext ρ
      rw [count_flattenIdx]
      simp
    rw [hrun]; exact hfold (flattenIdx α)
  calc (⊤ : Subalgebra ℂ (CoordPoly (genRank G)))
      = Algebra.adjoin ℂ (Set.range (MvPolynomial.X (σ := Jet (genRank G)))) :=
        (MvPolynomial.adjoin_range_X (R := ℂ)).symm
    _ ≤ S := by
        refine Algebra.adjoin_le ?_
        rintro x ⟨w, rfl⟩
        exact hX w

end CoordinateLayer

/-! ### 4. Ambient Polynomial Lie Algebra Layer -/

section LiePolyLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

abbrev genAmb := LieCarrier G →ₗ[ℝ] CoordPoly (genRank G)

theorem genAmb_expansion (Φ : genAmb G) (X : LieCarrier G) :
    Φ X = ∑ i, ((lieInner G (genE G i) X : ℝ) : ℂ) • Φ (genE G i) := by
  have hexp : ∑ i, lieInner G (genE G i) X • genE G i = X := gen_expansion G X
  calc Φ X
      = Φ (∑ i, lieInner G (genE G i) X • genE G i) := by rw [hexp]
    _ = ∑ i, Φ (lieInner G (genE G i) X • genE G i) := by rw [map_sum]
    _ = ∑ i, ((lieInner G (genE G i) X : ℝ) : ℂ) • Φ (genE G i) := by
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

def genCoef (W : LieCarrier G) : LieCarrier G →ₗ[ℝ] ℂ where
  toFun X := ((lieInner G X W : ℝ) : ℂ)
  map_add' X Y := by rw [map_add, LinearMap.add_apply, Complex.ofReal_add]
  map_smul' r X := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rfl

theorem genCoef_apply (W X : LieCarrier G) :
    genCoef G W X = ((lieInner G X W : ℝ) : ℂ) := rfl

def genBrkTerm (W : LieCarrier G) (s : CoordPoly (genRank G)) : genAmb G :=
  LinearMap.smulRight (genCoef G W) s

theorem genBrkTerm_apply (W : LieCarrier G) (s : CoordPoly (genRank G)) (X : LieCarrier G) :
    (genBrkTerm G W s) X = ((lieInner G X W : ℝ) : ℂ) • s := rfl

theorem genBrkTerm_add (W : LieCarrier G) (s t : CoordPoly (genRank G)) :
    genBrkTerm G W (s + t) = genBrkTerm G W s + genBrkTerm G W t := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.add_apply, genBrkTerm_apply, genBrkTerm_apply, genBrkTerm_apply, smul_add]

theorem genBrkTerm_smul (W : LieCarrier G) (c : ℂ) (s : CoordPoly (genRank G)) :
    genBrkTerm G W (c • s) = c • genBrkTerm G W s := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.smul_apply, genBrkTerm_apply, genBrkTerm_apply, smul_comm]

def genBrk (Φ Ψ : genAmb G) : genAmb G :=
  ∑ i, ∑ j, genBrkTerm G ⁅genE G i, genE G j⁆ (Φ (genE G i) * Ψ (genE G j))

theorem genBrk_apply (Φ Ψ : genAmb G) (X : LieCarrier G) :
    (genBrk G Φ Ψ) X = ∑ i, ∑ j, ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
      (Φ (genE G i) * Ψ (genE G j)) := by
  rw [genBrk]
  simp only [LinearMap.coe_sum, Finset.sum_apply, genBrkTerm_apply]

theorem genBrk_add_left (Φ₁ Φ₂ Ψ : genAmb G) :
    genBrk G (Φ₁ + Φ₂) Ψ = genBrk G Φ₁ Ψ + genBrk G Φ₂ Ψ := by
  refine LinearMap.ext fun X => ?_
  rw [genBrk_apply, LinearMap.add_apply, genBrk_apply, genBrk_apply]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [LinearMap.add_apply, add_mul, smul_add]))]
  simp only [Finset.sum_add_distrib]

theorem genBrk_smul_left (c : ℂ) (Φ Ψ : genAmb G) :
    genBrk G (c • Φ) Ψ = c • genBrk G Φ Ψ := by
  refine LinearMap.ext fun X => ?_
  rw [genBrk_apply, LinearMap.smul_apply, genBrk_apply]
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by
      rw [LinearMap.smul_apply, smul_mul_assoc c (Φ (genE G i)) (Ψ (genE G j)),
        smul_comm (lieInner G X ⁅genE G i, genE G j⁆ : ℂ) c]

theorem sum2_swap {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → M) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, F j i := by
  calc ∑ i, ∑ j, F i j
      = ∑ p : Fin n × Fin n, F p.1 p.2 := (Fintype.sum_prod_type' _).symm
    _ = ∑ p : Fin n × Fin n, F p.2 p.1 :=
        Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun _ => rfl
    _ = ∑ i, ∑ j, F j i := Fintype.sum_prod_type' (fun i j => F j i)

theorem poly_mul_smul {n : ℕ} (p s : CoordPoly n) (c : ℂ) :
    p * (c • s) = c • (p * s) := by
  rw [mul_comm p (c • s), smul_mul_assoc c s p, mul_comm s p]

/-- Ambient-form Leibniz identity for the carrier bracket. -/
theorem leibniz_lie_carrier (X Y Z : LieCarrier G) :
    ⁅X, ⁅Y, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ + ⁅Y, ⁅X, Z⁆⁆ := by
  have h := (instLieRingCarrier G).leibniz_lie X Y Z
  have h2 : (instLieRingCarrier G).toAddCommGroup.add ⁅⁅X, Y⁆, Z⁆ ⁅Y, ⁅X, Z⁆⁆
      = ⁅⁅X, Y⁆, Z⁆ + ⁅Y, ⁅X, Z⁆⁆ := carrier_add_agree _ _
  exact h.trans h2

theorem genInner_braid (X : LieCarrier G) (a k l : Fin (genRank G)) :
    lieInner G X ⁅genE G a, ⁅genE G k, genE G l⁆⁆
      + lieInner G X ⁅genE G l, ⁅genE G a, genE G k⁆⁆
      = lieInner G X ⁅genE G k, ⁅genE G a, genE G l⁆⁆ := by
  have h1 : ⁅genE G a, ⁅genE G k, genE G l⁆⁆
      = ⁅⁅genE G a, genE G k⁆, genE G l⁆ + ⁅genE G k, ⁅genE G a, genE G l⁆⁆ :=
    leibniz_lie_carrier G (genE G a) (genE G k) (genE G l)
  have h2 : ⁅⁅genE G a, genE G k⁆, genE G l⁆ = -⁅genE G l, ⁅genE G a, genE G k⁆⁆ :=
    gen_bracket_antisymm G _ _
  rw [h1, h2, map_add, map_neg]
  abel
theorem genBrk_coeff (X : LieCarrier G) (a k l : Fin (genRank G)) :
    (∑ b, lieInner G X ⁅genE G a, genE G b⁆ * lieInner G (genE G b) ⁅genE G k, genE G l⁆)
      = lieInner G X ⁅genE G a, ⁅genE G k, genE G l⁆⁆ := by
  have hcoef : ∀ b, lieInner G X ⁅genE G a, genE G b⁆ = lieInner G (genE G b) ⁅X, genE G a⁆ := by
    intro b
    calc lieInner G X ⁅genE G a, genE G b⁆
        = lieInner G ⁅X, genE G a⁆ (genE G b) := (genInner_bracket_invariance G X (genE G a) (genE G b)).symm
      _ = lieInner G (genE G b) ⁅X, genE G a⁆ := lieInner_symm _ _
  rw [Finset.sum_congr rfl (fun b _ => by rw [hcoef b]),
    genInner_parseval' G ⁅X, genE G a⁆ ⁅genE G k, genE G l⁆,
    genInner_bracket_invariance G X (genE G a) ⁅genE G k, genE G l⁆]

theorem genBrk_coeff2 (X : LieCarrier G) (b k l : Fin (genRank G)) :
    (∑ a, lieInner G X ⁅genE G a, genE G b⁆ * lieInner G (genE G a) ⁅genE G k, genE G l⁆)
      = -lieInner G X ⁅genE G b, ⁅genE G k, genE G l⁆⁆ := by
  have hcoef : ∀ a, lieInner G X ⁅genE G a, genE G b⁆ = lieInner G (genE G a) ⁅genE G b, X⁆ := by
    intro a
    calc lieInner G X ⁅genE G a, genE G b⁆
        = lieInner G ⁅genE G a, genE G b⁆ X := lieInner_symm X _
      _ = lieInner G (genE G a) ⁅genE G b, X⁆ := genInner_bracket_invariance G (genE G a) (genE G b) X
  rw [Finset.sum_congr rfl (fun a _ => by rw [hcoef a]),
    genInner_parseval' G ⁅genE G b, X⁆ ⁅genE G k, genE G l⁆,
    genInner_bracket_invariance G (genE G b) X ⁅genE G k, genE G l⁆,
    lieInner_symm (genE G b) ⁅X, ⁅genE G k, genE G l⁆⁆,
    genInner_bracket_invariance G X ⁅genE G k, genE G l⁆ (genE G b),
    gen_bracket_antisymm G ⁅genE G k, genE G l⁆ (genE G b), map_neg]

theorem genBrk_antisymm (Φ Ψ : genAmb G) : genBrk G Φ Ψ = -genBrk G Ψ Φ := by
  refine LinearMap.ext fun X => ?_
  have hterm : ∀ (i j : Fin (genRank G)),
      -(((lieInner G X ⁅genE G j, genE G i⁆ : ℝ) : ℂ) • (Ψ (genE G j) * Φ (genE G i)))
      = ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) • (Φ (genE G i) * Ψ (genE G j)) := by
    intro i j
    rw [gen_bracket_antisymm G (genE G j) (genE G i), map_neg, Complex.ofReal_neg,
      ← neg_smul, neg_neg, mul_comm (Ψ (genE G j)) (Φ (genE G i))]
  rw [genBrk_apply, LinearMap.neg_apply, genBrk_apply]
  rw [sum2_swap (fun i j => ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
    (Ψ (genE G i) * Φ (genE G j)))]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hterm i j).symm

theorem genBrk_nf1 (Φ₁ Φ₂ Φ₃ : genAmb G) (X : LieCarrier G) :
    (genBrk G Φ₁ (genBrk G Φ₂ Φ₃)) X
      = ∑ a, ∑ k, ∑ l, ((lieInner G X ⁅genE G a, ⁅genE G k, genE G l⁆⁆ : ℝ) : ℂ) •
          (Φ₁ (genE G a) * (Φ₂ (genE G k) * Φ₃ (genE G l))) := by
  have push : ∀ (a b : Fin (genRank G)),
      ((lieInner G X ⁅genE G a, genE G b⁆ : ℝ) : ℂ) •
        (Φ₁ (genE G a) * ∑ k, ∑ l,
          ((lieInner G (genE G b) ⁅genE G k, genE G l⁆ : ℝ) : ℂ) •
            (Φ₂ (genE G k) * Φ₃ (genE G l)))
      = ∑ k, ∑ l, ((lieInner G X ⁅genE G a, genE G b⁆ *
          lieInner G (genE G b) ⁅genE G k, genE G l⁆ : ℝ) : ℂ) •
          (Φ₁ (genE G a) * (Φ₂ (genE G k) * Φ₃ (genE G l))) := by
    intro a b
    simp only [Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [poly_mul_smul, smul_smul, ← Complex.ofReal_mul]
  simp only [genBrk_apply]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => push a b]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun _k _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, genBrk_coeff G X a k l]

theorem genBrk_nf2 (Φ₁ Φ₂ Φ₃ : genAmb G) (X : LieCarrier G) :
    (genBrk G (genBrk G Φ₁ Φ₂) Φ₃) X
      = ∑ a, ∑ k, ∑ l, ((-lieInner G X ⁅genE G l, ⁅genE G a, genE G k⁆⁆ : ℝ) : ℂ) •
          (Φ₁ (genE G a) * (Φ₂ (genE G k) * Φ₃ (genE G l))) := by
  have push : ∀ (i j : Fin (genRank G)),
      ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
        ((∑ p, ∑ q, ((lieInner G (genE G i) ⁅genE G p, genE G q⁆ : ℝ) : ℂ) •
            (Φ₁ (genE G p) * Φ₂ (genE G q))) * Φ₃ (genE G j))
      = ∑ p, ∑ q, ((lieInner G X ⁅genE G i, genE G j⁆ *
          lieInner G (genE G i) ⁅genE G p, genE G q⁆ : ℝ) : ℂ) •
          (Φ₁ (genE G p) * (Φ₂ (genE G q) * Φ₃ (genE G j))) := by
    intro i j
    simp only [Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [smul_mul_assoc, mul_assoc, smul_smul, ← Complex.ofReal_mul]
  simp only [genBrk_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => push i j]
  rw [Finset.sum_comm,
    Finset.sum_congr rfl fun _j _ => Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _p _ => Finset.sum_comm,
    Finset.sum_comm,
    Finset.sum_congr rfl fun _p _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, genBrk_coeff2 G X j p q]

theorem genBrk_nf3 (Φ₁ Φ₂ Φ₃ : genAmb G) (X : LieCarrier G) :
    (genBrk G Φ₂ (genBrk G Φ₁ Φ₃)) X
      = ∑ a, ∑ k, ∑ l, ((lieInner G X ⁅genE G k, ⁅genE G a, genE G l⁆⁆ : ℝ) : ℂ) •
          (Φ₁ (genE G a) * (Φ₂ (genE G k) * Φ₃ (genE G l))) := by
  have push : ∀ (i j : Fin (genRank G)),
      ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
        (Φ₂ (genE G i) * ∑ p, ∑ l,
          ((lieInner G (genE G j) ⁅genE G p, genE G l⁆ : ℝ) : ℂ) •
            (Φ₁ (genE G p) * Φ₃ (genE G l)))
      = ∑ p, ∑ l, ((lieInner G X ⁅genE G i, genE G j⁆ *
          lieInner G (genE G j) ⁅genE G p, genE G l⁆ : ℝ) : ℂ) •
          (Φ₂ (genE G i) * (Φ₁ (genE G p) * Φ₃ (genE G l))) := by
    intro i j
    simp only [Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => by
      rw [poly_mul_smul, smul_smul, ← Complex.ofReal_mul]
  simp only [genBrk_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => push i j]
  rw [Finset.sum_comm,
    Finset.sum_congr rfl fun _j _ => Finset.sum_comm,
    Finset.sum_comm,
    Finset.sum_congr rfl fun _p _ => Finset.sum_comm,
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun _i _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, genBrk_coeff G X i p l,
    ← mul_assoc (Φ₂ (genE G i)) (Φ₁ (genE G p)) (Φ₃ (genE G l)),
    mul_comm (Φ₂ (genE G i)) (Φ₁ (genE G p)),
    mul_assoc (Φ₁ (genE G p)) (Φ₂ (genE G i)) (Φ₃ (genE G l))]

theorem genBrk_jacobi (Φ₁ Φ₂ Φ₃ : genAmb G) :
    genBrk G Φ₁ (genBrk G Φ₂ Φ₃)
      = genBrk G (genBrk G Φ₁ Φ₂) Φ₃ + genBrk G Φ₂ (genBrk G Φ₁ Φ₃) := by
  refine LinearMap.ext fun X => ?_
  rw [genBrk_nf1, LinearMap.add_apply, genBrk_nf2, genBrk_nf3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [← add_smul, ← Complex.ofReal_add]
  have hb : (lieInner G X ⁅genE G a, ⁅genE G k, genE G l⁆⁆ : ℝ)
      = -lieInner G X ⁅genE G l, ⁅genE G a, genE G k⁆⁆
        + lieInner G X ⁅genE G k, ⁅genE G a, genE G l⁆⁆ := by
    linear_combination genInner_braid G X a k l
  rw [hb]

theorem genBrk_add_right (Φ Ψ₁ Ψ₂ : genAmb G) :
    genBrk G Φ (Ψ₁ + Ψ₂) = genBrk G Φ Ψ₁ + genBrk G Φ Ψ₂ := by
  refine LinearMap.ext fun X => ?_
  rw [genBrk_apply, LinearMap.add_apply, genBrk_apply, genBrk_apply]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [LinearMap.add_apply, mul_add, smul_add]))]
  simp only [Finset.sum_add_distrib]

theorem genBrk_smul_right (Φ : genAmb G) (c : ℂ) (Ψ : genAmb G) :
    genBrk G Φ (c • Ψ) = c • genBrk G Φ Ψ := by
  refine LinearMap.ext fun X => ?_
  rw [genBrk_apply, LinearMap.smul_apply, genBrk_apply]
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [LinearMap.smul_apply, poly_mul_smul, smul_comm]

theorem genBrk_neg_right (Φ Ψ : genAmb G) :
    genBrk G Φ (-Ψ) = -genBrk G Φ Ψ := by
  refine LinearMap.ext fun X => ?_
  simp only [genBrk_apply, LinearMap.neg_apply, mul_neg, smul_neg,
    ← Finset.sum_neg_distrib]

theorem genBrk_neg_left (Φ Ψ : genAmb G) :
    genBrk G (-Φ) Ψ = -genBrk G Φ Ψ := by
  refine LinearMap.ext fun X => ?_
  simp only [genBrk_apply, LinearMap.neg_apply, neg_mul, smul_neg,
    ← Finset.sum_neg_distrib]

theorem genBrk_sub_left (Φ Ψ Ξ : genAmb G) :
    genBrk G (Φ - Ψ) Ξ = genBrk G Φ Ξ - genBrk G Ψ Ξ := by
  refine LinearMap.ext fun X => ?_
  simp only [genBrk_apply, LinearMap.sub_apply, sub_mul, smul_sub,
    Finset.sum_sub_distrib]

theorem genBrk_sub_right (Φ Ψ Ξ : genAmb G) :
    genBrk G Ξ (Φ - Ψ) = genBrk G Ξ Φ - genBrk G Ξ Ψ := by
  refine LinearMap.ext fun X => ?_
  simp only [genBrk_apply, LinearMap.sub_apply, mul_sub, smul_sub,
    Finset.sum_sub_distrib]

theorem genBrk_self (Φ : genAmb G) : genBrk G Φ Φ = 0 := by
  refine LinearMap.ext fun X => ?_
  have h := genBrk_antisymm G Φ Φ
  have hX : (genBrk G Φ Φ) X = -((genBrk G Φ Φ) X) := by
    have hX' : (genBrk G Φ Φ) X = (-genBrk G Φ Φ) X :=
      congrArg (fun W : genAmb G => W X) h
    rwa [LinearMap.neg_apply] at hX'
  have h2 : (genBrk G Φ Φ) X + (genBrk G Φ Φ) X = 0 := by
    have h2' : (genBrk G Φ Φ) X + (genBrk G Φ Φ) X
        = (genBrk G Φ Φ) X + -(genBrk G Φ Φ) X :=
      congrArg (fun W : CoordPoly (genRank G) => (genBrk G Φ Φ) X + W) hX
    rwa [add_neg_cancel] at h2'
  have h3 : ((1 : ℂ) + 1) • (genBrk G Φ Φ) X = 0 := by
    rw [add_smul, one_smul]
    exact h2
  refine (smul_eq_zero.mp h3).resolve_left ?_
  norm_num

theorem genBrk_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → genAmb G)
    (Ψ : genAmb G) :
    genBrk G (∑ k ∈ s, F k) Ψ = ∑ k ∈ s, genBrk G (F k) Ψ := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine LinearMap.ext fun X => ?_
    rw [genBrk_apply]
    simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, genBrk_add_left, ih]

end LiePolyLayer

/-! ### 5. Dynamics Layer: Derivation, Covariant Derivative, Curvature -/

section DynLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

def genDeriv (μ : Fin 4) : genAmb G →ₗ[ℝ] genAmb G :=
  LinearMap.llcomp ℝ (LieCarrier G) (CoordPoly (genRank G)) (CoordPoly (genRank G))
    (LinearMap.restrictScalars ℝ (coordDeriv μ))

theorem genDeriv_apply (μ : Fin 4) (Φ : genAmb G) (X : LieCarrier G) :
    (genDeriv G μ Φ) X = coordDeriv μ (Φ X) := rfl

theorem genDeriv_comm (μ ν : Fin 4) (Φ : genAmb G) :
    genDeriv G μ (genDeriv G ν Φ) = genDeriv G ν (genDeriv G μ Φ) := by
  refine LinearMap.ext fun X => ?_
  show coordDeriv μ (coordDeriv ν (Φ X)) = coordDeriv ν (coordDeriv μ (Φ X))
  exact coordDeriv_comm μ ν _

theorem genDeriv_brk (μ : Fin 4) (Φ Ψ : genAmb G) :
    genDeriv G μ (genBrk G Φ Ψ)
      = genBrk G (genDeriv G μ Φ) Ψ + genBrk G Φ (genDeriv G μ Ψ) := by
  refine LinearMap.ext fun X => ?_
  rw [genDeriv_apply, genBrk_apply, LinearMap.add_apply, genBrk_apply, genBrk_apply]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, coordDeriv_leibniz, smul_add, genDeriv_apply]
  rfl

def genAd (A : genAmb G) : genAmb G →ₗ[ℝ] genAmb G where
  toFun Φ := genBrk G A Φ
  map_add' Φ₁ Φ₂ := genBrk_add_right G A Φ₁ Φ₂
  map_smul' c Φ := genBrk_smul_right G A c Φ

theorem genAd_apply (A Φ : genAmb G) : (genAd G A) Φ = genBrk G A Φ := rfl

theorem genBrk_jacobi_cyc (X Y Z : genAmb G) :
    genBrk G X (genBrk G Y Z) + genBrk G Y (genBrk G Z X)
      + genBrk G Z (genBrk G X Y) = 0 := by
  have h1 := genBrk_jacobi G X Y Z
  have h2 : genBrk G Y (genBrk G X Z) = -genBrk G Y (genBrk G Z X) := by
    have hax := genBrk_antisymm G X Z
    rw [hax, genBrk_neg_right]
  have h3 : genBrk G (genBrk G X Y) Z = -genBrk G Z (genBrk G X Y) :=
    genBrk_antisymm G _ _
  rw [h1, h2, h3]
  abel

def genCov (A : Fin 4 → genAmb G) (μ : Fin 4) : genAmb G →ₗ[ℝ] genAmb G :=
  genDeriv G μ + genAd G (A μ)

theorem genCov_apply (A : Fin 4 → genAmb G) (μ : Fin 4) (Φ : genAmb G) :
    (genCov G A μ) Φ = genDeriv G μ Φ + genBrk G (A μ) Φ := rfl

def genF0 (A : Fin 4 → genAmb G) (μ ν : Fin 4) : genAmb G :=
  genDeriv G μ (A ν) - genDeriv G ν (A μ) + genBrk G (A μ) (A ν)

theorem genRicci (A : Fin 4 → genAmb G) (μ ν : Fin 4) (Φ : genAmb G) :
    genCov G A μ (genCov G A ν Φ) - genCov G A ν (genCov G A μ Φ)
      = genBrk G (genF0 G A μ ν) Φ := by
  have hF : genBrk G (genF0 G A μ ν) Φ
      = genBrk G (genDeriv G μ (A ν)) Φ - genBrk G (genDeriv G ν (A μ)) Φ
        + genBrk G (genBrk G (A μ) (A ν)) Φ := by
    rw [genF0, genBrk_add_left, genBrk_sub_left]
  have h1 : genCov G A μ (genCov G A ν Φ)
      = genDeriv G μ (genDeriv G ν Φ) + genDeriv G μ (genBrk G (A ν) Φ)
        + genBrk G (A μ) (genDeriv G ν Φ) + genBrk G (A μ) (genBrk G (A ν) Φ) := by
    rw [genCov_apply, genCov_apply, map_add, genBrk_add_right]
    abel
  have h2 : genCov G A ν (genCov G A μ Φ)
      = genDeriv G ν (genDeriv G μ Φ) + genDeriv G ν (genBrk G (A μ) Φ)
        + genBrk G (A ν) (genDeriv G μ Φ) + genBrk G (A ν) (genBrk G (A μ) Φ) := by
    rw [genCov_apply, genCov_apply, map_add, genBrk_add_right]
    abel
  rw [h1, h2, hF, genDeriv_comm G μ ν Φ, genDeriv_brk G μ (A ν) Φ,
    genDeriv_brk G ν (A μ) Φ, genBrk_jacobi G (A μ) (A ν) Φ]
  abel

theorem genBianchi (A : Fin 4 → genAmb G) (μ ν ρ : Fin 4) :
    genCov G A μ (genF0 G A ν ρ) + genCov G A ν (genF0 G A ρ μ)
      + genCov G A ρ (genF0 G A μ ν) = 0 := by
  have e1 : genDeriv G μ (genF0 G A ν ρ)
      = genDeriv G μ (genDeriv G ν (A ρ)) - genDeriv G μ (genDeriv G ρ (A ν))
        + genBrk G (genDeriv G μ (A ν)) (A ρ) + genBrk G (A ν) (genDeriv G μ (A ρ)) := by
    rw [genF0, map_add, map_sub, genDeriv_brk]
    abel
  have e2 : genDeriv G ν (genF0 G A ρ μ)
      = genDeriv G ν (genDeriv G ρ (A μ)) - genDeriv G ν (genDeriv G μ (A ρ))
        + genBrk G (genDeriv G ν (A ρ)) (A μ) + genBrk G (A ρ) (genDeriv G ν (A μ)) := by
    rw [genF0, map_add, map_sub, genDeriv_brk]
    abel
  have e3 : genDeriv G ρ (genF0 G A μ ν)
      = genDeriv G ρ (genDeriv G μ (A ν)) - genDeriv G ρ (genDeriv G ν (A μ))
        + genBrk G (genDeriv G ρ (A μ)) (A ν) + genBrk G (A μ) (genDeriv G ρ (A ν)) := by
    rw [genF0, map_add, map_sub, genDeriv_brk]
    abel
  have f1 : genBrk G (A μ) (genF0 G A ν ρ)
      = genBrk G (A μ) (genDeriv G ν (A ρ)) - genBrk G (A μ) (genDeriv G ρ (A ν))
        + genBrk G (A μ) (genBrk G (A ν) (A ρ)) := by
    rw [genF0, genBrk_add_right, genBrk_sub_right]
  have f2 : genBrk G (A ν) (genF0 G A ρ μ)
      = genBrk G (A ν) (genDeriv G ρ (A μ)) - genBrk G (A ν) (genDeriv G μ (A ρ))
        + genBrk G (A ν) (genBrk G (A ρ) (A μ)) := by
    rw [genF0, genBrk_add_right, genBrk_sub_right]
  have f3 : genBrk G (A ρ) (genF0 G A μ ν)
      = genBrk G (A ρ) (genDeriv G μ (A ν)) - genBrk G (A ρ) (genDeriv G ν (A μ))
        + genBrk G (A ρ) (genBrk G (A μ) (A ν)) := by
    rw [genF0, genBrk_add_right, genBrk_sub_right]
  rw [genCov_apply, genCov_apply, genCov_apply, e1, e2, e3, f1, f2, f3,
    genDeriv_comm G ν μ (A ρ), genDeriv_comm G ρ ν (A μ), genDeriv_comm G μ ρ (A ν)]
  rw [genBrk_antisymm G (A μ) (genDeriv G ν (A ρ)),
    genBrk_antisymm G (A ν) (genDeriv G ρ (A μ)),
    genBrk_antisymm G (A ρ) (genDeriv G μ (A ν))]
  have hJ := genBrk_jacobi_cyc G (A μ) (A ν) (A ρ)
  abel_nf at hJ ⊢
  exact hJ

theorem genF0_diag_zero (μ : Fin 4) : genF0 G (AcoordL G) μ μ = 0 := by
  refine LinearMap.ext fun X => ?_
  rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply,
    genBrk_self G, LinearMap.zero_apply, sub_self, zero_add]

theorem genF0_antisymm (μ ν : Fin 4) :
    genF0 G (AcoordL G) μ ν = - genF0 G (AcoordL G) ν μ := by
  rw [genF0, genF0, genBrk_antisymm]
  abel

end DynLayer

/-! ### 6. Dimension Layer -/

section DimLayer

open BigOperators MvPolynomial

theorem coeff_sum' (n : ℕ) (γ : Jet n →₀ ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → CoordPoly n) :
    MvPolynomial.coeff γ (∑ i ∈ s, f i) = ∑ i ∈ s, MvPolynomial.coeff γ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MvPolynomial.coeff_add, ih]

theorem classicalDim_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CoordPoly n) :
    classicalDim n (∑ i ∈ s, f i) ≤ s.sup (fun i => classicalDim n (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using classicalDim_zero n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (classicalDim_add_le n _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun k => classicalDim n (f k)) (Finset.mem_insert_self i s)
    · refine le_trans ih (Finset.sup_le fun j hj => ?_)
      exact Finset.le_sup (f := fun k => classicalDim n (f k)) (Finset.mem_insert_of_mem hj)

theorem classicalDim_X (n : ℕ) (w : Jet n) :
    classicalDim n (MvPolynomial.X w) = wtVar w := by
  have hX : MvPolynomial.X w = MvPolynomial.monomial (Finsupp.single w 1) (1 : ℂ) := rfl
  rw [hX, classicalDim_monomial n (by norm_num), wtE_single, one_mul]

theorem classicalDim_coordDeriv_le (n : ℕ) (μ : Fin 4) (p : CoordPoly n) :
    classicalDim n (coordDeriv μ p) ≤ classicalDim n p + 1 := by
  classical
  refine Finset.sup_le fun γ hγ => ?_
  have hne : MvPolynomial.coeff γ (coordDerivD μ p) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hγ
  have h2 : p = ∑ s ∈ p.support, MvPolynomial.monomial s (MvPolynomial.coeff s p) :=
    MvPolynomial.as_sum p
  have h1 : coordDerivD μ (∑ s ∈ p.support,
      MvPolynomial.monomial s (MvPolynomial.coeff s p))
      = ∑ s ∈ p.support, coordDerivD μ (MvPolynomial.monomial s (MvPolynomial.coeff s p)) :=
    map_sum (coordDerivD μ).toLinearMap
      (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s p)) p.support
  rw [h2, h1, coeff_sum' n γ] at hne
  have hex : ∃ s ∈ p.support,
      MvPolynomial.coeff γ (coordDerivD μ (MvPolynomial.monomial s (MvPolynomial.coeff s p))) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (Finset.sum_eq_zero fun s hs => hall s hs)
  obtain ⟨s, hs, hcs⟩ := hex
  rw [coordDerivD_monomial, MvPolynomial.coeff_smul, smul_eq_mul] at hcs
  have hcp : MvPolynomial.coeff s p ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hcs
    simp at hcs
  obtain ⟨z, hz, hEq⟩ : ∃ z ∈ s.support, raisedIdx μ s z = γ := by
    by_contra hall2
    push_neg at hall2
    have hz0 : MvPolynomial.coeff γ (∑ z ∈ s.support, (s z : ℂ) •
        MvPolynomial.monomial (raisedIdx μ s z) (1 : ℂ)) = 0 := by
      rw [coeff_sum' n γ]
      exact Finset.sum_eq_zero fun z hz => by
        rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial,
          if_neg (hall2 z hz)]
        ring
    rw [hz0, mul_zero] at hcs
    simp at hcs
  rw [← hEq]
  have hw : wtE (raisedIdx μ s z) = wtE s + 1 := wtE_raisedIdx μ s z hz
  rw [hw]
  have hle := wtE_le_classicalDim n hs
  omega

theorem classicalDim_neg (n : ℕ) (p : CoordPoly n) :
    classicalDim n (-p) = classicalDim n p := by
  by_cases hp : p = 0
  · simp [hp]
  · have h : (-p : CoordPoly n) = (-1 : ℂ) • p := by simp
    rw [h, classicalDim_smul n (by norm_num)]

theorem classicalDim_sub_le (n : ℕ) (p q : CoordPoly n) :
    classicalDim n (p - q) ≤ max (classicalDim n p) (classicalDim n q) := by
  have h : (p - q : CoordPoly n) = p + -q := by rw [sub_eq_add_neg]
  rw [h]
  refine le_trans (classicalDim_add_le n p _) ?_
  rw [classicalDim_neg]

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

def genDim (Φ : genAmb G) : ℕ :=
  Finset.univ.sup fun i => classicalDim (genRank G) (Φ (genE G i))

theorem genDim_ge (Φ : genAmb G) (X : LieCarrier G) :
    classicalDim (genRank G) (Φ X) ≤ genDim G Φ := by
  rw [genAmb_expansion G Φ X]
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun i => ((lieInner G (genE G i) X : ℝ) : ℂ) • Φ (genE G i))) ?_
  refine Finset.sup_le fun i _ => ?_
  by_cases hc : ((lieInner G (genE G i) X : ℝ) : ℂ) = 0
  · rw [hc, zero_smul, classicalDim_zero]
    exact Nat.zero_le _
  · rw [classicalDim_smul (genRank G) hc]
    exact Finset.le_sup (f := fun k => classicalDim (genRank G) (Φ (genE G k))) (Finset.mem_univ i)

theorem genDim_zero : genDim G (0 : genAmb G) = 0 := by
  simp [genDim, classicalDim_zero]

theorem genDim_smul (c : ℂ) (hc : c ≠ 0) (Φ : genAmb G) :
    genDim G (c • Φ) = genDim G Φ :=
  Finset.sup_congr rfl fun _ _ => classicalDim_smul (genRank G) hc

theorem genDim_add_le (Φ Ψ : genAmb G) :
    genDim G (Φ + Ψ) ≤ max (genDim G Φ) (genDim G Ψ) := by
  refine Finset.sup_le fun i _ => ?_
  have hΦ : classicalDim (genRank G) (Φ (genE G i)) ≤ genDim G Φ :=
    Finset.le_sup (f := fun k => classicalDim (genRank G) (Φ (genE G k))) (Finset.mem_univ i)
  have hΨ : classicalDim (genRank G) (Ψ (genE G i)) ≤ genDim G Ψ :=
    Finset.le_sup (f := fun k => classicalDim (genRank G) (Ψ (genE G k))) (Finset.mem_univ i)
  exact (classicalDim_add_le (genRank G) _ _).trans (max_le_max hΦ hΨ)

theorem genDim_neg (Φ : genAmb G) : genDim G (-Φ) = genDim G Φ := by
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [LinearMap.neg_apply, classicalDim_neg]

theorem genDim_brk_le (Φ Ψ : genAmb G) :
    genDim G (genBrk G Φ Ψ) ≤ genDim G Φ + genDim G Ψ := by
  rw [genDim, genDim, genDim]
  refine Finset.sup_le fun i _ => ?_
  rw [genBrk_apply]
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun k => ∑ j, ((lieInner G (genE G i) ⁅genE G k, genE G j⁆ : ℝ) : ℂ) •
      (Φ (genE G k) * Ψ (genE G j)))) ?_
  refine Finset.sup_le fun k _ => ?_
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun j => ((lieInner G (genE G i) ⁅genE G k, genE G j⁆ : ℝ) : ℂ) •
      (Φ (genE G k) * Ψ (genE G j)))) ?_
  refine Finset.sup_le fun j _ => ?_
  by_cases hc : ((lieInner G (genE G i) ⁅genE G k, genE G j⁆ : ℝ) : ℂ) = 0
  · rw [hc, zero_smul, classicalDim_zero]
    exact Nat.zero_le _
  · rw [classicalDim_smul (genRank G) hc]
    refine le_trans (classicalDim_mul_le (genRank G) _ _) ?_
    have h1 : classicalDim (genRank G) (Φ (genE G k))
        ≤ Finset.univ.sup (fun i => classicalDim (genRank G) (Φ (genE G i))) :=
      Finset.le_sup (f := fun k => classicalDim (genRank G) (Φ (genE G k))) (Finset.mem_univ k)
    have h2 : classicalDim (genRank G) (Ψ (genE G j))
        ≤ Finset.univ.sup (fun i => classicalDim (genRank G) (Ψ (genE G i))) :=
      Finset.le_sup (f := fun k => classicalDim (genRank G) (Ψ (genE G k))) (Finset.mem_univ j)
    omega

theorem classicalDim_Acoord_le (μ : Fin 4) (Y : LieCarrier G) :
    classicalDim (genRank G) (AcoordL G μ Y) ≤ 1 := by
  rw [AcoordL_apply]
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun a => (((genBasis G).repr Y a : ℝ) : ℂ) • MvPolynomial.X (μ, a, 0))) ?_
  refine Finset.sup_le fun a _ => ?_
  by_cases hc : (((genBasis G).repr Y a : ℝ) : ℂ) = 0
  · rw [hc, zero_smul, classicalDim_zero]
    exact Nat.zero_le _
  · rw [classicalDim_smul (genRank G) hc, classicalDim_X]
    simp [wtVar]

theorem genDim_A_le (μ : Fin 4) : genDim G (AcoordL G μ) ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  exact classicalDim_Acoord_le G μ (genE G i)

theorem classicalDim_brk_dim (Ψ Ξ : genAmb G) (X : LieCarrier G) :
    classicalDim (genRank G) ((genBrk G Ψ Ξ) X) ≤ genDim G Ψ + genDim G Ξ := by
  rw [genBrk_apply]
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun k => ∑ j, ((lieInner G X ⁅genE G k, genE G j⁆ : ℝ) : ℂ) •
      (Ψ (genE G k) * Ξ (genE G j)))) ?_
  refine Finset.sup_le fun k _ => ?_
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun j => ((lieInner G X ⁅genE G k, genE G j⁆ : ℝ) : ℂ) •
      (Ψ (genE G k) * Ξ (genE G j)))) ?_
  refine Finset.sup_le fun j _ => ?_
  by_cases hc : ((lieInner G X ⁅genE G k, genE G j⁆ : ℝ) : ℂ) = 0
  · rw [hc, zero_smul, classicalDim_zero]
    exact Nat.zero_le _
  · rw [classicalDim_smul (genRank G) hc]
    refine le_trans (classicalDim_mul_le (genRank G) _ _) ?_
    have h1 := genDim_ge G Ψ (genE G k)
    have h2 := genDim_ge G Ξ (genE G j)
    omega

theorem classicalDim_brk_A (μ : Fin 4) (Φ : genAmb G) (X : LieCarrier G) :
    classicalDim (genRank G) ((genBrk G (AcoordL G μ) Φ) X) ≤ genDim G Φ + 1 := by
  have h := classicalDim_brk_dim G (AcoordL G μ) Φ X
  have hA := genDim_A_le G μ
  omega

theorem genDim_cov_le (μ : Fin 4) (Φ : genAmb G) :
    genDim G (genCov G (AcoordL G) μ Φ) ≤ genDim G Φ + 1 := by
  have h1 : ∀ i : Fin (genRank G),
      classicalDim (genRank G) ((genCov G (AcoordL G) μ Φ) (genE G i)) ≤ genDim G Φ + 1 := by
    intro i
    rw [genCov_apply, LinearMap.add_apply, genDeriv_apply]
    refine le_trans (classicalDim_add_le (genRank G) _ _) ?_
    refine max_le ?_ ?_
    · have hA := classicalDim_coordDeriv_le (genRank G) μ (Φ (genE G i))
      have hB := genDim_ge G Φ (genE G i)
      omega
    · exact classicalDim_brk_A G μ Φ (genE G i)
  exact Finset.sup_le fun i _ => h1 i

theorem genDim_F_le (μ ν : Fin 4) : genDim G (genF0 G (AcoordL G) μ ν) ≤ 2 := by
  have h1 : ∀ i : Fin (genRank G),
      classicalDim (genRank G) ((genF0 G (AcoordL G) μ ν) (genE G i)) ≤ 2 := by
    intro i
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply,
      genDeriv_apply, genDeriv_apply]
    refine le_trans (classicalDim_add_le (genRank G) _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans (classicalDim_sub_le (genRank G) _ _) ?_
      have hA := classicalDim_coordDeriv_le (genRank G) μ (AcoordL G ν (genE G i))
      have hB := classicalDim_coordDeriv_le (genRank G) ν (AcoordL G μ (genE G i))
      have hC := classicalDim_Acoord_le G ν (genE G i)
      have hD := classicalDim_Acoord_le G μ (genE G i)
      omega
    · have hE := classicalDim_brk_dim G (AcoordL G μ) (AcoordL G ν) (genE G i)
      have hF := genDim_A_le G μ
      have hG := genDim_A_le G ν
      omega
  exact Finset.sup_le fun i _ => h1 i

end DimLayer

/-! ### 7. Exact Curvature Dimension and Covariant Derivative Dimension -/

section ExactDimLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

theorem exists_repr_ne_zero (X : LieCarrier G) (hX : X ≠ 0) :
    ∃ a : Fin (genRank G), ((genBasis G).repr X a : ℝ) ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hX
  have h0 : (genBasis G).repr X = 0 := by
    ext a
    simp [hall a]
  exact (genBasis G).repr.map_eq_zero_iff.mp h0

theorem single_jet_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {w w' : α × β × γ} (h : w ≠ w') :
    Finsupp.single w 1 ≠ Finsupp.single w' 1 := by
  intro heq
  have h1 : (1 : ℕ) = 0 := by
    have h2 := congrArg (fun s : α × β × γ →₀ ℕ => s w) heq
    simpa [Finsupp.single_apply, h] using h2
  omega

theorem coeff_coordDeriv_Acoord (μ ν : Fin 4) (Y : LieCarrier G) (a : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      (coordDeriv μ (AcoordL G ν Y)) = (((genBasis G).repr Y a : ℝ) : ℂ) := by
  classical
  have key : ∀ b : Fin (genRank G),
      MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
        ((MvPolynomial.X (ν, b, shiftJet μ 0) : CoordPoly (genRank G)))
        = if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb
      simp
    · rw [show MvPolynomial.X (ν, b, shiftJet μ 0)
          = MvPolynomial.monomial (Finsupp.single (ν, b, shiftJet μ 0) 1) (1 : ℂ)
          from rfl,
        MvPolynomial.coeff_monomial,
        if_neg (single_jet_ne fun hh => hb (congrArg (·.2.1) hh)),
      if_neg hb]
  rw [AcoordL_apply, map_sum, coeff_sum' (genRank G) _]
  simp only [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, coordDeriv_jet, key]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, mul_one]
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem coeff_coordDeriv_Acoord_zero (μ ν : Fin 4) (hμν : μ ≠ ν) (Y : LieCarrier G)
    (a : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      (coordDeriv ν (AcoordL G μ Y)) = 0 := by
  classical
  rw [AcoordL_apply, map_sum, coeff_sum' (genRank G) _]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, coordDeriv_jet,
    show MvPolynomial.X (μ, b, shiftJet ν 0)
      = MvPolynomial.monomial (Finsupp.single (μ, b, shiftJet ν 0) 1) (1 : ℂ)
      from rfl,
    MvPolynomial.coeff_monomial,
    if_neg (single_jet_ne fun hh => hμν (congrArg (·.1) hh))]
  exact mul_zero _

theorem shiftJet_zero_ne (μ : Fin 4) : (shiftJet μ 0 : Fin 4 → ℕ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Fin 4 → ℕ => f μ) h
  simp [shiftJet] at h1

theorem coeff_X_mul_X {n : ℕ} (γ : Jet n →₀ ℕ) (u v : Jet n) :
    MvPolynomial.coeff γ ((MvPolynomial.X u * MvPolynomial.X v : CoordPoly n))
      = if Finsupp.single u 1 + Finsupp.single v 1 = γ then (1 : ℂ) else 0 := by
  have h1 : (MvPolynomial.X u * MvPolynomial.X v : CoordPoly n)
      = MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : ℂ) := by
    rw [show MvPolynomial.X u = MvPolynomial.monomial (Finsupp.single u 1) (1 : ℂ) from rfl,
        show MvPolynomial.X v = MvPolynomial.monomial (Finsupp.single v 1) (1 : ℂ) from rfl,
        MvPolynomial.monomial_mul, mul_one]
  rw [h1, MvPolynomial.coeff_monomial]

theorem coeff_brk_A_zero (μ ν : Fin 4) (k a : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      ((genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k)) = 0 := by
  classical
  have hne : ∀ b c : Fin (genRank G),
      Finsupp.single (μ, b, (0 : Fin 4 → ℕ)) 1
          + Finsupp.single (ν, c, (0 : Fin 4 → ℕ)) 1
        ≠ Finsupp.single (ν, a, shiftJet μ 0) 1 := by
    intro b c heq
    have h1 := congrArg (fun s : Jet (genRank G) →₀ ℕ => s (ν, a, shiftJet μ 0)) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_true] at h1
    rw [if_neg (fun hh : (μ, b, (0 : Fin 4 → ℕ)) = (ν, a, shiftJet μ 0) =>
        shiftJet_zero_ne μ (congrArg (·.2.2) hh).symm),
      if_neg (fun hh : (ν, c, (0 : Fin 4 → ℕ)) = (ν, a, shiftJet μ 0) =>
        shiftJet_zero_ne μ (congrArg (·.2.2) hh).symm)] at h1
    norm_num at h1
  rw [genBrk_apply]
  simp only [coeff_sum' (genRank G)]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hc0 : ((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ) = 0
  · rw [hc0]
    simp
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_eq_zero]
    refine Or.inr ?_
    rw [AcoordL_apply, AcoordL_apply,
      Finset.sum_mul_sum (Finset.univ : Finset (Fin (genRank G))) Finset.univ
        (fun b => ((((genBasis G).repr (genE G i) b : ℝ) : ℂ) •
          (MvPolynomial.X (μ, b, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))))
        (fun c => ((((genBasis G).repr (genE G j) c : ℝ) : ℂ) •
          (MvPolynomial.X (ν, c, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G)))),
      coeff_sum' (genRank G) (Finsupp.single (ν, a, shiftJet μ 0) 1)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_sum' (genRank G) (Finsupp.single (ν, a, shiftJet μ 0) 1)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X,
      if_neg (hne b c)]
    ring

theorem wtE_shift_single (μ ν : Fin 4) (a : Fin (genRank G)) :
    wtE (Finsupp.single (ν, a, shiftJet μ 0) 1) = 2 := by
  rw [wtE_single, one_mul]
  show 1 + ∑ ρ, shiftJet μ 0 ρ = 2
  rw [shiftJet_sum μ 0]
  simp

theorem classicalDim_F0_ge (μ ν : Fin 4) (hμν : μ ≠ ν) (i : Fin (genRank G)) :
    2 ≤ classicalDim (genRank G) ((genF0 G (AcoordL G) μ ν) (genE G i)) := by
  classical
  obtain ⟨a, ha⟩ := exists_repr_ne_zero G (genE G i) (genE_ne_zero G i)
  have hcoeff : MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      ((genF0 G (AcoordL G) μ ν) (genE G i)) ≠ 0 := by
    intro hc
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply,
      genDeriv_apply, genDeriv_apply] at hc
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      coeff_coordDeriv_Acoord, coeff_coordDeriv_Acoord_zero G μ ν hμν,
      coeff_brk_A_zero] at hc
    simp only [sub_zero, add_zero] at hc
    have haim : (((genBasis G).repr (genE G i) a : ℝ) : ℂ) ≠ 0 := by
      simpa using ha
    exact haim hc
  have hmem : Finsupp.single (ν, a, shiftJet μ 0) 1
      ∈ ((genF0 G (AcoordL G) μ ν) (genE G i)).support :=
    MvPolynomial.mem_support_iff.mpr hcoeff
  have hw := wtE_le_classicalDim (genRank G) hmem
  rwa [wtE_shift_single] at hw

theorem genDim_F (μ ν : Fin 4) (hμν : μ ≠ ν) :
    genDim G (genF0 G (AcoordL G) μ ν) = 2 := by
  refine le_antisymm (genDim_F_le G μ ν) ?_
  have hr := genRank_pos G
  set i : Fin (genRank G) := ⟨0, hr⟩
  have h1 := classicalDim_F0_ge G μ ν hμν i
  have h2 := genDim_ge G (genF0 G (AcoordL G) μ ν) (genE G i)
  omega

theorem genF0_ne_zero (μ ν : Fin 4) (hμν : μ ≠ ν) :
    genF0 G (AcoordL G) μ ν ≠ 0 := by
  intro h
  have hr := genRank_pos G
  have h1 := classicalDim_F0_ge G μ ν hμν ⟨0, hr⟩
  rw [h] at h1
  simp only [LinearMap.zero_apply, classicalDim_zero] at h1
  omega

theorem coeff_brk_A_zero' (μ ν : Fin 4) (X : LieCarrier G) (a : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      ((genBrk G (AcoordL G μ) (AcoordL G ν)) X) = 0 := by
  classical
  rw [genAmb_expansion G (genBrk G (AcoordL G μ) (AcoordL G ν)) X,
    coeff_sum' (genRank G) (Finsupp.single (ν, a, shiftJet μ 0) 1)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_brk_A_zero G μ ν i a, mul_zero]

theorem coeff_genF0 (μ ν : Fin 4) (hμν : μ ≠ ν) (X : LieCarrier G) (a : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      ((genF0 G (AcoordL G) μ ν) X) = (((genBasis G).repr X a : ℝ) : ℂ) := by
  classical
  rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply,
    MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
    coeff_coordDeriv_Acoord, coeff_coordDeriv_Acoord_zero G μ ν hμν,
    coeff_brk_A_zero' G μ ν X a]
  ring

theorem genF0_injective (μ ν : Fin 4) (hμν : μ ≠ ν) :
    Function.Injective (genF0 G (AcoordL G) μ ν) := by
  intro X Y hXY
  apply (genBasis G).repr.injective
  ext a
  have h1 : MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
      ((genF0 G (AcoordL G) μ ν) X)
      = MvPolynomial.coeff (Finsupp.single (ν, a, shiftJet μ 0) 1)
        ((genF0 G (AcoordL G) μ ν) Y) := by rw [hXY]
  rw [coeff_genF0 G μ ν hμν X a, coeff_genF0 G μ ν hμν Y a] at h1
  exact Complex.ofReal_injective h1

theorem raisedIdx_ne_zero {n : ℕ} (μ : Fin 4) (s : Jet n →₀ ℕ) (z : Jet n) :
    raisedIdx μ s z ≠ 0 := by
  intro h
  have h1 : raisedIdx μ s z (raiseVar μ z) = s (raiseVar μ z) + 1 := by
    rw [raisedIdx_apply, if_neg (Ne.symm (raiseVar_ne μ z)), if_pos rfl]
    simp
  have h2 : raisedIdx μ s z (raiseVar μ z) = 0 := by
    rw [h]
    simp
  rw [h1] at h2
  omega

theorem coeff_zero_coordDerivD (n : ℕ) (μ : Fin 4) (p : CoordPoly n) :
    MvPolynomial.coeff 0 (coordDerivD μ p) = 0 := by
  classical
  have hexpand : p = ∑ β ∈ p.support, MvPolynomial.monomial β (MvPolynomial.coeff β p) :=
    MvPolynomial.as_sum p
  have h1 : coordDerivD μ (∑ β ∈ p.support,
      MvPolynomial.monomial β (MvPolynomial.coeff β p))
      = ∑ β ∈ p.support, coordDerivD μ (MvPolynomial.monomial β (MvPolynomial.coeff β p)) :=
    map_sum (coordDerivD μ).toLinearMap
      (fun β => MvPolynomial.monomial β (MvPolynomial.coeff β p)) p.support
  rw [hexpand, h1, coeff_sum' n 0]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [coordDerivD_monomial, MvPolynomial.coeff_smul, coeff_sum' n 0]
  have hsum : ∑ w ∈ β.support,
      MvPolynomial.coeff 0 ((β w : ℂ) •
        MvPolynomial.monomial (raisedIdx μ β w) (1 : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial,
      if_neg (raisedIdx_ne_zero μ β w), mul_zero]
  rw [hsum, smul_zero]

theorem coeff_zero_coordDeriv (n : ℕ) (μ : Fin 4) (p : CoordPoly n) :
    MvPolynomial.coeff 0 (coordDeriv μ p) = 0 := by
  have hrfl : coordDeriv μ p = coordDerivD μ p := rfl
  rw [hrfl]
  exact coeff_zero_coordDerivD n μ p

theorem coeff_zero_brk_A (μ : Fin 4) (Φ : genAmb G) (X : LieCarrier G) :
    MvPolynomial.coeff 0 ((genBrk G (AcoordL G μ) Φ) X) = 0 := by
  classical
  rw [genBrk_apply]
  simp only [coeff_sum' (genRank G)]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hc0 : ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) = 0
  · rw [hc0]
    simp
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_eq_zero]
    refine Or.inr ?_
    have hne0 : ∀ (a : Fin (genRank G)) (s : Jet (genRank G) →₀ ℕ),
        Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 + s ≠ 0 := by
      intro a s hEq
      have h1 := congrArg
        (fun S : Jet (genRank G) →₀ ℕ => S (μ, a, (0 : Fin 4 → ℕ))) hEq
      simp at h1
    rw [AcoordL_apply,
      show Φ (genE G j) = ∑ s ∈ (Φ (genE G j)).support,
        MvPolynomial.monomial s (MvPolynomial.coeff s (Φ (genE G j))) from
        MvPolynomial.as_sum _,
      Finset.sum_mul_sum (Finset.univ : Finset (Fin (genRank G)))
        ((Φ (genE G j)).support)
        (fun a => ((((genBasis G).repr (genE G i) a : ℝ) : ℂ) •
          (MvPolynomial.X (μ, a, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))))
        (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s (Φ (genE G j)))),
      coeff_sum' (genRank G) 0]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) 0]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [smul_mul_assoc, MvPolynomial.coeff_smul,
      show (MvPolynomial.X (μ, a, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))
        = MvPolynomial.monomial (Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1) (1 : ℂ) from rfl,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial,
      if_neg (hne0 a s), smul_zero]

theorem coeff_brk_cov_raised_zero (μ : Fin 4) (Φ : genAmb G)
    (β' : Jet (genRank G) →₀ ℕ) (w' : Jet (genRank G))
    (hw' : w' ∈ β'.support)
    (hglob : ∀ (j : Fin (genRank G)) (s : Jet (genRank G) →₀ ℕ),
      s ∈ (Φ (genE G j)).support → wtE s = wtE β' →
      ∀ w ∈ s.support, w.2.2 μ ≤ w'.2.2 μ)
    (X : LieCarrier G) :
    MvPolynomial.coeff (raisedIdx μ β' w') ((genBrk G (AcoordL G μ) Φ) X) = 0 := by
  classical
  have hRu : raisedIdx μ β' w' (raiseVar μ w') = β' (raiseVar μ w') + 1 := by
    rw [raisedIdx_apply, if_neg (Ne.symm (raiseVar_ne μ w')), if_pos rfl, tsub_zero]
  have hne1 : ∀ a : Fin (genRank G),
      ¬((μ, a, (0 : Fin 4 → ℕ)) = raiseVar μ w') := by
    intro a hh
    have h : ((μ, a, 0) : Jet (genRank G)).2.2 μ = (raiseVar μ w').2.2 μ := by rw [hh]
    rw [raiseVar_depth μ w'] at h
    simp at h
  have hdisj : ∀ (j : Fin (genRank G)) (s : Jet (genRank G) →₀ ℕ),
      s ∈ (Φ (genE G j)).support → ∀ a : Fin (genRank G),
      raisedIdx μ β' w' ≠ Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 + s := by
    intro j s hs a hEq
    have hwE : wtE (Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 + s) = wtE s + 1 := by
      have h1 : wtE (Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1) = 1 := by
        rw [wtE_single]
        simp [wtVar]
      rw [wtE_add, h1]
      omega
    have hRE : wtE (raisedIdx μ β' w') = wtE β' + 1 := wtE_raisedIdx μ β' w' hw'
    rw [hEq] at hRE
    have hd : wtE s = wtE β' := by omega
    have hs0 : s (raiseVar μ w') = 0 := by
      by_cases h0 : s (raiseVar μ w') = 0
      · exact h0
      · exfalso
        have hmem : raiseVar μ w' ∈ s.support := Finsupp.mem_support_iff.mpr h0
        have hle := hglob j s hs hd (raiseVar μ w') hmem
        rw [raiseVar_depth μ w'] at hle
        omega
    have hL : Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 (raiseVar μ w')
        + s (raiseVar μ w') = 0 := by
      rw [Finsupp.single_apply, if_neg (hne1 a), hs0]
    have hEval : raisedIdx μ β' w' (raiseVar μ w')
        = Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 (raiseVar μ w')
          + s (raiseVar μ w') := by
      rw [hEq, Finsupp.add_apply]
    rw [hRu, hL] at hEval
    omega
  rw [genBrk_apply]
  simp only [coeff_sum' (genRank G)]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hc0 : ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) = 0
  · rw [hc0]
    simp
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_eq_zero]
    refine Or.inr ?_
    rw [AcoordL_apply,
      show Φ (genE G j) = ∑ s ∈ (Φ (genE G j)).support,
        MvPolynomial.monomial s (MvPolynomial.coeff s (Φ (genE G j))) from
        MvPolynomial.as_sum _,
      Finset.sum_mul_sum (Finset.univ : Finset (Fin (genRank G)))
        ((Φ (genE G j)).support)
        (fun a => ((((genBasis G).repr (genE G i) a : ℝ) : ℂ) •
          (MvPolynomial.X (μ, a, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))))
        (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s (Φ (genE G j)))),
      coeff_sum' (genRank G) (raisedIdx μ β' w')]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum' (genRank G) (raisedIdx μ β' w')]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [smul_mul_assoc, MvPolynomial.coeff_smul,
      show (MvPolynomial.X (μ, a, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))
        = MvPolynomial.monomial (Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1) (1 : ℂ) from rfl,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    rw [if_neg (Ne.symm (hdisj j s hs a)), smul_zero]

theorem coeff_coordDeriv_raised (μ : Fin 4) (p : CoordPoly (genRank G))
    (β' : Jet (genRank G) →₀ ℕ) (w' : Jet (genRank G))
    (hβ' : β' ∈ p.support) (hw' : w' ∈ β'.support)
    (hmax : ∀ β ∈ p.support, wtE β = wtE β' →
      ∀ w ∈ β.support, w.2.2 μ ≤ w'.2.2 μ) :
    MvPolynomial.coeff (raisedIdx μ β' w') (coordDeriv μ p)
      = ((β' w' : ℕ) : ℂ) * MvPolynomial.coeff β' p := by
  classical
  have hexpand : p = ∑ β ∈ p.support, MvPolynomial.monomial β (MvPolynomial.coeff β p) :=
    MvPolynomial.as_sum p
  have h1 : coordDeriv μ (∑ β ∈ p.support,
      MvPolynomial.monomial β (MvPolynomial.coeff β p))
      = ∑ β ∈ p.support, coordDeriv μ (MvPolynomial.monomial β (MvPolynomial.coeff β p)) :=
    map_sum (coordDeriv μ) (fun β => MvPolynomial.monomial β (MvPolynomial.coeff β p)) p.support
  conv_lhs => rw [hexpand]
  rw [h1, coeff_sum' (genRank G) (raisedIdx μ β' w')]
  rw [Finset.sum_eq_single_of_mem β' hβ']
  · rw [show coordDeriv μ (MvPolynomial.monomial β' (MvPolynomial.coeff β' p))
        = coordDerivD μ (MvPolynomial.monomial β' (MvPolynomial.coeff β' p)) from rfl,
      coordDerivD_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_sum' (genRank G) (raisedIdx μ β' w')]
    rw [Finset.sum_eq_single_of_mem w' hw']
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial,
        if_pos rfl]
      ring
    · intro z hz hne
      have hneE : raisedIdx μ β' z ≠ raisedIdx μ β' w' := by
        intro heq
        obtain ⟨_, hz2⟩ := raisedIdx_unique hz hw' (hmax β' hβ' rfl) heq
        exact hne hz2
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial,
        if_neg hneE, mul_zero]
  · intro β hb hne
    rw [show coordDeriv μ (MvPolynomial.monomial β (MvPolynomial.coeff β p))
        = coordDerivD μ (MvPolynomial.monomial β (MvPolynomial.coeff β p)) from rfl,
      coordDerivD_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_sum' (genRank G) (raisedIdx μ β' w')]
    have hsum : ∑ z ∈ β.support,
        MvPolynomial.coeff (raisedIdx μ β' w')
          ((β z : ℂ) • MvPolynomial.monomial (raisedIdx μ β z) (1 : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
      by_cases hwE : wtE β = wtE β'
      · have hneE : raisedIdx μ β z ≠ raisedIdx μ β' w' := by
          intro heq
          obtain ⟨hb2, _⟩ := raisedIdx_unique hz hw' (hmax β hb hwE) heq
          exact hne hb2
        rw [if_neg hneE, mul_zero]
      · have hneE : raisedIdx μ β z ≠ raisedIdx μ β' w' := by
          intro heq
          have h1' : wtE (raisedIdx μ β z) = wtE β + 1 := wtE_raisedIdx μ β z hz
          have h2' : wtE (raisedIdx μ β' w') = wtE β' + 1 := wtE_raisedIdx μ β' w' hw'
          rw [← heq] at h2'
          omega
        rw [if_neg hneE, mul_zero]
    rw [hsum, mul_zero]

theorem genDim_cov (μ : Fin 4) (Φ : genAmb G)
    (hcv : genCov G (AcoordL G) μ Φ ≠ 0) :
    genDim G (genCov G (AcoordL G) μ Φ) = genDim G Φ + 1 := by
  classical
  set d := genDim G Φ with hd
  by_cases hd0 : d = 0
  · obtain ⟨t, ht⟩ : ∃ t : Fin (genRank G),
        (genCov G (AcoordL G) μ Φ) (genE G t) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hcv
      ext X
      simp only [LinearMap.zero_apply]
      rw [genAmb_expansion G (genCov G (AcoordL G) μ Φ) X]
      simp only [hcon, smul_zero, Finset.sum_const_zero]
    obtain ⟨β, hβ⟩ : ∃ β, MvPolynomial.coeff β
        ((genCov G (AcoordL G) μ Φ) (genE G t)) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply ht
      ext β
      rw [hcon β]
      simp
    have hz0 : MvPolynomial.coeff 0
        ((genCov G (AcoordL G) μ Φ) (genE G t)) = 0 := by
      rw [genCov_apply, LinearMap.add_apply, genDeriv_apply, MvPolynomial.coeff_add,
        coeff_zero_coordDeriv (genRank G) μ (Φ (genE G t)),
        coeff_zero_brk_A G μ Φ (genE G t)]
      ring
    have hβne : β ≠ 0 := by
      intro h
      rw [h] at hβ
      exact hβ hz0
    have h1 := wtE_pos (n := genRank G) (β := β) hβne
    have hmem : β ∈ ((genCov G (AcoordL G) μ Φ) (genE G t)).support :=
      MvPolynomial.mem_support_iff.mpr hβ
    have h2 := wtE_le_classicalDim (genRank G) hmem
    have h3 := genDim_ge G (genCov G (AcoordL G) μ Φ) (genE G t)
    have h4 := genDim_cov_le G μ Φ
    omega
  · obtain ⟨t, ht⟩ : ∃ t : Fin (genRank G),
        classicalDim (genRank G) (Φ (genE G t)) = d := by
      by_contra hcon
      push_neg at hcon
      have hlt : ∀ i : Fin (genRank G),
          classicalDim (genRank G) (Φ (genE G i)) < d := by
        intro i
        have hne := hcon i
        have h1 : classicalDim (genRank G) (Φ (genE G i))
            ≤ Finset.univ.sup (fun k => classicalDim (genRank G) (Φ (genE G k))) :=
          Finset.le_sup (f := fun k => classicalDim (genRank G) (Φ (genE G k))) (Finset.mem_univ i)
        have hsup : Finset.univ.sup (fun k => classicalDim (genRank G) (Φ (genE G k))) = d := rfl
        omega
      have h2 : Finset.univ.sup (fun k => classicalDim (genRank G) (Φ (genE G k))) < d := by
        rw [Finset.sup_lt_iff (show (0 : ℕ) < d by omega)]
        exact fun i _ => hlt i
      have hsup : Finset.univ.sup (fun k => classicalDim (genRank G) (Φ (genE G k))) = d := rfl
      omega
    obtain ⟨β₀, hβ₀s, hβ₀w⟩ : ∃ β₀ ∈ (Φ (genE G t)).support, wtE β₀ = d := by
      by_contra hcon
      push_neg at hcon
      have hlt : ∀ s ∈ (Φ (genE G t)).support, wtE s < d := by
        intro s hs
        have hne := hcon s hs
        have h1 := wtE_le_classicalDim (genRank G) hs
        rw [ht] at h1
        omega
      have h2 : (Φ (genE G t)).support.sup (fun s => wtE s) < d := by
        rw [Finset.sup_lt_iff (show (0 : ℕ) < d by omega)]
        exact fun s hs => hlt s hs
      have hsup : (Φ (genE G t)).support.sup (fun s => wtE s)
          = classicalDim (genRank G) (Φ (genE G t)) := rfl
      omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, β₀ w₀ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hβ0 : β₀ = 0 := Finsupp.ext fun j => by rw [hcon j]; simp
      rw [hβ0] at hβ₀w
      rw [wtE_zero] at hβ₀w
      omega
    have hw₀sup : w₀ ∈ β₀.support := Finsupp.mem_support_iff.mpr hw₀
    set g : Fin (genRank G) → ℕ := fun j =>
      ((Φ (genE G j)).support.filter (fun s => wtE s = d)).sup (fun s => jetDepthMax μ s) with hgdef
    set δ : ℕ := Finset.univ.sup g with hδdef
    have hdom : ∀ (j : Fin (genRank G)) (s : Jet (genRank G) →₀ ℕ),
        s ∈ (Φ (genE G j)).support → wtE s = d →
        ∀ w ∈ s.support, w.2.2 μ ≤ δ := by
      intro j s hs hwt w hw
      have hmem : s ∈ (Φ (genE G j)).support.filter (fun s => wtE s = d) :=
        Finset.mem_filter.mpr ⟨hs, hwt⟩
      have h1 : jetDepthMax μ s ≤ g j := by
        rw [hgdef]
        exact Finset.le_sup (f := fun s => jetDepthMax μ s) hmem
      have h2 := jetDepthMax_le (μ := μ) (s := s) hw
      have h3 : g j ≤ δ := by
        rw [hδdef]
        exact Finset.le_sup (f := g) (Finset.mem_univ j)
      omega
    obtain ⟨j', β', w', hβ's, hβ'w, hw's, hwδ⟩ :
      ∃ (j' : Fin (genRank G)) (β' : Jet (genRank G) →₀ ℕ) (w' : Jet (genRank G)),
        β' ∈ (Φ (genE G j')).support ∧ wtE β' = d ∧ w' ∈ β'.support ∧ w'.2.2 μ = δ := by
      by_cases hδ0 : δ = 0
      · refine ⟨t, β₀, w₀, hβ₀s, hβ₀w, hw₀sup, ?_⟩
        have hle := hdom t β₀ hβ₀s hβ₀w w₀ hw₀sup
        omega
      · obtain ⟨j', hj'⟩ : ∃ j', g j' = δ := by
          by_contra hcon
          push_neg at hcon
          have hlt : ∀ j, g j < δ := by
            intro j
            have hne := hcon j
            have h1 := Finset.le_sup (f := g) (Finset.mem_univ j)
            have hsup : Finset.univ.sup g = δ := rfl
            omega
          have h2 : Finset.univ.sup g < δ := by
            rw [Finset.sup_lt_iff (show (0 : ℕ) < δ by omega)]
            exact fun j _ => hlt j
          omega
        have hfilt : ((Φ (genE G j')).support.filter (fun s => wtE s = d)).sup
            (fun s => jetDepthMax μ s) = δ := hj'
        have hfne : ((Φ (genE G j')).support.filter (fun s => wtE s = d)) ≠ ∅ := by
          intro hcon
          rw [hcon, Finset.sup_empty] at hfilt
          exact hδ0 hfilt.symm
        obtain ⟨β', hβ'f⟩ := (Finset.nonempty_iff_ne_empty.mpr hfne).exists_mem
        obtain ⟨β', hβ'f, hjd⟩ : ∃ β' ∈ (Φ (genE G j')).support.filter
            (fun s => wtE s = d), jetDepthMax μ β' = δ := by
          by_contra hcon
          push_neg at hcon
          have hlt : ∀ β ∈ (Φ (genE G j')).support.filter (fun s => wtE s = d),
              jetDepthMax μ β < δ := by
            intro β hb
            have hne := hcon β hb
            have h1 : jetDepthMax μ β
                ≤ ((Φ (genE G j')).support.filter (fun s => wtE s = d)).sup
                  (fun β => jetDepthMax μ β) :=
              Finset.le_sup (f := fun β => jetDepthMax μ β) hb
            omega
          have h2 : ((Φ (genE G j')).support.filter (fun s => wtE s = d)).sup
              (fun β => jetDepthMax μ β) < δ := by
            rw [Finset.sup_lt_iff (show (0 : ℕ) < δ by omega)]
            exact fun β hb => hlt β hb
          omega
        have hsupne : β'.support.Nonempty := by
          refine Finset.nonempty_iff_ne_empty.mpr ?_
          intro hcon
          rw [jetDepthMax, hcon, Finset.sup_empty] at hjd
          exact hδ0 hjd.symm
        obtain ⟨w', hw's, hwδ⟩ : ∃ w' ∈ β'.support, w'.2.2 μ = δ := by
          by_contra hcon
          push_neg at hcon
          have hlt : ∀ w ∈ β'.support, w.2.2 μ < δ := by
            intro w hw
            have hne := hcon w hw
            have h1 : w.2.2 μ ≤ jetDepthMax μ β' := jetDepthMax_le (μ := μ) (s := β') hw
            omega
          have h2 : β'.support.sup (fun w => w.2.2 μ) < δ := by
            rw [Finset.sup_lt_iff (show (0 : ℕ) < δ by omega)]
            exact fun w hw => hlt w hw
          have hsup : β'.support.sup (fun w => w.2.2 μ) = jetDepthMax μ β' := rfl
          omega
        obtain ⟨hβ'sm, hβ'wt⟩ := Finset.mem_filter.mp hβ'f
        exact ⟨j', β', w', hβ'sm, hβ'wt, hw's, hwδ⟩
    have hglob : ∀ (j : Fin (genRank G)) (s : Jet (genRank G) →₀ ℕ),
        s ∈ (Φ (genE G j)).support → wtE s = wtE β' →
        ∀ w ∈ s.support, w.2.2 μ ≤ w'.2.2 μ := by
      intro j s hs hwt w hw
      have := hdom j s hs (by rw [hwt, hβ'w]) w hw
      rw [hwδ]
      exact this
    have hcoeff : MvPolynomial.coeff (raisedIdx μ β' w')
        ((genCov G (AcoordL G) μ Φ) (genE G j')) ≠ 0 := by
      intro h0
      rw [genCov_apply, LinearMap.add_apply, genDeriv_apply, MvPolynomial.coeff_add] at h0
      have hbrk := coeff_brk_cov_raised_zero G μ Φ β' w' hw's hglob (genE G j')
      rw [hbrk, add_zero] at h0
      have hderiv := coeff_coordDeriv_raised G μ (Φ (genE G j')) β' w' hβ's hw's
        (fun β hb hwE w hw => hglob j' β hb (by rw [← hwE]) w hw)
      rw [hderiv] at h0
      have hc1 : MvPolynomial.coeff β' (Φ (genE G j')) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hβ's
      have hc2 : (β' w' : ℕ) ≠ 0 := Finsupp.mem_support_iff.mp hw's
      have hc3 : ((β' w' : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hc2
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc3 h
      · exact hc1 h
    have hmemE : raisedIdx μ β' w' ∈ ((genCov G (AcoordL G) μ Φ) (genE G j')).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hw1 := wtE_le_classicalDim (genRank G) hmemE
    rw [wtE_raisedIdx μ β' w' hw's, hβ'w] at hw1
    have hge := genDim_ge G (genCov G (AcoordL G) μ Φ) (genE G j')
    have hle := genDim_cov_le G μ Φ
    omega

end ExactDimLayer

/-! ### 8. Complex-Linear Ambient Space, Observable Polynomials, Trace Pairing, and Invariant Contractions -/

section AmbCLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

noncomputable instance : Module ℂ (genAmb G) := inferInstance

def genDerivC (μ : Fin 4) : genAmb G →ₗ[ℂ] genAmb G where
  toFun := genDeriv G μ
  map_add' Φ Ψ := LinearMap.ext fun X => by
    simp only [LinearMap.add_apply, genDeriv_apply, map_add]
  map_smul' c Φ := LinearMap.ext fun X => by
    show coordDeriv μ ((c • Φ) X) = c • coordDeriv μ (Φ X)
    rw [show (c • Φ) X = c • Φ X from rfl, map_smul]

def genAdC (A : genAmb G) : genAmb G →ₗ[ℂ] genAmb G where
  toFun := genAd G A
  map_add' Φ Ψ := LinearMap.ext fun X => by
    show genBrk G A (Φ + Ψ) X = (genBrk G A Φ + genBrk G A Ψ) X
    rw [genBrk_add_right G A Φ Ψ]
  map_smul' c Φ := genBrk_smul_right G A c Φ

def genCovC (μ : Fin 4) : genAmb G →ₗ[ℂ] genAmb G :=
  genDerivC G μ + genAdC G (AcoordL G μ)

theorem genCovC_apply (μ : Fin 4) (Φ : genAmb G) (X : LieCarrier G) :
    (genCovC G μ Φ) X = (genCov G (AcoordL G) μ Φ) X := rfl

theorem genBrk_leibniz (A Φ Ψ : genAmb G) :
    genBrk G A (genBrk G Φ Ψ)
      = genBrk G (genBrk G A Φ) Ψ + genBrk G Φ (genBrk G A Ψ) :=
  genBrk_jacobi G A Φ Ψ

theorem genDim_covC_le (μ : Fin 4) (Φ : genAmb G) :
    genDim G (genCovC G μ Φ) ≤ genDim G Φ + 1 :=
  genDim_cov_le G μ Φ

theorem genDim_covC (μ : Fin 4) (Φ : genAmb G) (hcv : genCovC G μ Φ ≠ 0) :
    genDim G (genCovC G μ Φ) = genDim G Φ + 1 :=
  genDim_cov G μ Φ hcv

instance : Bracket (genAmb G) (genAmb G) := ⟨genBrk G⟩

theorem genCovC_leibniz (μ : Fin 4) (A B : genAmb G) :
    genCovC G μ (genBrk G A B)
      = genBrk G (genCovC G μ A) B + genBrk G A (genCovC G μ B) := by
  have h : ∀ Ψ : genAmb G, genCovC G μ Ψ = genDeriv G μ Ψ + genBrk G (AcoordL G μ) Ψ :=
    fun _ => rfl
  rw [h, h, h, genDeriv_brk G μ A B, genBrk_add_left, genBrk_add_right,
    genBrk_leibniz G (AcoordL G μ) A B]
  abel

theorem genCovC_ricci (μ ν : Fin 4) (Φ : genAmb G) :
    genCovC G μ (genCovC G ν Φ) - genCovC G ν (genCovC G μ Φ)
      = genBrk G (genF0 G (AcoordL G) μ ν) Φ :=
  genRicci G (AcoordL G) μ ν Φ

theorem genCovC_bianchi (μ ν ρ : Fin 4) :
    genCovC G μ (genF0 G (AcoordL G) ν ρ) + genCovC G ν (genF0 G (AcoordL G) ρ μ)
      + genCovC G ρ (genF0 G (AcoordL G) μ ν) = 0 :=
  genBianchi G (AcoordL G) μ ν ρ

def genLieComp : genAmb G →ₗ[ℂ] (LieCarrier G →ₗ[ℝ] CoordPoly (genRank G)) :=
  LinearMap.id

theorem genLieComp_apply (Φ : genAmb G) : genLieComp G Φ = Φ := rfl

theorem genLieComp_injective : Function.Injective (genLieComp G) := fun _ _ h => h

end AmbCLayer

section PolyLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

abbrev genPoly := CoordPoly (genRank G)

def genConj (p : genPoly G) : genPoly G := MvPolynomial.map (starRingEnd ℂ) p

theorem starRingEnd_injective' : Function.Injective (starRingEnd ℂ) :=
  fun _ _ h => by simpa using congrArg (fun x => star (R := ℂ) x) h

theorem genConj_coeff (p : genPoly G) (β : Jet (genRank G) →₀ ℕ) :
    (genConj G p).coeff β = starRingEnd ℂ (p.coeff β) :=
  MvPolynomial.coeff_map (starRingEnd ℂ) p β

theorem genConj_involutive (p : genPoly G) : genConj G (genConj G p) = p := by
  rw [genConj, genConj, MvPolynomial.map_map]
  have hcomp : ((starRingEnd ℂ).comp (starRingEnd ℂ)) = RingHom.id ℂ := by
    ext c; simp
  rw [hcomp, MvPolynomial.map_id]

theorem genConj_zero : genConj G 0 = 0 := by rw [genConj, map_zero]
theorem genConj_one : genConj G 1 = 1 := RingHom.map_one _
theorem genConj_add (p q : genPoly G) : genConj G (p + q) = genConj G p + genConj G q :=
  RingHom.map_add _ p q
theorem genConj_mul (p q : genPoly G) : genConj G (p * q) = genConj G p * genConj G q :=
  RingHom.map_mul _ p q

theorem genConj_sum {ι : Type*} (s : Finset ι) (u : ι → genPoly G) :
    genConj G (∑ k ∈ s, u k) = ∑ k ∈ s, genConj G (u k) := by
  rw [genConj, map_sum]; rfl

theorem genConj_smul (c : ℂ) (p : genPoly G) :
    genConj G (c • p) = starRingEnd ℂ c • genConj G p := by
  calc genConj G (c • p)
      = MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.C c * p) := by rw [genConj, smul_eq_C_mul]
    _ = MvPolynomial.C (starRingEnd ℂ c) * MvPolynomial.map (starRingEnd ℂ) p := by
        rw [map_mul, MvPolynomial.map_C]
    _ = starRingEnd ℂ c • genConj G p := by rw [genConj, smul_eq_C_mul]

theorem genConj_algebraMap (c : ℂ) :
    genConj G (algebraMap ℂ (genPoly G) c) = algebraMap ℂ (genPoly G) (starRingEnd ℂ c) := by
  show genConj G (MvPolynomial.C c) = MvPolynomial.C (starRingEnd ℂ c)
  rw [genConj, map_C]

theorem genConj_support (p : genPoly G) :
    (genConj G p).support = p.support :=
  MvPolynomial.support_map_of_injective p starRingEnd_injective'

theorem genClassicalDim_conj (p : genPoly G) :
    classicalDim (genRank G) (genConj G p) = classicalDim (genRank G) p := by
  rw [classicalDim, classicalDim, genConj_support G p]

noncomputable def genPolyFilt (d : ℕ) : Submodule ℂ (genPoly G) where
  carrier := {p | classicalDim (genRank G) p ≤ d}
  add_mem' _ _ := le_trans (classicalDim_add_le (genRank G) _ _) (max_le ‹_› ‹_›)
  zero_mem' := by simp only [Set.mem_setOf_eq, classicalDim_zero]; exact Nat.zero_le d
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    by_cases hc : c = 0
    · rw [hc, zero_smul, classicalDim_zero]; exact Nat.zero_le d
    · rwa [classicalDim_smul (genRank G) hc]

theorem genPolyFilt_mono : Monotone (genPolyFilt G) := fun _ _ h _ hp => le_trans hp h
theorem mem_genPolyFilt_iff (d : ℕ) (p : genPoly G) :
    p ∈ genPolyFilt G d ↔ classicalDim (genRank G) p ≤ d := Iff.rfl

theorem starRingEnd_ofReal' (r : ℝ) :
    (starRingEnd ℂ) ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

theorem starRingEnd_natCast' (n : ℕ) :
    (starRingEnd ℂ) ((n : ℂ) : ℂ) = ((n : ℂ) : ℂ) :=
  star_natCast n

end PolyLayer

section TracePairLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

theorem genInner_brk_swap (u v w : LieCarrier G) :
    lieInner G v ⁅u, w⁆ = - lieInner G w ⁅u, v⁆ := by
  rw [← genInner_bracket_invariance G v u w, gen_bracket_antisymm, map_neg, LinearMap.neg_apply,
    lieInner_symm ⁅u, v⁆ w]

theorem genInner_brk_coeff_swap (k i j : Fin (genRank G)) :
    (((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ))
      = - (((lieInner G (genE G j) ⁅genE G i, genE G k⁆ : ℝ) : ℂ)) := by
  simpa using congrArg (Complex.ofReal : ℝ → ℂ)
    (genInner_brk_swap G (genE G i) (genE G k) (genE G j))

def swap13 {d : ℕ} (t : Fin d × Fin d × Fin d) : Fin d × Fin d × Fin d :=
  (t.2.2, t.2.1, t.1)

def swap13Equiv {d : ℕ} : (Fin d × Fin d × Fin d) ≃ (Fin d × Fin d × Fin d) where
  toFun := swap13
  invFun := swap13
  left_inv t := by rcases t with ⟨k, i, j⟩; rfl
  right_inv t := by rcases t with ⟨k, i, j⟩; rfl

theorem sum_univ_swap13 {d : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin d × Fin d × Fin d → M) :
    ∑ t : Fin d × Fin d × Fin d, F t = ∑ t : Fin d × Fin d × Fin d, F (t.2.2, t.2.1, t.1) :=
  (Equiv.sum_comp swap13Equiv F).symm

noncomputable def genTracePair (Φ Ψ : genAmb G) : genPoly G :=
  ∑ i, Φ (genE G i) * Ψ (genE G i)

theorem genTracePair_add_left (Φ₁ Φ₂ Ψ : genAmb G) :
    genTracePair G (Φ₁ + Φ₂) Ψ = genTracePair G Φ₁ Ψ + genTracePair G Φ₂ Ψ := by
  simp only [genTracePair, LinearMap.add_apply, add_mul]
  exact Finset.sum_add_distrib

theorem genTracePair_smul_left (c : ℂ) (Φ Ψ : genAmb G) :
    genTracePair G (c • Φ) Ψ = c • genTracePair G Φ Ψ := by
  simp only [genTracePair, LinearMap.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc c _ _

theorem genTracePair_symm (Φ Ψ : genAmb G) :
    genTracePair G Φ Ψ = genTracePair G Ψ Φ :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem genTracePair_zero_left (Ψ : genAmb G) : genTracePair G 0 Ψ = 0 := by
  simp [genTracePair]

theorem genTracePair_zero_right (Φ : genAmb G) : genTracePair G Φ 0 = 0 := by
  simp [genTracePair]

theorem genTracePair_ad_left (A X Y : genAmb G) :
    genTracePair G (genBrk G A X) Y
      = ∑ t : Fin (genRank G) × (Fin (genRank G) × Fin (genRank G)),
          (((lieInner G (genE G t.1) ⁅genE G t.2.1, genE G t.2.2⁆ : ℝ) : ℂ)) •
            (A (genE G t.2.1) * X (genE G t.2.2) * Y (genE G t.1)) := by
  rw [genTracePair]
  simp only [genBrk_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_mul_assoc]

theorem genTracePair_ad_right (A X Y : genAmb G) :
    genTracePair G X (genBrk G A Y)
      = ∑ t : Fin (genRank G) × (Fin (genRank G) × Fin (genRank G)),
          (((lieInner G (genE G t.1) ⁅genE G t.2.1, genE G t.2.2⁆ : ℝ) : ℂ)) •
            (X (genE G t.1) * A (genE G t.2.1) * Y (genE G t.2.2)) := by
  rw [genTracePair]
  simp only [genBrk_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_assoc]

theorem genTracePair_ad_right_swap (A X Y : genAmb G) :
    genTracePair G X (genBrk G A Y)
      = ∑ t : Fin (genRank G) × (Fin (genRank G) × Fin (genRank G)),
          (((lieInner G (genE G t.2.2) ⁅genE G t.2.1, genE G t.1⁆ : ℝ) : ℂ)) •
            (X (genE G t.2.2) * A (genE G t.2.1) * Y (genE G t.1)) := by
  rw [genTracePair_ad_right G A X Y]
  refine Eq.trans (sum_univ_swap13
    (F := fun t : Fin (genRank G) × (Fin (genRank G) × Fin (genRank G)) =>
      (((lieInner G (genE G t.1) ⁅genE G t.2.1, genE G t.2.2⁆ : ℝ) : ℂ)) •
        (X (genE G t.1) * A (genE G t.2.1) * Y (genE G t.2.2)))) ?_
  refine Finset.sum_congr rfl fun _ _ => rfl

theorem genTracePair_ad_invariant (A X Y : genAmb G) :
    genTracePair G (genBrk G A X) Y + genTracePair G X (genBrk G A Y) = 0 := by
  rw [genTracePair_ad_left G A X Y, genTracePair_ad_right_swap G A X Y,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [genInner_brk_coeff_swap G t.1 t.2.1 t.2.2, neg_smul,
    mul_comm (X (genE G t.2.2)) (A (genE G t.2.1))]
  exact neg_add_cancel _

theorem genTracePair_dim_le (Φ Ψ : genAmb G) :
    classicalDim (genRank G) (genTracePair G Φ Ψ) ≤ genDim G Φ + genDim G Ψ := by
  rw [genTracePair]
  refine le_trans (classicalDim_sum_le Finset.univ (fun i => Φ (genE G i) * Ψ (genE G i)))
    (Finset.sup_le fun i _ => ?_)
  exact (classicalDim_mul_le _ _ _).trans (add_le_add (genDim_ge G Φ _) (genDim_ge G Ψ _))

theorem single_add_single_eq_single2 {α : Type*} [DecidableEq α] (u v w : α) :
    Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single w 2 ↔ u = w ∧ v = w := by
  constructor
  · intro h
    have h1 := congrArg (fun s : α →₀ ℕ => s u) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    by_cases hu : u = w
    · rw [if_pos hu.symm] at h1
      by_cases hvu : v = u
      · exact ⟨hu, hvu.trans hu⟩
      · rw [if_neg hvu] at h1; simp at h1
    · rw [if_neg (fun hh : w = u => hu hh.symm)] at h1
      by_cases hvu : v = u
      · rw [if_pos hvu] at h1; simp at h1
      · rw [if_neg hvu] at h1; simp at h1
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ext b
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hb : b = w
    · rw [if_pos hb.symm, if_pos hb.symm]
    · rw [if_neg (Ne.symm hb), if_neg (Ne.symm hb)]; norm_num

theorem coeff_X3 {α : Type*} [DecidableEq α] (k u1 u2 u3 : α)
    (h : u1 ≠ k ∨ u2 ≠ k ∨ u3 ≠ k) :
    MvPolynomial.coeff (Finsupp.single k 2)
      (MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 : MvPolynomial α ℂ) = 0 := by
  rw [show (MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 : MvPolynomial α ℂ)
    = MvPolynomial.monomial (Finsupp.single u1 1 + Finsupp.single u2 1 + Finsupp.single u3 1)
        (1 : ℂ) from by
      rw [show MvPolynomial.X u1 = MvPolynomial.monomial (Finsupp.single u1 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u2 = MvPolynomial.monomial (Finsupp.single u2 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u3 = MvPolynomial.monomial (Finsupp.single u3 1) (1 : ℂ) from rfl,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp]
  rw [MvPolynomial.coeff_monomial]
  refine if_neg ?_
  intro heq
  rcases h with h | h | h
  · have h1 := congrArg (fun s : α →₀ ℕ => s u1) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u1 => h hh.symm)] at h1; split_ifs at h1
  · have h1 := congrArg (fun s : α →₀ ℕ => s u2) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u2 => h hh.symm)] at h1; split_ifs at h1
  · have h1 := congrArg (fun s : α →₀ ℕ => s u3) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u3 => h hh.symm)] at h1; split_ifs at h1

theorem coeff_X4 {α : Type*} [DecidableEq α] (k u1 u2 u3 u4 : α)
    (h : u1 ≠ k ∨ u2 ≠ k ∨ u3 ≠ k ∨ u4 ≠ k) :
    MvPolynomial.coeff (Finsupp.single k 2)
      (MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 * MvPolynomial.X u4 :
        MvPolynomial α ℂ) = 0 := by
  rw [show (MvPolynomial.X u1 * MvPolynomial.X u2 * MvPolynomial.X u3 * MvPolynomial.X u4 :
      MvPolynomial α ℂ)
    = MvPolynomial.monomial
        (Finsupp.single u1 1 + Finsupp.single u2 1 + Finsupp.single u3 1 + Finsupp.single u4 1)
        (1 : ℂ) from by
      rw [show MvPolynomial.X u1 = MvPolynomial.monomial (Finsupp.single u1 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u2 = MvPolynomial.monomial (Finsupp.single u2 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u3 = MvPolynomial.monomial (Finsupp.single u3 1) (1 : ℂ) from rfl,
        show MvPolynomial.X u4 = MvPolynomial.monomial (Finsupp.single u4 1) (1 : ℂ) from rfl,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp]
  rw [MvPolynomial.coeff_monomial]
  refine if_neg ?_
  intro heq
  rcases h with h | h | h | h
  · have h1 := congrArg (fun s : α →₀ ℕ => s u1) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u1 => h hh.symm)] at h1; split_ifs at h1
  · have h1 := congrArg (fun s : α →₀ ℕ => s u2) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u2 => h hh.symm)] at h1; split_ifs at h1
  · have h1 := congrArg (fun s : α →₀ ℕ => s u3) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u3 => h hh.symm)] at h1; split_ifs at h1
  · have h1 := congrArg (fun s : α →₀ ℕ => s u4) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_neg (fun hh : k = u4 => h hh.symm)] at h1; split_ifs at h1

theorem genTracePair_F_coeff (μ ν : Fin 4) (hμν : μ ≠ ν) (a0 : Fin (genRank G)) :
    MvPolynomial.coeff (Finsupp.single (ν, a0, shiftJet μ 0) 2)
      (genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν))
      = ∑ k : Fin (genRank G),
        (((genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 : ℝ) : ℂ) := by
  classical
  set m := Finsupp.single (ν, a0, shiftJet μ 0) 2 with hmdef
  have hFk : ∀ k : Fin (genRank G),
      (genF0 G (AcoordL G) μ ν) (genE G k)
        = coordDeriv μ ((AcoordL G ν) (genE G k))
          - coordDeriv ν ((AcoordL G μ) (genE G k))
          + (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) := by
    intro k
    rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply]
  have hA : ∀ k : Fin (genRank G),
      coordDeriv μ ((AcoordL G ν) (genE G k))
        = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
            (MvPolynomial.X (ν, a, shiftJet μ 0) : CoordPoly (genRank G)) := by
    intro k
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  have hB : ∀ k : Fin (genRank G),
      coordDeriv ν ((AcoordL G μ) (genE G k))
        = ∑ a, (((genBasis G).repr (genE G k) a : ℝ) : ℂ) •
            (MvPolynomial.X (μ, a, shiftJet ν 0) : CoordPoly (genRank G)) := by
    intro k
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  have hC : ∀ k : Fin (genRank G),
      (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k)
        = ∑ i, ∑ j, ((lieInner G (genE G k) ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
            ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j)) :=
    fun k => genBrk_apply G _ _ _
  have hPP : ∀ (i j : Fin (genRank G)),
      (AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j)
        = ∑ b, ∑ c, ((((genBasis G).repr (genE G i) b : ℝ) : ℂ) *
            (((genBasis G).repr (genE G j) c : ℝ) : ℂ)) •
              ((MvPolynomial.X (μ, b, (0 : Fin 4 → ℕ)) *
                MvPolynomial.X (ν, c, (0 : Fin 4 → ℕ)) : CoordPoly (genRank G))) := by
    intro i j
    rw [AcoordL_apply, AcoordL_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [smul_mul_smul]
  have hv2 : ∀ a : Fin (genRank G), (μ, a, shiftJet ν 0) ≠ (ν, a0, shiftJet μ 0) :=
    fun a hh => hμν (congrArg (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.1) hh)
  have hv3 : ∀ b : Fin (genRank G), (μ, b, (0 : Fin 4 → ℕ)) ≠ (ν, a0, shiftJet μ 0) :=
    fun b hh => hμν (congrArg (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.1) hh)
  have hcond : ∀ (a a' : Fin (genRank G)),
      (Finsupp.single (ν, a, shiftJet μ 0) 1 + Finsupp.single (ν, a', shiftJet μ 0) 1)
        = Finsupp.single (ν, a0, shiftJet μ 0) 2 ↔ (a = a0 ∧ a' = a0) := by
    intro a a'
    rw [single_add_single_eq_single2]
    exact ⟨fun h => ⟨congrArg (·.2.1) h.1, congrArg (·.2.1) h.2⟩,
      fun h => by obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact ⟨rfl, rfl⟩⟩
  rw [genTracePair, coeff_sum' (genRank G) m]
  have hterm : ∀ k : Fin (genRank G),
      MvPolynomial.coeff m
        ((genF0 G (AcoordL G) μ ν) (genE G k) * (genF0 G (AcoordL G) μ ν) (genE G k))
        = ((↑((genBasis G).repr (genE G k) a0) : ℂ)) *
          ((↑((genBasis G).repr (genE G k) a0) : ℂ)) := by
    intro k
    rw [hFk k]
    set P : CoordPoly (genRank G) := coordDeriv μ ((AcoordL G ν) (genE G k))
    set Q : CoordPoly (genRank G) := coordDeriv ν ((AcoordL G μ) (genE G k))
    set R : CoordPoly (genRank G) := (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k)
    have hXP : ∀ (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ)) (i j : Fin (genRank G)),
        MvPolynomial.coeff m
          (MvPolynomial.X u * ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j)) :
            CoordPoly (genRank G)) = 0 := by
      intro u i j
      rw [hPP i j, Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
        coeff_X3 (ν, a0, shiftJet μ 0) (μ, b, (0 : Fin 4 → ℕ))
          (ν, c, (0 : Fin 4 → ℕ)) u (Or.inl (hv3 b)), mul_zero]
    have hPX : ∀ (u : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ)) (i j : Fin (genRank G)),
        MvPolynomial.coeff m
          (((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j)) * MvPolynomial.X u :
            CoordPoly (genRank G)) = 0 := by
      intro u i j
      rw [mul_comm ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j)) (MvPolynomial.X u)]
      exact hXP u i j
    have hPPos : MvPolynomial.coeff m (P * P)
        = ((↑((genBasis G).repr (genE G k) a0) : ℂ)) *
          ((↑((genBasis G).repr (genE G k) a0) : ℂ)) := by
      rw [show P = coordDeriv μ ((AcoordL G ν) (genE G k)) from rfl, hA k,
        Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      rw [Finset.sum_eq_single a0]
      · rw [coeff_sum' (genRank G) m]
        rw [Finset.sum_eq_single a0]
        · rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X,
            if_pos ((hcond a0 a0).mpr ⟨rfl, rfl⟩), mul_one]
        · intro a' _ ha'
          rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X,
            if_neg (fun hh => ha' ((hcond a0 a').mp hh).2), mul_zero]
        · intro hcon; exact absurd (Finset.mem_univ a0) hcon
      · intro a _ ha
        rw [coeff_sum' (genRank G) m]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X,
          if_neg (fun hh => ha (congrArg
            (fun t : Fin 4 × Fin (genRank G) × (Fin 4 → ℕ) => t.2.1)
            ((single_add_single_eq_single2 _ _ _).mp hh).1)), mul_zero]
      · intro hcon; exact absurd (Finset.mem_univ a0) hcon
    have hPQ : MvPolynomial.coeff m (P * Q) = 0 := by
      rw [show P = coordDeriv μ ((AcoordL G ν) (genE G k)) from rfl,
        show Q = coordDeriv ν ((AcoordL G μ) (genE G k)) from rfl,
        hA k, hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
        if_neg (fun hh => hv2 a' ((single_add_single_eq_single2 _ _ _).mp hh).2), mul_zero]
    have hQP : MvPolynomial.coeff m (Q * P) = 0 := by
      rw [show Q = coordDeriv ν ((AcoordL G μ) (genE G k)) from rfl,
        show P = coordDeriv μ ((AcoordL G ν) (genE G k)) from rfl,
        hB k, hA k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
        if_neg (fun hh => hv2 a ((single_add_single_eq_single2 _ _ _).mp hh).1), mul_zero]
    have hQQ : MvPolynomial.coeff m (Q * Q) = 0 := by
      rw [show Q = coordDeriv ν ((AcoordL G μ) (genE G k)) from rfl,
        hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X, hmdef,
        if_neg (fun hh => hv2 a ((single_add_single_eq_single2 _ _ _).mp hh).1), mul_zero]
    have hPR : MvPolynomial.coeff m (P * R) = 0 := by
      rw [show P = coordDeriv μ ((AcoordL G ν) (genE G k)) from rfl,
        show R = (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) from rfl,
        hA k, hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
        hXP (ν, a, shiftJet μ 0) i j, mul_zero]
    have hRP : MvPolynomial.coeff m (R * P) = 0 := by
      rw [show R = (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) from rfl,
        show P = coordDeriv μ ((AcoordL G ν) (genE G k)) from rfl,
        hC k, hA k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_mul, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
        hPX (ν, a, shiftJet μ 0) i j, mul_zero]
    have hQR : MvPolynomial.coeff m (Q * R) = 0 := by
      rw [show Q = coordDeriv ν ((AcoordL G μ) (genE G k)) from rfl,
        show R = (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) from rfl,
        hB k, hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
        hXP (μ, a, shiftJet ν 0) i j, mul_zero]
    have hRQ : MvPolynomial.coeff m (R * Q) = 0 := by
      rw [show R = (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) from rfl,
        show Q = coordDeriv ν ((AcoordL G μ) (genE G k)) from rfl,
        hC k, hB k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_mul, coeff_sum' (genRank G) m]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_mul_smul, MvPolynomial.coeff_smul, smul_eq_mul,
        hPX (μ, a, shiftJet ν 0) i j, mul_zero]
    have hRR : MvPolynomial.coeff m (R * R) = 0 := by
      rw [show R = (genBrk G (AcoordL G μ) (AcoordL G ν)) (genE G k) from rfl,
        hC k, Finset.sum_mul_sum, coeff_sum' (genRank G) m]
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
        ← mul_assoc (MvPolynomial.X (μ, b, (0 : Fin 4 → ℕ)) *
            MvPolynomial.X (ν, c, (0 : Fin 4 → ℕ)))
          (MvPolynomial.X (μ, b', (0 : Fin 4 → ℕ)))
          (MvPolynomial.X (ν, c', (0 : Fin 4 → ℕ))),
        coeff_X4 (ν, a0, shiftJet μ 0) (μ, b, (0 : Fin 4 → ℕ))
          (ν, c, (0 : Fin 4 → ℕ)) (μ, b', (0 : Fin 4 → ℕ))
          (ν, c', (0 : Fin 4 → ℕ)) (Or.inl (hv3 b)), mul_zero]
    rw [show (P - Q + R) * (P - Q + R)
        = P * P - P * Q + P * R - Q * P + Q * Q - Q * R + R * P - R * Q + R * R from by ring]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub]
    rw [hPPos, hPQ, hPR, hQP, hQQ, hQR, hRP, hRQ, hRR]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul]

theorem genTracePair_F_dim (μ ν : Fin 4) (hμν : μ ≠ ν) :
    classicalDim (genRank G) (genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν)) = 4 := by
  classical
  have hu := genTracePair_dim_le G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν)
  rw [genDim_F G μ ν hμν] at hu
  have hr := genRank_pos G
  obtain ⟨a0, ha0⟩ := exists_repr_ne_zero G (genE G ⟨0, hr⟩) (genE_ne_zero G ⟨0, hr⟩)
  set m := Finsupp.single (ν, a0, shiftJet μ 0) 2
  have hwt : wtE m = 4 := by
    rw [wtE_single]
    have hvar : wtVar (ν, a0, shiftJet μ 0) = 2 := by
      have h2 := wtE_shift_single G μ ν a0
      rw [wtE_single, one_mul] at h2
      exact h2
    rw [hvar]
  have hmem : m ∈ (genTracePair G (genF0 G (AcoordL G) μ ν) (genF0 G (AcoordL G) μ ν)).support := by
    rw [MvPolynomial.mem_support_iff, genTracePair_F_coeff G μ ν hμν a0, ← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    have h2 : (genBasis G).repr (genE G ⟨0, hr⟩) a0 * (genBasis G).repr (genE G ⟨0, hr⟩) a0
        ≤ ∑ k : Fin (genRank G),
          (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0 :=
      Finset.single_le_sum
        (f := fun k => (genBasis G).repr (genE G k) a0 * (genBasis G).repr (genE G k) a0)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ _)
    have h3 : (0 : ℝ) < (genBasis G).repr (genE G ⟨0, hr⟩) a0 *
        (genBasis G).repr (genE G ⟨0, hr⟩) a0 := mul_self_pos.mpr ha0
    linarith
  have hw := wtE_le_classicalDim (genRank G) hmem
  rw [hwt] at hw
  exact le_antisymm (by omega) hw

end TracePairLayer

section MultilinCont

open Module ContinuousLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]

theorem multilinear_apply_eq_sum (f : MultilinearMap ℝ V W)
    (B : ∀ i, Basis (Fin (Module.finrank ℝ (V i))) ℝ (V i)) (x : ∀ i, V i) :
    f x = ∑ r : ∀ i, Fin (Module.finrank ℝ (V i)),
      (∏ i, (B i).repr (x i) (r i)) • f (fun i => B i (r i)) := by
  have hx : x = fun i => ∑ j, (B i).repr (x i) j • B i j :=
    funext fun i => ((B i).sum_repr (x i)).symm
  have step : f x = f (fun i => ∑ j, (B i).repr (x i) j • B i j) := by
    conv_lhs => rw [hx]
  rw [step, f.map_sum]
  exact Finset.sum_congr rfl fun r _ => f.map_smul_univ _ _

theorem multilinearMap_continuous (f : MultilinearMap ℝ V W) : Continuous f := by
  have hc : Continuous fun x : ∀ i, V i => ∑ r : ∀ i, Fin (Module.finrank ℝ (V i)),
      (∏ i, (Module.finBasis ℝ (V i)).repr (x i) (r i)) •
        f (fun i => Module.finBasis ℝ (V i) (r i)) := by
    refine continuous_finset_sum Finset.univ fun r _ => ?_
    refine Continuous.smul ?_ continuous_const
    refine continuous_finset_prod Finset.univ fun i _ => ?_
    exact (LinearMap.continuous_of_finiteDimensional
        ((Finsupp.lapply (r i)).comp
          (Module.finBasis ℝ (V i)).repr.toLinearMap)).comp (continuous_apply i)
  exact hc.congr fun x =>
    (multilinear_apply_eq_sum f (fun i => Module.finBasis ℝ (V i)) x).symm

def multilinearToContinuous (f : MultilinearMap ℝ V W) : ContinuousMultilinearMap ℝ V W where
  toMultilinearMap := f
  cont := multilinearMap_continuous f

@[simp] theorem multilinearToContinuous_apply (f : MultilinearMap ℝ V W) (x : ∀ i, V i) :
    multilinearToContinuous f x = f x := rfl

end MultilinCont

section MasterAd

open Module ContinuousLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem multilinear_ad_invariant_of_group_invariant
    (T : MultilinearMap ℝ (fun _ : ι => U) W)
    (G : Type*) [Group G] (ρ : G → (U →ₗ[ℝ] U)) (e : U → ℝ → G)
    (hT : ∀ (g : G) (v : ∀ _ : ι, U), T (fun k => ρ g (v k)) = T v)
    (br : U → U → U)
    (hderiv : ∀ (A Y : U), HasDerivAt (fun t : ℝ => ρ (e A t) Y) (br A Y) 0)
    (h0 : ∀ (A Y : U), ρ (e A 0) Y = Y)
    (A : U) (v : ∀ _ : ι, U) :
    ∑ k : ι, T (Function.update v k (br A (v k))) = 0 := by
  classical
  have hslot : ∀ k : ι, HasFDerivAt (fun t : ℝ => (fun k' => ρ (e A t) (v k')) k)
      ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.pi fun k' => toSpanSingleton ℝ (br A (v k')))) 0 :=
    fun k => hderiv A (v k)
  have hPder : HasFDerivAt (fun t : ℝ => fun k' => ρ (e A t) (v k'))
      (ContinuousLinearMap.pi fun k' => toSpanSingleton ℝ (br A (v k'))) 0 :=
    (hasFDerivAt_pi').2 hslot
  have hchain : HasFDerivAt (fun t : ℝ => multilinearToContinuous T
        ((fun t' => fun k' => ρ (e A t') (v k')) t))
      ((multilinearToContinuous T |>.linearDeriv
          ((fun t' => fun k' => ρ (e A t') (v k')) 0)).comp
        (ContinuousLinearMap.pi fun k' => toSpanSingleton ℝ (br A (v k')))) 0 :=
    (ContinuousMultilinearMap.hasFDerivAt (multilinearToContinuous T)
      ((fun t' => fun k' => ρ (e A t') (v k')) 0)).comp 0 hPder
  have hP0 : ((fun t' => fun k' => ρ (e A t') (v k')) 0) = v := funext fun k => h0 A (v k)
  rw [hP0] at hchain
  have hconst : HasFDerivAt (fun t : ℝ => multilinearToContinuous T
      ((fun t' => fun k' => ρ (e A t') (v k')) t)) (0 : ℝ →L[ℝ] W) 0 := by
    have hF : ∀ t : ℝ, multilinearToContinuous T
        ((fun t' => fun k' => ρ (e A t') (v k')) t) = T v := fun t => by
      rw [multilinearToContinuous_apply]; exact hT (e A t) v
    have heq : (fun t : ℝ => multilinearToContinuous T
        ((fun t' => fun k' => ρ (e A t') (v k')) t)) = fun _ => T v := funext hF
    rw [heq]
    exact hasFDerivAt_const _ 0
  have hzero : ((multilinearToContinuous T |>.linearDeriv v).comp
      (ContinuousLinearMap.pi fun k' => toSpanSingleton ℝ (br A (v k')))) = 0 :=
    HasFDerivAt.unique hchain hconst
  have h1 : (multilinearToContinuous T).linearDeriv v (fun k => br A (v k)) = 0 := by
    have h2 := congrArg (fun L : ℝ →L[ℝ] W => L 1) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h2
    have h3 : (ContinuousLinearMap.pi fun k' => toSpanSingleton ℝ (br A (v k'))) 1
        = fun k => br A (v k) := by
      funext k; simp
    rw [h3] at h2
    exact h2
  rw [ContinuousMultilinearMap.linearDeriv_apply] at h1
  simpa using h1

end MasterAd

section InvContractLayer

open BigOperators MvPolynomial

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

theorem genT_ad_invariant (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (A : LieCarrier G) (v : Fin m → LieCarrier G) :
    ∑ k : Fin m, T (Function.update v k ⁅A, v k⁆) = 0 := by
  refine multilinear_ad_invariant_of_group_invariant T G adjG
    (fun A' t => expG (t • A')) hT (fun X Y => ⁅X, Y⁆)
    (fun A' Y => hasDerivAt_adjG_exp A' Y)
    (fun A' Y => by simp only [zero_smul, expG_zero, adjG_one, LinearMap.id_apply]) A v

theorem genLieSum_zero (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (r : Fin m → Fin (genRank G)) (a : Fin (genRank G)) :
    ∑ k : Fin m, ∑ l : Fin (genRank G),
      (T fun s => genE G (if s = k then l else r s)) *
        lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ = 0 := by
  classical
  have hupd : ∀ (k : Fin m) (l : Fin (genRank G)),
      Function.update (fun s => genE G (r s)) k (genE G l)
        = fun s => genE G (if s = k then l else r s) := fun k l => by
    funext s
    show Function.update (fun s => genE G (r s)) k (genE G l) s =
      genE G (if s = k then l else r s)
    rw [Function.update_apply]
    by_cases h : s = k
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hexp : ∀ k : Fin m,
      T (Function.update (fun s => genE G (r s)) k ⁅genE G a, genE G (r k)⁆)
        = ∑ l : Fin (genRank G),
            (T fun s => genE G (if s = k then l else r s)) *
              lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ := fun k => by
    have hslot : ⁅genE G a, genE G (r k)⁆
        = ∑ l : Fin (genRank G),
            lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ • genE G l :=
      (gen_expansion G ⁅genE G a, genE G (r k)⁆).symm
    conv_lhs => rw [hslot]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MultilinearMap.map_update_smul, hupd k l, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun k _ => (hexp k).symm]
  exact genT_ad_invariant G m T hT (genE G a) (fun s => genE G (r s))

theorem sum_update_bij {d : ℕ} (m : ℕ) (k : Fin m) {R : Type*} [AddCommMonoid R]
    (F : (Fin m → Fin d) → Fin d → R) :
    (∑ idx : Fin m → Fin d, ∑ b : Fin d, F idx b)
      = ∑ r : Fin m → Fin d, ∑ l : Fin d, F (Function.update r k l) (r k) := by
  classical
  have hΦ : ∀ p : (Fin m → Fin d) × Fin d,
      (Function.update (Function.update p.1 k p.2) k (p.1 k),
        (Function.update p.1 k p.2) k) = p := fun p => by
    have h1 : Function.update (Function.update p.1 k p.2) k (p.1 k) = p.1 := by
      funext s; by_cases h : s = k <;> simp [h]
    have h2 : (Function.update p.1 k p.2) k = p.2 := by
      rw [Function.update_apply]; exact if_pos rfl
    exact Prod.ext h1 h2
  have hbij : Function.Bijective (fun p : (Fin m → Fin d) × Fin d =>
      (Function.update p.1 k p.2, p.1 k)) := by
    refine ⟨fun x y h => ?_, fun y => ⟨(Function.update y.1 k y.2, y.1 k), hΦ y⟩⟩
    have h2 : (Function.update (Function.update x.1 k x.2) k (x.1 k),
        (Function.update x.1 k x.2) k)
        = (Function.update (Function.update y.1 k y.2) k (y.1 k),
            (Function.update y.1 k y.2) k) :=
      congrArg (fun q : (Fin m → Fin d) × Fin d => (Function.update q.1 k q.2, q.1 k)) h
    rw [hΦ x, hΦ y] at h2
    exact h2
  refine Eq.trans (Fintype.sum_prod_type (f := fun p : (Fin m → Fin d) × Fin d => F p.1 p.2)).symm ?_
  refine Eq.trans (Fintype.sum_equiv (Equiv.ofBijective _ hbij)
    (fun p : (Fin m → Fin d) × Fin d => F p.1 p.2)
    (fun q : (Fin m → Fin d) × Fin d => F (Function.update q.1 k q.2) (q.1 k))
    (fun p => (congrArg (fun q : (Fin m → Fin d) × Fin d => F q.1 q.2) (hΦ p)).symm)) ?_
  exact Fintype.sum_prod_type (f := fun q : (Fin m → Fin d) × Fin d =>
    F (Function.update q.1 k q.2) (q.1 k))

noncomputable def genEvalL (q : Fin (genRank G)) : genAmb G →ₗ[ℂ] genPoly G where
  toFun Φ := Φ (genE G q)
  map_add' _ _ := rfl
  map_smul' c Φ := LinearMap.smul_apply c Φ (genE G q)

@[simp] theorem genEvalL_apply (q : Fin (genRank G)) (Φ : genAmb G) :
    genEvalL G q Φ = Φ (genE G q) := rfl

noncomputable def genInvContract (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ) :
    MultilinearMap ℂ (fun _ : Fin m => genAmb G) (genPoly G) :=
  ∑ idx : Fin m → Fin (genRank G),
    ((T fun k => genE G (idx k) : ℝ) : ℂ) •
      (MultilinearMap.mkPiAlgebra ℂ (Fin m) (genPoly G)).compLinearMap
        (fun k => genEvalL G (idx k))

@[simp] theorem genInvContract_apply (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (Φ : Fin m → genAmb G) :
    genInvContract G m T Φ = ∑ idx : Fin m → Fin (genRank G),
      ((T fun k => genE G (idx k) : ℝ) : ℂ) • ∏ j : Fin m, Φ j (genE G (idx j)) := by
  simp only [genInvContract, MultilinearMap.sum_apply, MultilinearMap.smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, genEvalL_apply]

noncomputable def genInvContractSummand (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (A : genAmb G) (Φ : Fin m → genAmb G) (k : Fin m)
    (idx : Fin m → Fin (genRank G)) (a b : Fin (genRank G)) : genPoly G :=
  (((T fun s => genE G (idx s) : ℝ) : ℂ) *
      ((lieInner G (genE G (idx k)) ⁅genE G a, genE G b⁆ : ℝ) : ℂ)) •
    (A (genE G a) * (Φ k (genE G b) * ∏ j ∈ Finset.univ.erase k, Φ j (genE G (idx j))))

theorem genInvContract_update_expand (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (A : genAmb G) (Φ : Fin m → genAmb G) (k : Fin m) :
    genInvContract G m T (Function.update Φ k (genBrk G A (Φ k)))
      = ∑ idx : Fin m → Fin (genRank G), ∑ a : Fin (genRank G),
          ∑ b : Fin (genRank G),
            genInvContractSummand G m T A Φ k idx a b := by
  classical
  rw [genInvContract_apply G m T]
  have hsplit : ∀ idx : Fin m → Fin (genRank G),
      ∏ j : Fin m, (Function.update Φ k (genBrk G A (Φ k))) j (genE G (idx j))
        = (genBrk G A (Φ k)) (genE G (idx k)) *
          ∏ j ∈ Finset.univ.erase k, Φ j (genE G (idx j)) := by
    intro idx
    have hp : ∏ j ∈ Finset.univ.erase k,
        (Function.update Φ k (genBrk G A (Φ k))) j (genE G (idx j))
        = ∏ j ∈ Finset.univ.erase k, Φ j (genE G (idx j)) :=
      Finset.prod_congr rfl fun j hj => by
        by_cases hjk : j = k
        · exact absurd hjk (Finset.ne_of_mem_erase hj)
        · simp [hjk]
    have hk : (Function.update Φ k (genBrk G A (Φ k))) k = genBrk G A (Φ k) := by
      rw [Function.update_apply]; exact if_pos rfl
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun (j : Fin m) => (Function.update Φ k (genBrk G A (Φ k))) j (genE G (idx j)))
      (Finset.mem_univ k), hp, hk]
  rw [Finset.sum_congr rfl fun idx _ => by rw [hsplit idx]]
  simp only [genBrk_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← smul_mul_assoc, mul_assoc, smul_smul, genInvContractSummand]

theorem genInvContract_ad_invariant (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (hT : ∀ (g : G) (v : Fin m → LieCarrier G), T (fun k => adjG g (v k)) = T v)
    (A : genAmb G) (Φ : Fin m → genAmb G) :
    ∑ k : Fin m, genInvContract G m T (Function.update Φ k (genBrk G A (Φ k))) = 0 := by
  classical
  have key : ∑ k : Fin m, genInvContract G m T (Function.update Φ k (genBrk G A (Φ k)))
      = ∑ r : Fin m → Fin (genRank G), ∑ a : Fin (genRank G),
          ∑ k : Fin m, ∑ l : Fin (genRank G),
            genInvContractSummand G m T A Φ k (Function.update r k l) a (r k) := by
    calc ∑ k : Fin m, genInvContract G m T (Function.update Φ k (genBrk G A (Φ k)))
        = ∑ k : Fin m, ∑ idx : Fin m → Fin (genRank G), ∑ a : Fin (genRank G),
            ∑ b : Fin (genRank G),
              genInvContractSummand G m T A Φ k idx a b :=
          Finset.sum_congr rfl fun k _ => genInvContract_update_expand G m T A Φ k
      _ = ∑ k : Fin m, ∑ r : Fin m → Fin (genRank G), ∑ l : Fin (genRank G),
            ∑ a : Fin (genRank G),
              genInvContractSummand G m T A Φ k (Function.update r k l) a (r k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun idx _ =>
            Finset.sum_comm (f := fun a b => genInvContractSummand G m T A Φ k idx a b)]
          exact sum_update_bij m k (fun idx b => ∑ a : Fin (genRank G),
            genInvContractSummand G m T A Φ k idx a b)
      _ = ∑ r : Fin m → Fin (genRank G), ∑ k : Fin m, ∑ l : Fin (genRank G),
            ∑ a : Fin (genRank G),
              genInvContractSummand G m T A Φ k (Function.update r k l) a (r k) :=
          Finset.sum_comm (f := fun k r => ∑ l : Fin (genRank G),
            ∑ a : Fin (genRank G),
              genInvContractSummand G m T A Φ k (Function.update r k l) a (r k))
      _ = ∑ r : Fin m → Fin (genRank G), ∑ k : Fin m, ∑ a : Fin (genRank G),
            ∑ l : Fin (genRank G),
              genInvContractSummand G m T A Φ k (Function.update r k l) a (r k) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          exact Finset.sum_comm (f := fun l a => genInvContractSummand G m T A Φ k
            (Function.update r k l) a (r k))
      _ = ∑ r : Fin m → Fin (genRank G), ∑ a : Fin (genRank G),
            ∑ k : Fin m, ∑ l : Fin (genRank G),
              genInvContractSummand G m T A Φ k (Function.update r k l) a (r k) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_comm (f := fun k a => ∑ l : Fin (genRank G),
            genInvContractSummand G m T A Φ k (Function.update r k l) a (r k))
  rw [key]
  refine Finset.sum_eq_zero fun r _ => ?_
  refine Finset.sum_eq_zero fun a _ => ?_
  have hnorm : ∀ (k : Fin m) (l : Fin (genRank G)),
      genInvContractSummand G m T A Φ k (Function.update r k l) a (r k)
        = (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
            ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ)) •
            (A (genE G a) * (Φ k (genE G (r k)) *
              ∏ j ∈ Finset.univ.erase k, Φ j (genE G (if j = k then l else r j)))) := by
    intro k l
    simp only [genInvContractSummand, Function.update_apply, if_true]
  have hmerge : ∀ (k : Fin m) (l : Fin (genRank G)),
      genInvContractSummand G m T A Φ k (Function.update r k l) a (r k)
        = (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
            ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ)) •
            (A (genE G a) * ∏ j : Fin m, Φ j (genE G (r j))) := by
    intro k l
    have hp : ∏ j ∈ Finset.univ.erase k, Φ j (genE G (if j = k then l else r j))
        = ∏ j ∈ Finset.univ.erase k, Φ j (genE G (r j)) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hnorm k l, hp,
      Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun (j : Fin m) => Φ j (genE G (r j))) (Finset.mem_univ k)]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hmerge k l]
  have hpull1 : ∀ k : Fin m, (∑ l : Fin (genRank G),
      (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
        ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ)) •
        (A (genE G a) * ∏ j : Fin m, Φ j (genE G (r j))))
    = (∑ l : Fin (genRank G),
        (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
          ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ))) •
      (A (genE G a) * ∏ j : Fin m, Φ j (genE G (r j))) :=
    fun _ => (Finset.sum_smul).symm
  have hpull2 : (∑ k : Fin m, (∑ l : Fin (genRank G),
        (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
          ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ))) •
      (A (genE G a) * ∏ j : Fin m, Φ j (genE G (r j))))
    = (∑ k : Fin m, ∑ l : Fin (genRank G),
        (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
          ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ))) •
      (A (genE G a) * ∏ j : Fin m, Φ j (genE G (r j))) :=
    (Finset.sum_smul).symm
  have hcoef : ∀ (k : Fin m) (l : Fin (genRank G)),
      (((T fun s => genE G (if s = k then l else r s) : ℝ) : ℂ) *
        ((lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ))
      = (((T fun s => genE G (if s = k then l else r s)) *
          lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ) :=
    fun _ _ => (Complex.ofReal_mul _ _).symm
  have hfold1 : ∀ k : Fin m, (∑ l : Fin (genRank G),
      (((T fun s => genE G (if s = k then l else r s)) *
        lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆ : ℝ) : ℂ))
    = (((∑ l : Fin (genRank G), (T fun s => genE G (if s = k then l else r s)) *
          lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆) : ℝ) : ℂ) :=
    fun _ => (Complex.ofReal_sum _ _).symm
  have hfold2 : (∑ k : Fin m,
      (((∑ l : Fin (genRank G), (T fun s => genE G (if s = k then l else r s)) *
            lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆) : ℝ) : ℂ))
    = (((∑ k : Fin m, ∑ l : Fin (genRank G),
          (T fun s => genE G (if s = k then l else r s)) *
            lieInner G (genE G l) ⁅genE G a, genE G (r k)⁆) : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  refine Eq.trans (Finset.sum_congr rfl fun k _ => hpull1 k) ?_
  refine Eq.trans hpull2 ?_
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hcoef k l,
    Finset.sum_congr rfl fun k _ => hfold1 k, hfold2,
    genLieSum_zero G m T hT r a, Complex.ofReal_zero, zero_smul]

theorem exists_support_mem_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CoordPoly n) {γ : Jet n →₀ ℕ}
    (h : γ ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, γ ∈ (f i).support := by
  rw [MvPolynomial.mem_support_iff, coeff_sum' n γ] at h
  by_contra hcon
  push_neg at hcon
  exact h (Finset.sum_eq_zero fun i hi => MvPolynomial.notMem_support_iff.mp (hcon i hi))

theorem exists_support_mem_smul {n : ℕ} {c : ℂ} {p : CoordPoly n}
    {γ : Jet n →₀ ℕ} (h : γ ∈ (c • p).support) : c ≠ 0 ∧ γ ∈ p.support := by
  have hc : MvPolynomial.coeff γ (c • p) ≠ 0 := MvPolynomial.mem_support_iff.mp h
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hc
  exact ⟨h1, MvPolynomial.mem_support_iff.mpr h2⟩

theorem exists_support_mem_mul {n : ℕ} {p q : CoordPoly n}
    {γ : Jet n →₀ ℕ} (h : γ ∈ (p * q).support) :
    ∃ x y, x ∈ p.support ∧ y ∈ q.support ∧ x + y = γ := by
  have hc : MvPolynomial.coeff γ (p * q) ≠ 0 := MvPolynomial.mem_support_iff.mp h
  rw [MvPolynomial.coeff_mul] at hc
  have hex : ∃ x ∈ Finset.antidiagonal γ,
      MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hc (Finset.sum_eq_zero fun x hx => by rw [hcon x hx])
  obtain ⟨x, hx, hne⟩ := hex
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  exact ⟨x.1, x.2, MvPolynomial.mem_support_iff.mpr h1, MvPolynomial.mem_support_iff.mpr h2,
    Finset.mem_antidiagonal.mp hx⟩

theorem wtE_prod_support {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CoordPoly n) (w : ι → ℕ) :
    (∀ i ∈ s, ∀ δ ∈ (f i).support, wtE δ = w i) →
    ∀ γ ∈ (∏ i ∈ s, f i).support, wtE γ = ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro _ γ hγ
    rw [Finset.prod_empty] at hγ
    have h9 : γ ∈ (MvPolynomial.C (1 : ℂ) : CoordPoly n).support := hγ
    rw [MvPolynomial.support_C] at h9
    simp at h9
    subst h9
    rw [wtE_zero, Finset.sum_empty]
  | insert i s hi ih =>
    intro h γ hγ
    rw [Finset.prod_insert hi] at hγ
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_support_mem_mul hγ
    have hw1 := h i (Finset.mem_insert_self i s) x hx
    have hw2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) y hy
    rw [← hxy, wtE_add, hw1, hw2, Finset.sum_insert hi]

theorem support_X {n : ℕ} (w : Jet n) :
    (MvPolynomial.X w : CoordPoly n).support = {Finsupp.single w 1} := by
  have h1 : (MvPolynomial.X w : CoordPoly n) = MvPolynomial.monomial (Finsupp.single w 1) 1 := rfl
  rw [h1, MvPolynomial.support_monomial]
  simp

theorem wtE_single_zero {n : ℕ} (μ : Fin 4) (b : Fin n) :
    wtE (Finsupp.single (μ, b, (0 : Fin 4 → ℕ)) 1) = 1 := by
  rw [wtE_single, one_mul]
  show 1 + ∑ ρ : Fin 4, (0 : Fin 4 → ℕ) ρ = 1
  simp

theorem single_zero_ne {n : ℕ} {μ : Fin 4} {a b : Fin n} (hab : a ≠ b) :
    Finsupp.single (μ, a, (0 : Fin 4 → ℕ)) 1 ≠ Finsupp.single (μ, b, (0 : Fin 4 → ℕ)) 1 := by
  intro hcc
  rw [Finsupp.single_eq_single_iff] at hcc
  rcases hcc with ⟨h1, -⟩ | ⟨h0, -⟩
  · exact hab (congrArg (fun t : Fin 4 × Fin n × (Fin 4 → ℕ) => t.2.1) h1)
  · exact absurd h0 (by norm_num)

theorem AcoordL_ne_zero (μ : Fin 4) (X : LieCarrier G) (b : Fin (genRank G))
    (hb : ((genBasis G).repr X b : ℝ) ≠ 0) : (AcoordL G μ) X ≠ 0 := by
  intro h0
  have h1 : MvPolynomial.coeff (Finsupp.single (μ, b, (0 : Fin 4 → ℕ)) 1)
      ((AcoordL G μ) X) = (((genBasis G).repr X b : ℝ) : ℂ) := by
    have hA := AcoordL_apply G μ X
    have hcs := coeff_sum' (genRank G)
      (Finsupp.single (μ, b, (0 : Fin 4 → ℕ)) 1) Finset.univ
      (fun (a : Fin (genRank G)) => (((genBasis G).repr X a : ℝ) : ℂ) •
        (MvPolynomial.X (μ, a, 0) : CoordPoly (genRank G)))
    rw [hA, hcs]
    refine Eq.trans (Finset.sum_eq_single b
      (fun a _ ha => by
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X', if_neg (single_zero_ne ha), smul_zero])
      (fun hcon => absurd (Finset.mem_univ b) hcon)) ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X', if_pos rfl, smul_eq_mul, mul_one]
  rw [h0, MvPolynomial.coeff_zero] at h1
  exact hb (Complex.ofReal_eq_zero.mp h1.symm)

theorem wtE_deriv_support (μ ν : Fin 4) (X : LieCarrier G) :
    ∀ δ ∈ (coordDeriv μ ((AcoordL G ν) X : CoordPoly (genRank G))).support, wtE δ = 2 := by
  intro δ hδ
  have hA : coordDeriv μ ((AcoordL G ν) X)
      = ∑ a : Fin (genRank G), (((genBasis G).repr X a : ℝ) : ℂ) •
          (MvPolynomial.X (ν, a, shiftJet μ 0) : CoordPoly (genRank G)) := by
    rw [AcoordL_apply, map_sum (coordDeriv μ)
      (fun a => (((genBasis G).repr X a : ℝ) : ℂ) •
        (MvPolynomial.X (ν, a, 0) : CoordPoly (genRank G))) Finset.univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, coordDeriv_jet]
  rw [hA] at hδ
  obtain ⟨a, _, ha⟩ := exists_support_mem_sum Finset.univ
    (fun a => (((genBasis G).repr X a : ℝ) : ℂ) •
      (MvPolynomial.X (ν, a, shiftJet μ 0) : CoordPoly (genRank G))) hδ
  obtain ⟨_, hmem⟩ := exists_support_mem_smul ha
  rw [support_X (ν, a, shiftJet μ 0)] at hmem
  simp only [Finset.mem_singleton] at hmem
  subst hmem
  exact wtE_shift_single G μ ν a

theorem wtE_brk_support (μ ν : Fin 4) (X : LieCarrier G) :
    ∀ δ ∈ ((genBrk G (AcoordL G μ) (AcoordL G ν)) X).support, wtE δ = 2 := by
  intro δ hδ
  rw [genBrk_apply] at hδ
  obtain ⟨i, _, hi⟩ := exists_support_mem_sum Finset.univ
    (fun i => ∑ j : Fin (genRank G),
      ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
        ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j))) hδ
  obtain ⟨j, _, hj⟩ := exists_support_mem_sum Finset.univ
    (fun j => ((lieInner G X ⁅genE G i, genE G j⁆ : ℝ) : ℂ) •
      ((AcoordL G μ) (genE G i) * (AcoordL G ν) (genE G j))) hi
  obtain ⟨_, hmem⟩ := exists_support_mem_smul hj
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_support_mem_mul hmem
  obtain ⟨b, _, hb⟩ := exists_support_mem_sum Finset.univ
    (fun a => (((genBasis G).repr (genE G i) a : ℝ) : ℂ) •
      (MvPolynomial.X (μ, a, 0) : CoordPoly (genRank G))) hx
  obtain ⟨c, _, hcy⟩ := exists_support_mem_sum Finset.univ
    (fun a => (((genBasis G).repr (genE G j) a : ℝ) : ℂ) •
      (MvPolynomial.X (ν, a, 0) : CoordPoly (genRank G))) hy
  obtain ⟨_, hxm⟩ := exists_support_mem_smul hb
  obtain ⟨_, hym⟩ := exists_support_mem_smul hcy
  rw [support_X (μ, b, 0)] at hxm
  rw [support_X (ν, c, 0)] at hym
  simp only [Finset.mem_singleton] at hxm hym
  have hwx : wtE x = 1 := by rw [hxm]; exact wtE_single_zero μ b
  have hwy : wtE y = 1 := by rw [hym]; exact wtE_single_zero ν c
  rw [← hxy, wtE_add, hwx, hwy]

theorem wtE_F0_support (μ ν : Fin 4) (X : LieCarrier G) {γ : Jet (genRank G) →₀ ℕ}
    (hγ : γ ∈ ((genF0 G (AcoordL G) μ ν) X).support) : wtE γ = 2 := by
  have hc := MvPolynomial.mem_support_iff.mp hγ
  rw [genF0, LinearMap.add_apply, LinearMap.sub_apply, genDeriv_apply, genDeriv_apply,
    MvPolynomial.coeff_add, MvPolynomial.coeff_sub] at hc
  by_cases h1 : MvPolynomial.coeff γ (coordDeriv μ ((AcoordL G ν) X)) = 0
  · by_cases h2 : MvPolynomial.coeff γ (coordDeriv ν ((AcoordL G μ) X)) = 0
    · rw [h1, h2, sub_zero, zero_add] at hc
      exact wtE_brk_support G μ ν X γ (MvPolynomial.mem_support_iff.mpr hc)
    · exact wtE_deriv_support G ν μ X γ (MvPolynomial.mem_support_iff.mpr h2)
  · exact wtE_deriv_support G μ ν X γ (MvPolynomial.mem_support_iff.mpr h1)

theorem classicalDim_prod_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CoordPoly n) :
    classicalDim n (∏ i ∈ s, f i) ≤ ∑ i ∈ s, classicalDim n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using classicalDim_one n
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact le_trans (classicalDim_mul_le n _ _) (Nat.add_le_add (le_refl _) ih)

theorem genInvContract_dim_le (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (Φ : Fin m → genAmb G) :
    classicalDim (genRank G) (genInvContract G m T Φ) ≤ ∑ k : Fin m, genDim G (Φ k) := by
  rw [genInvContract_apply G m T]
  refine le_trans (classicalDim_sum_le Finset.univ
    (fun (idx : Fin m → Fin (genRank G)) =>
      ((T fun k => genE G (idx k) : ℝ) : ℂ) •
      ∏ j : Fin m, Φ j (genE G (idx j)))) (Finset.sup_le fun idx _ => ?_)
  by_cases hc : ((T fun k => genE G (idx k) : ℝ) : ℂ) = 0
  · rw [hc, zero_smul, classicalDim_zero]; exact Nat.zero_le _
  · rw [classicalDim_smul (genRank G) hc]
    refine le_trans (classicalDim_prod_le Finset.univ (fun j => Φ j (genE G (idx j)))) ?_
    exact Finset.sum_le_sum fun j _ => genDim_ge G (Φ j) (genE G (idx j))

theorem genInvContract_F_dim (m : ℕ)
    (T : MultilinearMap ℝ (fun _ : Fin m => LieCarrier G) ℝ)
    (μ ν : Fin m → Fin 4)
    (hnez : genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k)) ≠ 0) :
    classicalDim (genRank G)
      (genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k))) = 2 * m := by
  classical
  have key : ∀ γ ∈ (genInvContract G m T
      (fun k => genF0 G (AcoordL G) (μ k) (ν k))).support, wtE γ = 2 * m := by
    intro γ hγ
    have hc : MvPolynomial.coeff γ (genInvContract G m T
        (fun k => genF0 G (AcoordL G) (μ k) (ν k))) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hγ
    rw [genInvContract_apply G m T] at hc
    have hmem : γ ∈ (∑ idx : Fin m → Fin (genRank G),
        ((T fun k => genE G (idx k) : ℝ) : ℂ) •
          ∏ j : Fin m, (genF0 G (AcoordL G) (μ j) (ν j)) (genE G (idx j))).support :=
      MvPolynomial.mem_support_iff.mpr hc
    obtain ⟨idx, _, hci⟩ := exists_support_mem_sum Finset.univ
      (fun (idx : Fin m → Fin (genRank G)) =>
        ((T fun k => genE G (idx k) : ℝ) : ℂ) •
        ∏ j : Fin m, (genF0 G (AcoordL G) (μ j) (ν j)) (genE G (idx j))) hmem
    obtain ⟨_, hmem2⟩ := exists_support_mem_smul hci
    have hw := wtE_prod_support Finset.univ
      (fun (j : Fin m) => (genF0 G (AcoordL G) (μ j) (ν j)) (genE G (idx j)))
      (fun _ => 2)
      (fun (j : Fin m) _ δ hδ => wtE_F0_support G (μ j) (ν j) (genE G (idx j)) hδ)
      γ hmem2
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hw
    omega
  refine le_antisymm ?_ ?_
  · have hcd : classicalDim (genRank G)
        (genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k)))
        = (genInvContract G m T (fun k => genF0 G (AcoordL G) (μ k) (ν k))).support.sup
            (fun β => wtE β) := rfl
    rw [hcd]
    exact Finset.sup_le fun γ hγ => by rw [key γ hγ]
  · obtain ⟨γ, hγ, hw⟩ := exists_weight_top (genRank G) hnez
    rw [← hw]
    exact (key γ hγ).symm.le

end InvContractLayer

/-! ### 9. Generated Differential Lie Subalgebra `genLieGen G` -/

section LieGenLayer

variable (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

def genLieClosedSet : Set (Submodule ℂ (genAmb G)) :=
  {S | (∀ μ ν : Fin 4, genF0 G (AcoordL G) μ ν ∈ S) ∧
    (∀ μ : Fin 4, ∀ Φ ∈ S, genCovC G μ Φ ∈ S) ∧
    (∀ A B : genAmb G, A ∈ S → B ∈ S → genBrk G A B ∈ S)}

noncomputable def genLieGen : Submodule ℂ (genAmb G) :=
  sInf (genLieClosedSet G)

theorem mem_genLieGen_iff (Φ : genAmb G) :
    Φ ∈ genLieGen G ↔ ∀ S ∈ genLieClosedSet G, Φ ∈ S := by
  simp only [genLieGen, Submodule.mem_sInf]

theorem genF0_mem_genLieGen (μ ν : Fin 4) :
    genF0 G (AcoordL G) μ ν ∈ genLieGen G := by
  simp only [genLieGen, Submodule.mem_sInf, genLieClosedSet, Set.mem_setOf_eq]
  intro S hS; exact hS.1 μ ν

theorem genCovC_mem_genLieGen (μ : Fin 4) (Φ : genAmb G) (h : Φ ∈ genLieGen G) :
    genCovC G μ Φ ∈ genLieGen G := by
  simp only [genLieGen, Submodule.mem_sInf, genLieClosedSet, Set.mem_setOf_eq] at h ⊢
  exact fun S hS => hS.2.1 μ Φ (h S hS)

theorem genBrk_mem_genLieGen (A B : genAmb G) (hA : A ∈ genLieGen G) (hB : B ∈ genLieGen G) :
    genBrk G A B ∈ genLieGen G := by
  simp only [genLieGen, Submodule.mem_sInf, genLieClosedSet, Set.mem_setOf_eq] at hA hB ⊢
  exact fun S hS => hS.2.2 A B (hA S hS) (hB S hS)

theorem genLieGen_minimal {S : Submodule ℂ (genAmb G)}
    (hF : ∀ μ ν : Fin 4, genF0 G (AcoordL G) μ ν ∈ S)
    (hD : ∀ μ : Fin 4, ∀ Φ ∈ S, genCovC G μ Φ ∈ S)
    (hB : ∀ A B : genAmb G, A ∈ S → B ∈ S → genBrk G A B ∈ S) :
    genLieGen G ≤ S :=
  sInf_le (Set.mem_setOf.mpr ⟨hF, hD, hB⟩)

def genF0_carrier (μ ν : Fin 4) : genLieGen G :=
  ⟨genF0 G (AcoordL G) μ ν, genF0_mem_genLieGen G μ ν⟩

def genLieGenComp (Φ : genLieGen G) : LieCarrier G →ₗ[ℝ] CoordPoly (genRank G) :=
  genLieComp G Φ

theorem genLieGenComp_apply (Φ : genLieGen G) (X : LieCarrier G) :
    (genLieGenComp G Φ) X = (Φ : genAmb G) X := rfl

theorem genLieGenComp_injective : Function.Injective (genLieGenComp G) := by
  intro A B hAB
  exact Subtype.ext hAB

theorem genF0_carrier_apply (μ ν : Fin 4) (X : LieCarrier G) :
    (genLieGenComp G (genF0_carrier G μ ν)) X = (genF0 G (AcoordL G) μ ν) X := rfl

theorem genF0_carrier_antisymm (μ ν : Fin 4) (X : LieCarrier G) :
    (genLieGenComp G (genF0_carrier G μ ν)) X = - (genLieGenComp G (genF0_carrier G ν μ)) X := by
  rw [genF0_carrier_apply, genF0_carrier_apply, genF0_antisymm G]
  rfl

theorem genLieGen_covDeriv_mem (μ : Fin 4) (Φ : genLieGen G) :
    genCovC G μ (Φ : genAmb G) ∈ genLieGen G :=
  genCovC_mem_genLieGen G μ (Φ : genAmb G) Φ.property

set_option maxHeartbeats 10000000 in
def genLieGenCovDeriv (μ : Fin 4) : genLieGen G →ₗ[ℂ] genLieGen G where
  toFun Φ := ⟨genCovC G μ (Φ : genAmb G), genLieGen_covDeriv_mem G μ Φ⟩
  map_add' Φ Ψ := by
    ext
    simp only [Submodule.coe_add, Submodule.coe_mk, map_add]
  map_smul' c Φ := by
    ext
    simp only [Submodule.coe_smul, Submodule.coe_mk, map_smul, RingHom.id_apply]

theorem genLieGenCovDeriv_apply (μ : Fin 4) (Φ : genLieGen G) :
    ((genLieGenCovDeriv G μ) Φ : genAmb G) = genCovC G μ (Φ : genAmb G) := rfl

theorem genLieGen_brk_mem (A B : genLieGen G) :
    genBrk G (A : genAmb G) (B : genAmb G) ∈ genLieGen G :=
  genBrk_mem_genLieGen G (A : genAmb G) (B : genAmb G) A.property B.property

set_option maxHeartbeats 10000000 in
def genLieGenBrkElt (A B : genLieGen G) : genLieGen G :=
  ⟨genBrk G (A : genAmb G) (B : genAmb G), genLieGen_brk_mem G A B⟩

instance genLieGenBracket : Bracket (genLieGen G) (genLieGen G) :=
  ⟨genLieGenBrkElt G⟩

theorem genLieGenBracket_apply (A B : genLieGen G) :
    ((⁅A, B⁆ : genLieGen G) : genAmb G) = genBrk G (A : genAmb G) (B : genAmb G) := rfl

set_option maxHeartbeats 10000000 in
theorem genDim_carrier_covDeriv_le (μ : Fin 4) (Φ : genLieGen G) :
    genDim G (genLieGenCovDeriv G μ Φ) ≤ genDim G Φ + 1 :=
  genDim_covC_le G μ (Φ : genAmb G)

set_option maxHeartbeats 10000000 in
theorem genDim_carrier_covDeriv (μ : Fin 4) (Φ : genLieGen G)
    (hcv : (genLieGenCovDeriv G μ Φ : genAmb G) ≠ 0) :
    genDim G (genLieGenCovDeriv G μ Φ) = genDim G Φ + 1 :=
  genDim_covC G μ (Φ : genAmb G) hcv

end LieGenLayer

end

end Judge.DeepMindGeneralCurvBase
