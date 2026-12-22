module

/-
Bilinear two-point kernel with the cone singularity.

The record field `wightman_two_point` for the general-G curvature algebra is
realized by the coefficient-pairing kernel

  W2(P, Q)(z) = ∑_{β ∈ supp P ∪ supp Q} coeff P β * coeff Q β * dmk (wtE β) γ_G z,

which is ℂ-bilinear in (P, Q) (as the smeared-field ℂ-linearity requires) and
translation-invariant with the exact cone homogeneity.  For the AF pair
(conj P, P) the coefficients pair as conj(coeff P β) * coeff P β = ‖coeff‖²,
and the ray limit at exponent 2·dim P collapses the finite support sum to the
degree-slice quad form: the surviving terms are exactly the top-weight
monomials, giving `genUvCoeffH P / (-η(x,x))^{dim P}` through the
normalization `γ_G = genUvCoeff (tr_F_sq) / genQuadForm (tr_F_sq)`.
-/
import Judge.DeepMindGeneralCurv
import Judge.DeepMindConeKernel

open scoped Real ENNReal ComplexConjugate
open DMYangMills Judge.DeepMindGeneralCurvOps Judge.DeepMindGeneralCurvBase
  Judge.DeepMindCurvCoord

namespace DMYangMills

section Bilin

variable {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]

/-- Normalization scale of the bilinear cone kernel: the pinned `tr_F_sq` UV
coefficient divided by the degree-slice quad form of `tr_F_sq`. -/
noncomputable def bilinScale (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : ℝ :=
  genUvCoeff G (genTrFSq G) / genQuadForm G (genTrFSq G)

theorem bilinScale_pos (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : 0 < bilinScale G :=
  div_pos (genUvCoeff_pos G (genTrFSq G))
    (genQuadForm_pos G (genTrFSq G) (genTrFSq_ne_zero G))

/-- The ℂ-bilinear two-point kernel: coefficient pairing weighted by the cone
kernel at the monomial weight. -/
noncomputable def bilinW (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] (P Q : genObs G) (z : MinkowskiSpace) : ℂ :=
  ∑ β ∈ P.val.support ∪ Q.val.support,
    (P : genPoly G).coeff β * (Q : genPoly G).coeff β * dmk (wtE β) (bilinScale G) z

/-- The coefficient of the conjugate polynomial is the conjugated coefficient. -/
theorem bilinW_conj_coeff (P : genObs G) (β : Jet (genRank G) →₀ ℕ) :
    ((genObsConj G P : genObs G) : genPoly G).coeff β
      = (starRingEnd ℂ) ((P : genPoly G).coeff β) := by
  have hcoe : ((genObsConj G P : genObs G) : genPoly G) = genConj G (P : genPoly G) := rfl
  rw [hcoe, genConj]
  exact MvPolynomial.coeff_map _ _ _

/-- Conjugation preserves the support. -/
theorem bilinW_support_conj (P : genObs G) :
    ((genObsConj G P : genObs G) : genPoly G).support = (P : genPoly G).support := by
  have key : ∀ a : ℂ, (starRingEnd ℂ) a ≠ 0 ↔ a ≠ 0 := by
    intro a
    constructor
    · intro h h0
      rw [h0] at h
      simp at h
    · intro h h0
      have h1 : (starRingEnd ℂ) ((starRingEnd ℂ) a) = 0 := by rw [h0]; simp
      have h2 : (starRingEnd ℂ) ((starRingEnd ℂ) a) = a := starRingEnd_self_apply _
      rw [h2] at h1
      exact h h1
  ext β
  simp only [MvPolynomial.mem_support_iff, bilinW_conj_coeff]
  exact key _

/-- Extension lemma: the defining sum may be taken over any finite index set
containing both supports, since terms outside the supports vanish. -/
theorem bilinW_ext {P Q : genObs G} {z : MinkowskiSpace}
    (U : Finset (Jet (genRank G) →₀ ℕ))
    (hU : P.val.support ∪ Q.val.support ⊆ U) :
    bilinW G P Q z
      = ∑ β ∈ U, (P : genPoly G).coeff β * (Q : genPoly G).coeff β
          * dmk (wtE β) (bilinScale G) z := by
  refine Finset.sum_subset hU ?_
  intro β _ hnot
  have hβ : β ∉ P.val.support ∪ Q.val.support := hnot
  simp only [Finset.mem_union, MvPolynomial.mem_support_iff, not_or, not_not] at hβ
  rw [hβ.1, hβ.2]
  ring

/-- Additivity of the kernel in the first slot. -/
theorem bilinW_add_left (P₁ P₂ Q : genObs G) (z : MinkowskiSpace) :
    bilinW G (P₁ + P₂) Q z = bilinW G P₁ Q z + bilinW G P₂ Q z := by
  have hbig : (P₁ + P₂).val.support ⊆ P₁.val.support ∪ P₂.val.support := fun _ hβ =>
    MvPolynomial.support_add hβ
  have e1 : bilinW G (P₁ + P₂) Q z
      = ∑ β ∈ P₁.val.support ∪ P₂.val.support ∪ Q.val.support,
          ((P₁ : genPoly G).coeff β + (P₂ : genPoly G).coeff β)
            * (Q : genPoly G).coeff β * dmk (wtE β) (bilinScale G) z := by
    refine (bilinW_ext _ ?_).trans (Finset.sum_congr rfl fun β _ => ?_)
    · intro β hβ
      rcases Finset.mem_union.mp hβ with h | h
      · exact Finset.mem_union_left _ (hbig h)
      · exact Finset.mem_union_right _ h
    · rw [Subalgebra.coe_add (genObs G) P₁ P₂,
        MvPolynomial.coeff_add _ (P₁ : genPoly G) (P₂ : genPoly G)]
  rw [e1]
  have hsplit : ∑ β ∈ P₁.val.support ∪ P₂.val.support ∪ Q.val.support,
      ((P₁ : genPoly G).coeff β + (P₂ : genPoly G).coeff β)
        * (Q : genPoly G).coeff β * dmk (wtE β) (bilinScale G) z
      = ∑ β ∈ P₁.val.support ∪ P₂.val.support ∪ Q.val.support,
          ((P₁ : genPoly G).coeff β * (Q : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z
            + (P₂ : genPoly G).coeff β * (Q : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z) :=
    Finset.sum_congr rfl fun β _ => by ring
  rw [hsplit, Finset.sum_add_distrib]
  have e2 : ∑ β ∈ P₁.val.support ∪ P₂.val.support ∪ Q.val.support,
      (P₁ : genPoly G).coeff β * (Q : genPoly G).coeff β
        * dmk (wtE β) (bilinScale G) z
      = bilinW G P₁ Q z := by
    refine (bilinW_ext _ ?_).symm
    intro β hβ
    rcases Finset.mem_union.mp hβ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have e3 : ∑ β ∈ P₁.val.support ∪ P₂.val.support ∪ Q.val.support,
      (P₂ : genPoly G).coeff β * (Q : genPoly G).coeff β
        * dmk (wtE β) (bilinScale G) z
      = bilinW G P₂ Q z := by
    refine (bilinW_ext _ ?_).symm
    intro β hβ
    rcases Finset.mem_union.mp hβ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  rw [e2, e3]

/-- Additivity of the kernel in the second slot. -/
theorem bilinW_add_right (P Q₁ Q₂ : genObs G) (z : MinkowskiSpace) :
    bilinW G P (Q₁ + Q₂) z = bilinW G P Q₁ z + bilinW G P Q₂ z := by
  have hbig : (Q₁ + Q₂).val.support ⊆ Q₁.val.support ∪ Q₂.val.support := fun _ hβ =>
    MvPolynomial.support_add hβ
  have e1 : bilinW G P (Q₁ + Q₂) z
      = ∑ β ∈ P.val.support ∪ Q₁.val.support ∪ Q₂.val.support,
          (P : genPoly G).coeff β
            * ((Q₁ : genPoly G).coeff β + (Q₂ : genPoly G).coeff β)
            * dmk (wtE β) (bilinScale G) z := by
    refine (bilinW_ext _ ?_).trans (Finset.sum_congr rfl fun β _ => ?_)
    · intro β hβ
      rcases Finset.mem_union.mp hβ with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · rcases Finset.mem_union.mp (hbig h) with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ h'
    · rw [Subalgebra.coe_add (genObs G) Q₁ Q₂,
        MvPolynomial.coeff_add _ (Q₁ : genPoly G) (Q₂ : genPoly G)]
  rw [e1]
  have hsplit : ∑ β ∈ P.val.support ∪ Q₁.val.support ∪ Q₂.val.support,
      (P : genPoly G).coeff β
        * ((Q₁ : genPoly G).coeff β + (Q₂ : genPoly G).coeff β)
        * dmk (wtE β) (bilinScale G) z
      = ∑ β ∈ P.val.support ∪ Q₁.val.support ∪ Q₂.val.support,
          ((P : genPoly G).coeff β * (Q₁ : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z
            + (P : genPoly G).coeff β * (Q₂ : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z) :=
    Finset.sum_congr rfl fun β _ => by ring
  rw [hsplit, Finset.sum_add_distrib]
  have e2 : ∑ β ∈ P.val.support ∪ Q₁.val.support ∪ Q₂.val.support,
      (P : genPoly G).coeff β * (Q₁ : genPoly G).coeff β
        * dmk (wtE β) (bilinScale G) z
      = bilinW G P Q₁ z := by
    refine (bilinW_ext _ ?_).symm
    intro β hβ
    rcases Finset.mem_union.mp hβ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have e3 : ∑ β ∈ P.val.support ∪ Q₁.val.support ∪ Q₂.val.support,
      (P : genPoly G).coeff β * (Q₂ : genPoly G).coeff β
        * dmk (wtE β) (bilinScale G) z
      = bilinW G P Q₂ z := by
    refine (bilinW_ext _ ?_).symm
    intro β hβ
    rcases Finset.mem_union.mp hβ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  rw [e2, e3]

/-- Homogeneity of the kernel in the first slot. -/
theorem bilinW_smul_left (c : ℂ) (P Q : genObs G) (z : MinkowskiSpace) :
    bilinW G (c • P) Q z = c * bilinW G P Q z := by
  by_cases hc : c = 0
  · subst hc
    have hsup : ((0 : ℂ) • P : genObs G).val.support = ∅ := by
      rw [Subalgebra.coe_smul, zero_smul]
      simp
    rw [bilinW, hsup]
    simp
  · have hcoe : ((c • P : genObs G) : genPoly G) = c • (P : genPoly G) :=
      Subalgebra.coe_smul _ _ _
    have hsup : (c • (P : genPoly G)).support = (P : genPoly G).support :=
      MvPolynomial.support_smul_eq hc _
    have hcs : ∀ β : Jet (genRank G) →₀ ℕ,
        MvPolynomial.coeff β (c • (P : genPoly G)) * (Q : genPoly G).coeff β
            * dmk (wtE β) (bilinScale G) z
          = c * ((P : genPoly G).coeff β * (Q : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z) := by
      intro β
      rw [MvPolynomial.coeff_smul _ c (P : genPoly G), smul_eq_mul]
      ring
    rw [bilinW, hcoe, hsup, bilinW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => hcs β

/-- Homogeneity of the kernel in the second slot. -/
theorem bilinW_smul_right (c : ℂ) (P Q : genObs G) (z : MinkowskiSpace) :
    bilinW G P (c • Q) z = c * bilinW G P Q z := by
  by_cases hc : c = 0
  · subst hc
    have hsup : ((0 : ℂ) • Q : genObs G).val.support = ∅ := by
      rw [Subalgebra.coe_smul, zero_smul]
      simp
    rw [bilinW, hsup]
    simp
  · have hcoe : ((c • Q : genObs G) : genPoly G) = c • (Q : genPoly G) :=
      Subalgebra.coe_smul _ _ _
    have hsup : (c • (Q : genPoly G)).support = (Q : genPoly G).support :=
      MvPolynomial.support_smul_eq hc _
    have hcs : ∀ β : Jet (genRank G) →₀ ℕ,
        (P : genPoly G).coeff β * MvPolynomial.coeff β (c • (Q : genPoly G))
            * dmk (wtE β) (bilinScale G) z
          = c * ((P : genPoly G).coeff β * (Q : genPoly G).coeff β
              * dmk (wtE β) (bilinScale G) z) := by
      intro β
      rw [MvPolynomial.coeff_smul _ c (Q : genPoly G), smul_eq_mul]
      ring
    rw [bilinW, hcoe, hsup, bilinW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => hcs β

/-- The AF-pair value of the kernel: coefficient-squared cone kernel mass. -/
theorem bilinW_conjP_self (P : genObs G) (z : MinkowskiSpace) :
    bilinW G (genObsConj G P) P z
      = ∑ β ∈ (P : genPoly G).support,
          ((‖(P : genPoly G).coeff β‖ ^ 2 : ℝ) : ℂ) * dmk (wtE β) (bilinScale G) z := by
  have hsupc : ((genObsConj G P : genObs G) : genPoly G).support ∪ (P : genPoly G).support
      = (P : genPoly G).support := by
    rw [bilinW_support_conj, Finset.union_self]
  have hc2 : ∀ x : ℂ, (starRingEnd ℂ) x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold bilinW
  rw [hsupc]
  exact Finset.sum_congr rfl fun β _ => by rw [bilinW_conj_coeff, hc2]


/-!
### The record-level AF instance for the bilinear kernel
-/

/-- Per-term ray power algebra: folding `s^(2d)` into the kernel's
`s^(-2*wtE b)` gives the natural exponent `2d - 2*wtE b`, nonnegative since
`wtE b <= d` on the support. -/
theorem bilinW_ray_term (P : genObs G) (x : MinkowskiSpace) (s : ℝ) (hspos : 0 < s)
    (β : Jet (genRank G) →₀ ℕ) (hβ : β ∈ (P : genPoly G).support) :
    (s:ℝ) ^ (2 * genClassicalDimObs G P) *
        ((‖(P : genPoly G).coeff β‖ ^ 2) * ((s:ℝ) ^ (-(2 * (wtE β : ℤ))) *
          dmkR (wtE β) (bilinScale G) x))
      = (‖(P : genPoly G).coeff β‖ ^ 2) *
        (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
        dmkR (wtE β) (bilinScale G) x := by
  have hne : (s:ℝ) ≠ 0 := ne_of_gt hspos
  have hwt : wtE β ≤ genClassicalDimObs G P := wtE_le_classicalDim (genRank G) hβ
  have hexp : (((2 * genClassicalDimObs G P : ℕ) : ℤ) + (-(2 * (wtE β : ℤ))) : ℤ)
      = (((2 * genClassicalDimObs G P - 2 * wtE β : ℕ) : ℕ) : ℤ) := by
    push_cast
    omega
  have hkey : ((s:ℝ) ^ (2 * genClassicalDimObs G P) *
      (s:ℝ) ^ (-(2 * (wtE β : ℤ))) : ℝ)
      = (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hne, hexp, zpow_natCast]
  calc (s:ℝ) ^ (2 * genClassicalDimObs G P) *
        ((‖(P : genPoly G).coeff β‖ ^ 2) * ((s:ℝ) ^ (-(2 * (wtE β : ℤ))) *
          dmkR (wtE β) (bilinScale G) x))
      = ((s:ℝ) ^ (2 * genClassicalDimObs G P) *
          (s:ℝ) ^ (-(2 * (wtE β : ℤ)))) *
        ((‖(P : genPoly G).coeff β‖ ^ 2) * dmkR (wtE β) (bilinScale G) x) := by ring
    _ = (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
          ((‖(P : genPoly G).coeff β‖ ^ 2) * dmkR (wtE β) (bilinScale G) x) := by rw [hkey]
    _ = (‖(P : genPoly G).coeff β‖ ^ 2) *
        (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
        dmkR (wtE β) (bilinScale G) x := by ring

/-- The record-level AF instance for the bilinear kernel: for the AF pair
`(conj P, P)` the short-distance ray limit collapses the finite support sum to
the degree-slice quad form, giving exactly
`genUvCoeffH P / (-eta(x,x))^{dim P}` through the normalization
`bilinScale G = genUvCoeff (tr_F_sq) / genQuadForm (tr_F_sq)`. -/
theorem bilinW_af_instance (P : genObs G) (x : MinkowskiSpace) (hx : x ≠ 0)
    (hsp : SpacelikeSeparated x 0) (hP : P ≠ 0) (hd : 4 ≤ genClassicalDimObs G P)
    (l1 : MinkowskiSpace → ℂ) (l2 : ℂ)
    (hzero : ∀ s : ℝ, 0 < s → l1 (s • x) * l2 = 0) :
    Filter.Tendsto
      (fun (scale : ℝ) =>
        if h_scale : scale ≠ 0 then
          (scale ^ (2 * genClassicalDimObs G P)) *
            ((-Real.log scale) ^ (genAnomalousExponent G P)) *
            (bilinW G (genObsConj G P) P (scale • x) -
              l1 (scale • x) * l2).re
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (genUvCoeffH G P / ((-minkowskiInner x x) ^ genClassicalDimObs G P))) := by
  have hsp' : minkowskiInner x x < 0 := (spacelike_zero_iff x).mp hsp
  -- the ray identity: the collapsed finite sum, split into the top slice and
  -- the strictly-lower-weight rest
  have heq : ∀ s ∈ Set.Ioi (0:ℝ),
      (if h_scale : (s:ℝ) ≠ 0 then
        (s ^ (2 * genClassicalDimObs G P)) *
          ((-Real.log s) ^ (genAnomalousExponent G P)) *
          (bilinW G (genObsConj G P) P (s • x) -
            l1 (s • x) * l2).re
      else 0)
      = (∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j = genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x
        + ∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j ≠ genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x) := by
    intro s hs
    have hspos : 0 < s := hs
    have hne : s ≠ 0 := ne_of_gt hspos
    rw [dif_pos hne]
    have hγ0 : (-Real.log s) ^ (genAnomalousExponent G P) = 1 := by
      rw [show genAnomalousExponent G P = 0 from rfl, Real.rpow_zero]
    have hzero' : l1 (s • x) * l2 = 0 := hzero s hspos
    rw [hγ0, hzero', sub_zero, mul_one, bilinW_conjP_self]
    -- re of a finite sum, by induction on the index set
    have hresum : ∀ (Sf : Finset (Jet (genRank G) →₀ ℕ))
        (g : (Jet (genRank G) →₀ ℕ) → ℂ),
        ((∑ β ∈ Sf, g β : ℂ)).re = ∑ β ∈ Sf, (g β).re := by
      intro Sf g
      induction Sf using Finset.induction_on with
      | empty => simp
      | insert a Sf' h ih =>
        rw [Finset.sum_insert h, Finset.sum_insert h, Complex.add_re, ih]
    rw [hresum, Finset.mul_sum]
    have hfold : ∑ β ∈ (P : genPoly G).support,
        (s:ℝ) ^ (2 * genClassicalDimObs G P) *
          (((‖(P : genPoly G).coeff β‖ ^ 2 : ℝ) : ℂ) *
            dmk (wtE β) (bilinScale G) (s • x)).re
      = ∑ β ∈ (P : genPoly G).support,
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x :=
      Finset.sum_congr rfl fun β hβ => by
        rw [dmk_coe, ← Complex.ofReal_mul, Complex.ofReal_re,
          dmkR_smul (wtE β) (bilinScale G) s hspos x]
        exact bilinW_ray_term P x s hspos β hβ
    rw [hfold, ← Finset.sum_filter_add_sum_filter_not
      (P : genPoly G).support (fun j => wtE j = genClassicalDimObs G P)
      (fun β => (‖(P : genPoly G).coeff β‖ ^ 2) *
        (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
        dmkR (wtE β) (bilinScale G) x)]
  -- the collapsed-sum limit: top slice constant, lower-weight rest vanishes
  have hpowtend : ∀ k : ℕ, 0 < k →
      Filter.Tendsto (fun s : ℝ => (s:ℝ) ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro k hk
    have h1 : Filter.Tendsto (fun s : ℝ => (s:ℝ) ^ k) (nhds (0:ℝ)) (nhds ((0:ℝ) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto
    rw [zero_pow (ne_of_gt hk)] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto
      (fun s : ℝ => (∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j = genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x
        + ∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j ≠ genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (genQuadForm G P * dmkR (genClassicalDimObs G P) (bilinScale G) x)) := by
    have h1 : Filter.Tendsto
        (fun s : ℝ => ∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j = genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (genQuadForm G P * dmkR (genClassicalDimObs G P) (bilinScale G) x)) := by
      have hconst : ∀ s ∈ Set.Ioi (0:ℝ),
          (∑ β ∈ (P : genPoly G).support.filter
              (fun j => wtE j = genClassicalDimObs G P),
            (‖(P : genPoly G).coeff β‖ ^ 2) *
              (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
              dmkR (wtE β) (bilinScale G) x)
          = genQuadForm G P * dmkR (genClassicalDimObs G P) (bilinScale G) x := by
        intro s hs
        have hper : ∀ β ∈ (P : genPoly G).support.filter
              (fun j => wtE j = genClassicalDimObs G P),
            (‖(P : genPoly G).coeff β‖ ^ 2) *
              (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
              dmkR (wtE β) (bilinScale G) x
            = (‖(P : genPoly G).coeff β‖ ^ 2) *
              dmkR (genClassicalDimObs G P) (bilinScale G) x := by
          intro β hβ
          have hwt' : wtE β = genClassicalDimObs G P := (Finset.mem_filter.mp hβ).2
          rw [hwt']
          simp
        have hstep : ∑ β ∈ (P : genPoly G).support.filter
              (fun j => wtE j = genClassicalDimObs G P),
            (‖(P : genPoly G).coeff β‖ ^ 2) *
              (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
              dmkR (wtE β) (bilinScale G) x
          = (∑ β ∈ (P : genPoly G).support.filter
                (fun j => wtE j = genClassicalDimObs G P),
              (‖(P : genPoly G).coeff β‖ ^ 2)) *
            dmkR (genClassicalDimObs G P) (bilinScale G) x := by
          refine Eq.trans (Finset.sum_congr rfl fun β hβ => hper β hβ) ?_
          exact (Finset.sum_mul _ _ _).symm
        rw [hstep, genQuadForm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hconst s hs).symm
    have h2 : Filter.Tendsto
        (fun s : ℝ => ∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j ≠ genClassicalDimObs G P),
          (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ β ∈ (P : genPoly G).support.filter
            (fun j => wtE j ≠ genClassicalDimObs G P), (0:ℝ))) := by
      refine tendsto_finset_sum _ fun β hβ => ?_
      have hwtle : wtE β ≤ genClassicalDimObs G P :=
        wtE_le_classicalDim (genRank G) (Finset.mem_filter.mp hβ).1
      have hwtlt : wtE β < genClassicalDimObs G P := by
        have hneq : wtE β ≠ genClassicalDimObs G P := (Finset.mem_filter.mp hβ).2
        omega
      have hk : 0 < 2 * genClassicalDimObs G P - 2 * wtE β := by omega
      have hpter : Filter.Tendsto
          (fun s : ℝ => (s:ℝ) ^ (2 * genClassicalDimObs G P - 2 * wtE β))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := hpowtend _ hk
      have hterm : (fun s : ℝ => (‖(P : genPoly G).coeff β‖ ^ 2) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) *
            dmkR (wtE β) (bilinScale G) x)
          = fun s : ℝ => ((‖(P : genPoly G).coeff β‖ ^ 2) *
              dmkR (wtE β) (bilinScale G) x) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)) := by
        funext s
        ring
      rw [hterm]
      have hfin : Filter.Tendsto
          (fun s : ℝ => ((‖(P : genPoly G).coeff β‖ ^ 2) *
              dmkR (wtE β) (bilinScale G) x) *
            (s:ℝ) ^ ((2 * genClassicalDimObs G P - 2 * wtE β : ℕ)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((‖(P : genPoly G).coeff β‖ ^ 2) *
              dmkR (wtE β) (bilinScale G) x) * 0)) :=
        Filter.Tendsto.const_mul _ hpter
      rw [mul_zero] at hfin
      exact hfin
    rw [Finset.sum_const_zero] at h2
    have h3 := Filter.Tendsto.add h1 h2
    rw [add_zero] at h3
    exact h3
  -- final value: Q * dmkR(d, gamma)(x) = genUvCoeffH P / (-eta)^d
  have hval : genQuadForm G P * dmkR (genClassicalDimObs G P) (bilinScale G) x
      = genUvCoeffH G P / ((-minkowskiInner x x) ^ genClassicalDimObs G P) := by
    have hQ0 : genQuadForm G (genTrFSq G) ≠ 0 :=
      ne_of_gt (genQuadForm_pos G (genTrFSq G) (genTrFSq_ne_zero G))
    have heta : (0:ℝ) < -minkowskiInner x x := by linarith
    have hetaNe : (-minkowskiInner x x) ^ genClassicalDimObs G P ≠ 0 := by
      apply pow_ne_zero
      linarith
    have hdmkR : dmkR (genClassicalDimObs G P) (bilinScale G) x
        = bilinScale G * (-minkowskiInner x x) ^ (-((genClassicalDimObs G P : ℕ) : ℤ)) := by
      rw [dmkR_apply, if_pos hsp']
    have hzpow : ((-minkowskiInner x x) ^ (-((genClassicalDimObs G P : ℕ) : ℤ)) : ℝ)
        = 1 / ((-minkowskiInner x x) ^ genClassicalDimObs G P) := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have huv : genUvCoeff G P = genUvCoeff G (genTrFSq G) := rfl
    rw [hdmkR, bilinScale, genUvCoeffH, huv, hzpow]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heq s hs).symm

end Bilin

end DMYangMills
