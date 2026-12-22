module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieAdCont

/-!
# Bridge 13, part 5: the `Ad(G)`-invariant positive-definite form by Haar averaging

This file constructs the bi-invariant inner product on the Lie-algebra carrier of
a compact simple Lie group, the last analytic ingredient before the Killing-form
layer. The construction is the classical averaging argument:

1. `G` carries the Borel sigma-algebra and is compact, so Mathlib's `haarMeasure`
   on `PositiveCompacts.univ` is available and is normalized to a probability
   measure `haarProb`.
2. The probability Haar measure is the unique Haar probability measure, hence
   right-translation invariant even though `G` is non-abelian: the pushforward of
   `haarProb` under right multiplication is again a Haar probability measure, and
   Mathlib's uniqueness theorem for Haar probability measures identifies the two.
3. Fixing any linear coordinates on the finite-dimensional carrier
   `LieCarrier G`, the seed form `seedForm X Y = sum of products of coordinates`
   is symmetric, positive definite and bilinear. Averaging it against
   `haarProb` along the adjoint action produces `avForm`, which is symmetric,
   positive definite (the integrand is everywhere strictly positive by
   injectivity of `adjG g`, continuous on the compact group, so bounded below by
   a strictly positive minimum), bilinear (integral linearity), and
   `Ad(G)`-invariant in both the quadratic and the transport form.

The exported bundle `exists_adInvariant_inner` provides everything the
bracket-invariance and Killing-form layers need.
-/

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieAdCont MeasureTheory Measure
open scoped ENNReal

namespace Judge.DeepMindLieHaar

set_option maxHeartbeats 2000000

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

/-! ### Measure-theoretic structure on `G` -/

instance instMeasurableSpaceG : MeasurableSpace G := borel G

instance instBorelSpaceG : BorelSpace G := ⟨rfl⟩

instance instCompactSpaceG : CompactSpace G := ⟨hG.is_compact⟩

section Measure

/-- `Set.univ` bundled as a `PositiveCompacts`: the whole group is compact with
nonempty interior. -/
noncomputable def univPositiveCompacts (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩

/-- The base Haar measure on the compact group `G`, built from Mathlib's
`Measure.haarMeasure` on the positive compact `univ`. -/
noncomputable abbrev haarBase (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] : Measure G :=
  Measure.haarMeasure (univPositiveCompacts G)

theorem haarBase_mass_pos : 0 < (haarBase G) Set.univ :=
  isOpen_univ.measure_pos (haarBase G) Set.univ_nonempty

theorem haarBase_mass_lt_top : (haarBase G) Set.univ < ∞ :=
  isCompact_univ.measure_lt_top

theorem haarBase_mass_ne : (haarBase G) Set.univ ≠ 0 := ne_of_gt haarBase_mass_pos

theorem haarBase_mass_ne_top : (haarBase G) Set.univ ≠ ∞ := ne_top_of_lt haarBase_mass_lt_top

/-- The normalized Haar probability measure on `G`. -/
noncomputable def haarProb (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] : Measure G :=
  ((haarBase G) Set.univ)⁻¹ • haarBase G

instance instIsHaarMeasureHaarProb : Measure.IsHaarMeasure (haarProb G) :=
  Measure.IsHaarMeasure.smul (haarBase G)
    (ENNReal.inv_ne_zero.mpr haarBase_mass_ne_top) (ENNReal.inv_ne_top.mpr haarBase_mass_ne)

instance instIsProbabilityMeasureHaarProb : MeasureTheory.IsProbabilityMeasure (haarProb G) where
  measure_univ := by
    rw [haarProb, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel haarBase_mass_ne haarBase_mass_ne_top]

private theorem measurable_mul_right (a : G) : Measurable (fun x : G => x * a) :=
  (continuous_mul_right a).measurable

private theorem measurable_mul_left (g : G) : Measurable (fun x : G => g * x) :=
  (continuous_mul_left g).measurable

/-- Right translations of a Haar measure stay Haar measures. This is the
non-abelian core of the layer: the three `IsHaarMeasure` fields are verified for
the pushforward, using that `preimage` under right multiplication is the image
under right multiplication by the inverse, which is a continuous image of a
compact set. -/
private theorem map_mul_right_isHaarMeasure (a : G) (μ : Measure G)
    [hμ : Measure.IsHaarMeasure μ] :
    Measure.IsHaarMeasure (Measure.map (fun x : G => x * a) μ) := by
  haveI hfin : MeasureTheory.IsFiniteMeasureOnCompacts
      (Measure.map (fun x : G => x * a) μ) :=
    ⟨fun K hK => by
      rw [Measure.map_apply (measurable_mul_right a) hK.isClosed.measurableSet]
      have hpre : (fun x : G => x * a) ⁻¹' K = (fun y : G => y * a⁻¹) '' K := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hx
          exact ⟨x * a, hx, by rw [mul_inv_cancel_right]⟩
        · rintro ⟨y, hy, rfl⟩
          rw [show y * a⁻¹ * a = y from by rw [mul_assoc, inv_mul_cancel, mul_one]]
          exact hy
      rw [hpre]
      exact IsCompact.measure_lt_top (hK.image (continuous_mul_right a⁻¹))⟩
  haveI hmul : Measure.IsMulLeftInvariant (Measure.map (fun x : G => x * a) μ) :=
    ⟨fun g => by
      have hcomp : ((fun x : G => g * x) ∘ fun x : G => x * a)
          = (fun x : G => x * a) ∘ fun x : G => g * x := by
        funext x
        simp only [Function.comp_apply]
        rw [mul_assoc]
      rw [Measure.map_map (measurable_mul_left g) (measurable_mul_right a), hcomp,
        ← Measure.map_map (measurable_mul_right a) (measurable_mul_left g),
        Measure.IsMulLeftInvariant.map_mul_left_eq_self g]⟩
  haveI hpos : Measure.IsOpenPosMeasure (Measure.map (fun x : G => x * a) μ) :=
    ⟨fun U hU hne => by
      rw [Measure.map_apply (measurable_mul_right a) hU.measurableSet]
      have hopen : IsOpen ((fun x : G => x * a) ⁻¹' U) :=
        (continuous_mul_right a).isOpen_preimage U hU
      have hne' : ((fun x : G => x * a) ⁻¹' U).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hne
        exact ⟨x₀ * a⁻¹, by
          show x₀ * a⁻¹ * a ∈ U
          rw [mul_assoc, inv_mul_cancel, mul_one]
          exact hx₀⟩
      exact hopen.measure_ne_zero μ hne'⟩
  exact ⟨⟩

/-- The probability Haar measure is invariant under right translations: the
pushforward is again a Haar probability measure, and Mathlib's uniqueness of
Haar probability measures forces equality. -/
theorem haarProb_map_mul_right (a : G) :
    Measure.map (fun x : G => x * a) (haarProb G) = haarProb G := by
  haveI hprob' : MeasureTheory.IsProbabilityMeasure
      (Measure.map (fun x : G => x * a) (haarProb G)) := by
    constructor
    rw [Measure.map_apply (measurable_mul_right a) MeasurableSet.univ, Set.preimage_univ]
    exact MeasureTheory.IsProbabilityMeasure.measure_univ
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Integrals against the probability Haar measure are invariant under right
translation of the integrand. -/
theorem haarProb_integral_mul_right (F : G → ℝ) (hF : Continuous F) (a : G) :
    ∫ g, F (g * a) ∂(haarProb G) = ∫ g, F g ∂(haarProb G) := by
  rw [← MeasureTheory.integral_map (measurable_mul_right a).aemeasurable
    hF.measurable.aestronglyMeasurable, haarProb_map_mul_right a]

end Measure

section Form

/-- A linear basis of the carrier, used to seed the averaging. -/
noncomputable def carrierBasis (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] :
    Module.Basis (Fin (Module.finrank ℝ (LieCarrier G))) ℝ (LieCarrier G) :=
  Module.finBasis ℝ (LieCarrier G)

/-- The seed form: the standard euclidean product in the carrier coordinates. -/
noncomputable def seedForm : LieCarrier G → LieCarrier G → ℝ :=
  fun X Y => ∑ i : Fin (Module.finrank ℝ (LieCarrier G)),
    (carrierBasis G).equivFun X i * (carrierBasis G).equivFun Y i

theorem seedForm_symm (X Y : LieCarrier G) : seedForm X Y = seedForm Y X :=
  Finset.sum_congr rfl fun i _ => mul_comm ((carrierBasis G).equivFun X i)
    ((carrierBasis G).equivFun Y i)

theorem seedForm_add_left (X Y Z : LieCarrier G) :
    seedForm (X + Y) Z = seedForm X Z + seedForm Y Z := by
  unfold seedForm
  simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem seedForm_add_right (X Y Z : LieCarrier G) :
    seedForm X (Y + Z) = seedForm X Y + seedForm X Z := by
  unfold seedForm
  simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem seedForm_smul_left (c : ℝ) (X Y : LieCarrier G) :
    seedForm (c • X) Y = c * seedForm X Y := by
  unfold seedForm
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem seedForm_smul_right (c : ℝ) (X Y : LieCarrier G) :
    seedForm X (c • Y) = c * seedForm X Y := by
  rw [seedForm_symm, seedForm_smul_left, seedForm_symm]

theorem seedForm_nonneg (X : LieCarrier G) : 0 ≤ seedForm X X := by
  unfold seedForm
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem seedForm_self_eq_zero {X : LieCarrier G} (h : seedForm X X = 0) : X = 0 := by
  unfold seedForm at h
  have hz : ∀ i : Fin (Module.finrank ℝ (LieCarrier G)),
      (carrierBasis G).equivFun X i = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < (carrierBasis G).equivFun X i * (carrierBasis G).equivFun X i :=
      mul_self_pos.mpr hne
    have hle := Finset.single_le_sum
      (f := fun j : Fin (Module.finrank ℝ (LieCarrier G)) =>
        (carrierBasis G).equivFun X j * (carrierBasis G).equivFun X j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact absurd (hle.trans h.le) (not_le.mpr hpos)
  have hvec : (carrierBasis G).equivFun X = 0 := funext hz
  have hEq : (carrierBasis G).equivFun X = (carrierBasis G).equivFun 0 := by
    rw [hvec, map_zero]
  exact (carrierBasis G).equivFun.injective hEq

theorem seedForm_posDef {X : LieCarrier G} (hX : X ≠ 0) : 0 < seedForm X X := by
  by_contra hcon
  exact hX (seedForm_self_eq_zero (le_antisymm (not_lt.mp hcon) (seedForm_nonneg X)))

theorem continuous_equivFun_coord (i : Fin (Module.finrank ℝ (LieCarrier G))) :
    Continuous (fun W : LieCarrier G => (carrierBasis G).equivFun W i) := by
  have heq : (fun W : LieCarrier G => (carrierBasis G).equivFun W i)
      = (carrierBasis G).coord i := by
    funext W
    simp
  rw [heq]
  exact LinearMap.continuous_of_finiteDimensional ((carrierBasis G).coord i)

/-- The integrand `g ↦ seedForm (adjG g X) (adjG g Y)` is continuous on `G`:
a finite sum of products of continuous coordinate functions. -/
theorem continuous_seedForm_comp (X Y : LieCarrier G) :
    Continuous (fun g : G => seedForm (adjG g X) (adjG g Y)) := by
  have heq : (fun g : G => seedForm (adjG g X) (adjG g Y))
      = fun g : G => ∑ i : Fin (Module.finrank ℝ (LieCarrier G)),
        (carrierBasis G).equivFun (adjG g X) i * (carrierBasis G).equivFun (adjG g Y) i := rfl
  rw [heq]
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_equivFun_coord i).comp (continuous_adjG X)).mul
    ((continuous_equivFun_coord i).comp (continuous_adjG Y))

private theorem integrable_of_continuous_haarProb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : G → E} (hf : Continuous f) :
    MeasureTheory.Integrable f (haarProb G) := by
  refine ⟨hf.aestronglyMeasurable_of_compactSpace, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MeasureTheory.HasFiniteIntegral.of_bounded
    (by filter_upwards with a using hC a (Set.mem_univ a))

private theorem integrable_seedForm_comp (X Y : LieCarrier G) :
    MeasureTheory.Integrable (fun g : G => seedForm (adjG g X) (adjG g Y)) (haarProb G) :=
  integrable_of_continuous_haarProb (continuous_seedForm_comp X Y)

/-- The averaged form: the seed form averaged against the probability Haar
measure along the adjoint action. This is the bi-invariant inner product. -/
noncomputable def avForm : LieCarrier G → LieCarrier G → ℝ :=
  fun X Y => ∫ g : G, seedForm (adjG g X) (adjG g Y) ∂(haarProb G)

theorem avForm_add_left (X Y Z : LieCarrier G) :
    avForm (X + Y) Z = avForm X Z + avForm Y Z := by
  have hint : (fun g : G => seedForm (adjG g (X + Y)) (adjG g Z))
      = fun g : G => seedForm (adjG g X) (adjG g Z) + seedForm (adjG g Y) (adjG g Z) := by
    funext g
    rw [map_add (adjG g) X Y]
    exact seedForm_add_left _ _ _
  unfold avForm
  rw [hint]
  exact MeasureTheory.integral_add
    (integrable_seedForm_comp (G := G) X Z)
    (integrable_seedForm_comp (G := G) Y Z)

theorem avForm_add_right (X Y Z : LieCarrier G) :
    avForm X (Y + Z) = avForm X Y + avForm X Z := by
  have hint : (fun g : G => seedForm (adjG g X) (adjG g (Y + Z)))
      = fun g : G => seedForm (adjG g X) (adjG g Y) + seedForm (adjG g X) (adjG g Z) := by
    funext g
    rw [map_add (adjG g) Y Z]
    exact seedForm_add_right _ _ _
  unfold avForm
  rw [hint]
  exact MeasureTheory.integral_add
    (integrable_seedForm_comp (G := G) X Y)
    (integrable_seedForm_comp (G := G) X Z)

theorem avForm_smul_left (c : ℝ) (X Y : LieCarrier G) :
    avForm (c • X) Y = c * avForm X Y := by
  have hint : (fun g : G => seedForm (adjG g (c • X)) (adjG g Y))
      = fun g : G => c * seedForm (adjG g X) (adjG g Y) := by
    funext g
    rw [map_smul (adjG g) c X, seedForm_smul_left]
  unfold avForm
  rw [hint]
  rw [MeasureTheory.integral_const_mul c]

theorem avForm_symm (X Y : LieCarrier G) : avForm X Y = avForm Y X := by
  have hint : (fun g : G => seedForm (adjG g X) (adjG g Y))
      = fun g : G => seedForm (adjG g Y) (adjG g X) := by
    funext g
    exact seedForm_symm _ _
  unfold avForm
  rw [hint]

theorem avForm_smul_right (c : ℝ) (X Y : LieCarrier G) :
    avForm X (c • Y) = c * avForm X Y := by
  rw [avForm_symm, avForm_smul_left, avForm_symm]

theorem avForm_posDef {X : LieCarrier G} (hX : X ≠ 0) : 0 < avForm X X := by
  unfold avForm
  have hinj : ∀ g : G, adjG g X ≠ 0 := by
    intro g hg
    apply hX
    have h1 : adjG g⁻¹ (adjG g X) = X := by
      rw [← adjG_mul, inv_mul_cancel, adjG_one, LinearMap.id_apply]
    rw [hg, map_zero (adjG g⁻¹)] at h1
    exact h1.symm
  have hfpos : ∀ g : G, 0 < seedForm (adjG g X) (adjG g X) := fun g =>
    seedForm_posDef (hinj g)
  obtain ⟨g₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_seedForm_comp X X).continuousOn
  have hbound : ∀ g : G, seedForm (adjG g₀ X) (adjG g₀ X)
      ≤ seedForm (adjG g X) (adjG g X) := fun g => isMinOn_univ_iff.mp hmin g
  have hconst : ∫ _g : G, seedForm (adjG g₀ X) (adjG g₀ X) ∂(haarProb G)
      = seedForm (adjG g₀ X) (adjG g₀ X) := by
    rw [MeasureTheory.integral_const]
    simp
  have hmono : ∫ _g : G, seedForm (adjG g₀ X) (adjG g₀ X) ∂(haarProb G)
      ≤ ∫ g : G, seedForm (adjG g X) (adjG g X) ∂(haarProb G) :=
    MeasureTheory.integral_mono (MeasureTheory.integrable_const _)
      (integrable_seedForm_comp X X) hbound
  have key := hconst.symm.trans_le hmono
  calc 0 < seedForm (adjG g₀ X) (adjG g₀ X) := hfpos g₀
    _ ≤ ∫ g : G, seedForm (adjG g X) (adjG g X) ∂(haarProb G) := key

/-- `avForm` is invariant under the adjoint action in quadratic form. -/
theorem avForm_adInvariant (k : G) (X Y : LieCarrier G) :
    avForm (adjG k X) (adjG k Y) = avForm X Y := by
  have hint : (fun g : G => seedForm (adjG g (adjG k X)) (adjG g (adjG k Y)))
      = fun g : G => seedForm (adjG (g * k) X) (adjG (g * k) Y) := by
    funext g
    rw [← adjG_mul, ← adjG_mul]
  unfold avForm
  rw [hint]
  exact haarProb_integral_mul_right _ (continuous_seedForm_comp X Y) k

/-- `avForm` transports across the adjoint action on either slot. -/
theorem avForm_adjG_left (k : G) (X Y : LieCarrier G) :
    avForm (adjG k X) Y = avForm X (adjG k⁻¹ Y) := by
  have h1 : adjG k (adjG k⁻¹ Y) = Y := by
    rw [← adjG_mul, mul_inv_cancel, adjG_one, LinearMap.id_apply]
  rw [← avForm_adInvariant k X (adjG k⁻¹ Y), h1]

/-- The full output of the layer: a positive-definite, symmetric, bilinear,
`Ad(G)`-invariant form on the carrier, in both quadratic and transport form. -/
theorem exists_adInvariant_inner :
    ∃ B : LieCarrier G → LieCarrier G → ℝ,
      (∀ X Y Z : LieCarrier G, B (X + Y) Z = B X Z + B Y Z) ∧
      (∀ X Y Z : LieCarrier G, B X (Y + Z) = B X Y + B X Z) ∧
      (∀ c : ℝ, ∀ X Y : LieCarrier G, B (c • X) Y = c * B X Y) ∧
      (∀ c : ℝ, ∀ X Y : LieCarrier G, B X (c • Y) = c * B X Y) ∧
      (∀ X Y : LieCarrier G, B X Y = B Y X) ∧
      (∀ X : LieCarrier G, X ≠ 0 → 0 < B X X) ∧
      (∀ k : G, ∀ X Y : LieCarrier G, B (adjG k X) (adjG k Y) = B X Y) ∧
      (∀ k : G, ∀ X Y : LieCarrier G, B (adjG k X) Y = B X (adjG k⁻¹ Y)) :=
  ⟨avForm, avForm_add_left, avForm_add_right, avForm_smul_left, avForm_smul_right,
    avForm_symm, fun X hX => avForm_posDef (G := G) (X := X) hX, avForm_adInvariant, avForm_adjG_left⟩

end Form

end Judge.DeepMindLieHaar
