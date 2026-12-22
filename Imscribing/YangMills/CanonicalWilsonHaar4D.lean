module


import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import all Imscribing.YangMills.WilsonHaarCompactness4D

/-!
# Canonical Product Haar Probability Measure on 4D SU(N) Link Configurations
-/

noncomputable section

namespace Imscribing.YangMills.CanonicalHaar4D

open MeasureTheory
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D

private lemma gaugeGroup_coe_inv_star {N : ℕ} (A : GaugeGroup N) :
    ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) = star (A : Matrix (Fin N) (Fin N) ℂ) := by
  have h1 : (A : Matrix (Fin N) (Fin N) ℂ) * ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    change ((A * A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) = 1
    simp
  have h2 : star (A : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.prop).1
  calc ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ)
      = (star (A : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ)) *
          ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) := by rw [h2, Matrix.one_mul]
    _ = star (A : Matrix (Fin N) (Fin N) ℂ) *
          ((A : Matrix (Fin N) (Fin N) ℂ) * ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Matrix.mul_assoc]
    _ = star (A : Matrix (Fin N) (Fin N) ℂ) := by rw [h1, Matrix.mul_one]

def gaugeGroupTopologicalGroup (N : ℕ) : IsTopologicalGroup (GaugeGroup N) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.mul (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have h_eq : (fun A : GaugeGroup N => ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ)) =
        fun A : GaugeGroup N => star (A : Matrix (Fin N) (Fin N) ℂ) := funext gaugeGroup_coe_inv_star
    simpa [h_eq] using continuous_star.comp continuous_subtype_val

private noncomputable def gaugePosCompact (N : ℕ) :
    TopologicalSpace.PositiveCompacts (GaugeGroup N) :=
  letI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  ⟨⟨Set.univ, isCompact_univ⟩, by
    change (interior (Set.univ : Set (GaugeGroup N))).Nonempty
    rw [interior_univ]; exact ⟨1, Set.mem_univ _⟩⟩

noncomputable def suHaar (N : ℕ) :
    letI := borel (GaugeGroup N)
    Measure (GaugeGroup N) :=
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  Measure.haarMeasure (gaugePosCompact N)

lemma suHaar_isProbability (N : ℕ) :
    letI := borel (GaugeGroup N)
    @IsProbabilityMeasure (GaugeGroup N) _ (suHaar N) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  refine ⟨?_⟩
  unfold suHaar
  have h : Measure.haarMeasure (gaugePosCompact N) (gaugePosCompact N : Set (GaugeGroup N)) = 1 :=
    Measure.haarMeasure_self
  simpa [gaugePosCompact] using h

/-- Canonical product Haar probability measure on `LinkConfig N L = Lat4 L → Fin 4 → SU(N)`. -/
noncomputable def wilsonHaarLinkMeasure (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    Measure (LinkConfig N L) :=
  letI := borel (GaugeGroup N)
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  Measure.pi (fun _ : Lat4 L => Measure.pi (fun _ : Fin 4 => suHaar N))

theorem wilsonHaarLinkMeasure_isProbability (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    @IsProbabilityMeasure (LinkConfig N L) _ (wilsonHaarLinkMeasure N L) := by
  letI := borel (GaugeGroup N)
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : ∀ _ : Lat4 L,
      IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    fun _ => inferInstance
  unfold wilsonHaarLinkMeasure
  exact inferInstance

private lemma suHaar_left_right_mul_eq (N : ℕ) (a b : GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measure.map (fun u : GaugeGroup N => a * u * b) (suHaar N) = suHaar N := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have h1 : (fun u : GaugeGroup N => a * u * b) =
      (fun v : GaugeGroup N => v * b) ∘ (fun u : GaugeGroup N => a * u) := rfl
  have hm1 : Measurable (fun u : GaugeGroup N => a * u) := measurable_const.mul measurable_id
  have hm2 : Measurable (fun v : GaugeGroup N => v * b) := measurable_id.mul measurable_const
  have hL : Measure.map (fun u : GaugeGroup N => a * u) (suHaar N) = suHaar N := by
    unfold suHaar
    have hinv : (Measure.haarMeasure (gaugePosCompact N)).IsMulLeftInvariant := inferInstance
    exact hinv.map_mul_left_eq_self a
  have hR : Measure.map (fun v : GaugeGroup N => v * b) (suHaar N) = suHaar N := by
    haveI : (suHaar N).IsHaarMeasure := by
      unfold suHaar; exact Measure.isHaarMeasure_haarMeasure _
    haveI : (Measure.map (fun v : GaugeGroup N => v * b) (suHaar N)).IsHaarMeasure := inferInstance
    have h_univ : Measure.map (fun v : GaugeGroup N => v * b) (suHaar N) Set.univ = 1 := by
      rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    have h_uniq := Measure.haarMeasure_unique
      (Measure.map (fun v : GaugeGroup N => v * b) (suHaar N)) (gaugePosCompact N)
    unfold suHaar
    simpa [gaugePosCompact, h_univ] using h_uniq
  rw [h1, ← Measure.map_map hm2 hm1, hL, hR]

/-- **Gauge Invariance of `wilsonHaarLinkMeasure`:** -/
theorem wilsonHaar_gaugeInvariant (N L : ℕ) [NeZero L] (g : GaugeTransform N L) :
    letI := borel (GaugeGroup N)
    Measure.map (applyGauge g) (wilsonHaarLinkMeasure N L) = wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : ∀ _ : Lat4 L,
      IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    fun _ => inferInstance
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N L) := wilsonHaarLinkMeasure_isProbability N L
  have hg_meas : Measurable (applyGauge g) := by
    refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ => ?_
    exact (measurable_const.mul ((measurable_pi_apply μ).comp
      (measurable_pi_apply x : Measurable fun U : LinkConfig N L => U x))).mul measurable_const
  unfold wilsonHaarLinkMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
  let s' : Lat4 L → Set (Fin 4 → GaugeGroup N) := fun x =>
    (fun (f : Fin 4 → GaugeGroup N) (μ : Fin 4) =>
      g x * f μ * (g (x + stepDir L μ))⁻¹) ⁻¹' s x
  have hpre : applyGauge g ⁻¹' Set.pi Set.univ s = Set.pi Set.univ s' := by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  let φx : (Fin 4 → GaugeGroup N) → (Fin 4 → GaugeGroup N) := fun f μ =>
    g x * f μ * (g (x + stepDir L μ))⁻¹
  have hφx_meas : Measurable φx :=
    measurable_pi_lambda _ fun μ => (measurable_const.mul (measurable_pi_apply μ)).mul measurable_const
  have h_eq_map : Measure.map φx (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) =
      Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N))) := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hφx_meas (MeasurableSet.univ_pi ht)]
    have hpre_t : φx ⁻¹' Set.pi Set.univ t =
        Set.pi Set.univ (fun μ => (fun u => g x * u * (g (x + stepDir L μ))⁻¹) ⁻¹' t μ) := by
      ext f; simp [φx]
    rw [hpre_t, Measure.pi_pi]
    refine Finset.prod_congr rfl fun μ _ => ?_
    have hm_link : Measurable (fun u : GaugeGroup N => g x * u * (g (x + stepDir L μ))⁻¹) :=
      (measurable_const.mul measurable_id).mul measurable_const
    rw [← Measure.map_apply hm_link (ht μ), suHaar_left_right_mul_eq]
  have h_res : (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) (s' x) =
      (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) (s x) := by
    change (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) (φx ⁻¹' s x) = _
    rw [← Measure.map_apply hφx_meas (hs x), h_eq_map]
  first | exact h_res | exact h_res.symm

/-- **Translation Invariance of `wilsonHaarLinkMeasure`:** -/
theorem wilsonHaar_shiftInvariant (N L : ℕ) [NeZero L] (δ : Lat4 L) :
    letI := borel (GaugeGroup N)
    Measure.map (shiftConfig (N := N) (L := L) δ) (wilsonHaarLinkMeasure N L) =
      wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : ∀ _ : Lat4 L,
      IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    fun _ => inferInstance
  have h_meas : Measurable (shiftConfig (N := N) (L := L) δ) :=
    measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ =>
      (measurable_pi_apply μ).comp
        (measurable_pi_apply (x + δ) : Measurable fun U : LinkConfig N L => U (x + δ))
  unfold wilsonHaarLinkMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply h_meas (MeasurableSet.univ_pi hs)]
  have h_pre :
      (shiftConfig (N := N) (L := L) δ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun y : Lat4 L => s (y - δ)) := by
    ext U
    rw [Set.mem_preimage, Set.mem_pi, Set.mem_pi]
    simp only [Set.mem_univ, forall_true_left, shiftConfig]
    constructor
    · intro hU y
      have hx : U ((y - δ) + δ) ∈ s (y - δ) := hU (y - δ)
      rwa [sub_add_cancel] at hx
    · intro hU x
      have hx : U (x + δ) ∈ s ((x + δ) - δ) := hU (x + δ)
      rwa [add_sub_cancel_right] at hx
  rw [h_pre, Measure.pi_pi]
  let e : Lat4 L ≃ Lat4 L :=
    { toFun := fun y => y - δ
      invFun := fun x => x + δ
      left_inv := fun y => sub_add_cancel y δ
      right_inv := fun x => add_sub_cancel_right x δ }
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-- **Right-Translation Invariance of `suHaar`:** `Measure.map (u ↦ u * b) (suHaar N) = suHaar N`. -/
theorem suHaar_map_mul_right_eq (N : ℕ) (b : GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measure.map (fun u : GaugeGroup N => u * b) (suHaar N) = suHaar N := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : (suHaar N).IsHaarMeasure := by unfold suHaar; exact Measure.isHaarMeasure_haarMeasure _
  have hm : Measurable (fun u : GaugeGroup N => u * b) := measurable_id.mul measurable_const
  haveI : (Measure.map (fun u : GaugeGroup N => u * b) (suHaar N)).IsHaarMeasure := inferInstance
  have h_univ : Measure.map (fun u : GaugeGroup N => u * b) (suHaar N) Set.univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have h_uniq := Measure.haarMeasure_unique
    (Measure.map (fun u : GaugeGroup N => u * b) (suHaar N)) (gaugePosCompact N)
  unfold suHaar
  simpa [gaugePosCompact, h_univ] using h_uniq

/-- **Left-Translation Invariance of `suHaar`:** `Measure.map (u ↦ a * u) (suHaar N) = suHaar N`. -/
theorem suHaar_map_mul_left_eq (N : ℕ) (a : GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measure.map (fun u : GaugeGroup N => a * u) (suHaar N) = suHaar N := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  unfold suHaar
  have hinv : (Measure.haarMeasure (gaugePosCompact N)).IsMulLeftInvariant := inferInstance
  exact hinv.map_mul_left_eq_self a

/-- **Unimodular Inversion Invariance of `suHaar`:**
    `Measure.map (u ↦ u⁻¹) (suHaar N) = suHaar N` on the compact nonabelian group `SU(N)`. -/
theorem suHaar_map_inv_eq (N : ℕ) :
    letI := borel (GaugeGroup N)
    Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N) = suHaar N := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : (suHaar N).IsHaarMeasure := by unfold suHaar; exact Measure.isHaarMeasure_haarMeasure _
  have hm : Measurable (fun u : GaugeGroup N => u⁻¹) := continuous_inv.measurable
  have hν_prob : IsProbabilityMeasure
      (Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hν_left : (Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N)).IsMulLeftInvariant := by
    constructor
    intro h
    ext s hs
    rw [Measure.map_apply (continuous_mul_left h).measurable hs,
      Measure.map_apply hm (hs.preimage (continuous_mul_left h).measurable),
      Measure.map_apply hm hs]
    have hpre : (fun u : GaugeGroup N => u⁻¹) ⁻¹'
        ((fun y : GaugeGroup N => h * y) ⁻¹' s) =
        (fun x : GaugeGroup N => x * h⁻¹) ⁻¹' ((fun x : GaugeGroup N => x⁻¹) ⁻¹' s) := by
      ext u
      simp only [Set.mem_preimage]
      constructor
      · intro hmem
        rw [mul_inv_rev, inv_inv]
        exact hmem
      · intro hmem
        rw [mul_inv_rev, inv_inv] at hmem
        exact hmem
    rw [hpre, ← Measure.map_apply (continuous_mul_right (h⁻¹)).measurable (hs.preimage hm),
      suHaar_map_mul_right_eq N h⁻¹]
  haveI : Measure.IsOpenPosMeasure (Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N)) := by
    constructor
    intro U hU_open hU_ne
    rw [Measure.map_apply hm hU_open.measurableSet]
    have hpre_open : IsOpen ((fun u : GaugeGroup N => u⁻¹) ⁻¹' U) :=
      hU_open.preimage continuous_inv
    have hpre_ne : ((fun u : GaugeGroup N => u⁻¹) ⁻¹' U).Nonempty := by
      rcases hU_ne with ⟨y, hy⟩
      refine ⟨y⁻¹, ?_⟩
      simpa using hy
    exact hpre_open.measure_ne_zero (suHaar N) hpre_ne
  haveI : (Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N)).IsHaarMeasure := {}
  have h_univ : Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N) Set.univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have h_uniq := Measure.haarMeasure_unique
    (Measure.map (fun u : GaugeGroup N => u⁻¹) (suHaar N)) (gaugePosCompact N)
  unfold suHaar
  simpa [gaugePosCompact, h_univ] using h_uniq

/-- **Time-Link Inversion Invariance of `wilsonHaarLinkMeasure`:** inverting the `μ = 0`
    component of every link preserves the product Haar measure. -/
theorem wilsonHaar_map_invTime_eq (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    Measure.map
      (fun V : LinkConfig N L => fun x μ => if μ = 0 then (V x 0)⁻¹ else V x μ)
      (wilsonHaarLinkMeasure N L) = wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have hg0 : Measurable (fun u : GaugeGroup N => u⁻¹) := continuous_inv.measurable
  have hμmeas : ∀ μ : Fin 4, Measurable (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) := by
    intro μ
    by_cases hμ : μ = 0
    · have hfun : (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) =
          (fun u : GaugeGroup N => u⁻¹) := by simp [hμ]
      rw [hfun]; exact hg0
    · have hfun : (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) =
          (id : GaugeGroup N → GaugeGroup N) := by funext u; simp [hμ]
      rw [hfun]; exact measurable_id
  have hfactor : ∀ μ : Fin 4,
      Measure.map (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) (suHaar N) = suHaar N := by
    intro μ
    by_cases hμ : μ = 0
    · have hfun : (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) =
          (fun u : GaugeGroup N => u⁻¹) := by simp [hμ]
      rw [hfun, suHaar_map_inv_eq N]
    · have hfun : (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) =
          (id : GaugeGroup N → GaugeGroup N) := by funext u; simp [hμ]
      rw [hfun, Measure.map_id]
  have hψmeas : Measurable
      (fun (f : Fin 4 → GaugeGroup N) μ => if μ = 0 then (f 0)⁻¹ else f μ) := by
    refine measurable_pi_iff.mpr fun μ => ?_
    by_cases hμ : μ = 0
    · have hfun : (fun f : Fin 4 → GaugeGroup N => if μ = 0 then (f 0)⁻¹ else f μ) =
          (fun f : Fin 4 → GaugeGroup N => (f 0)⁻¹) := by simp [hμ]
      rw [hfun]; exact hg0.comp (measurable_pi_apply 0)
    · have hfun : (fun f : Fin 4 → GaugeGroup N => if μ = 0 then (f 0)⁻¹ else f μ) =
          (fun f : Fin 4 → GaugeGroup N => f μ) := by simp [hμ]
      rw [hfun]; exact measurable_pi_apply μ
  have hinner : Measure.map
      (fun (f : Fin 4 → GaugeGroup N) μ => if μ = 0 then (f 0)⁻¹ else f μ)
      (Measure.pi fun _ : Fin 4 => suHaar N) = Measure.pi fun _ : Fin 4 => suHaar N := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hψmeas (MeasurableSet.univ_pi ht)]
    have hpre : (fun (f : Fin 4 → GaugeGroup N) μ => if μ = 0 then (f 0)⁻¹ else f μ) ⁻¹'
        (Set.univ.pi t) =
        Set.univ.pi (fun μ => (fun u : GaugeGroup N => if μ = 0 then u⁻¹ else u) ⁻¹' t μ) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact forall_congr' fun μ => by
        by_cases hμ : μ = 0
        · simp [hμ]
        · simp [hμ]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [← Measure.map_apply (hμmeas μ) (ht μ), hfactor μ]
  have hΨmeas : Measurable
      (fun V : LinkConfig N L => fun x μ => if μ = 0 then (V x 0)⁻¹ else V x μ) := by
    refine measurable_pi_lambda _ fun x => ?_
    exact hψmeas.comp (measurable_pi_apply x)
  unfold wilsonHaarLinkMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΨmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun V : LinkConfig N L => fun x μ => if μ = 0 then (V x 0)⁻¹ else V x μ) ⁻¹'
      (Set.univ.pi s) =
      Set.univ.pi (fun x : Lat4 L =>
        (fun (f : Fin 4 → GaugeGroup N) μ => if μ = 0 then (f 0)⁻¹ else f μ) ⁻¹' s x) := by
    ext V
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Measure.map_apply hψmeas (hs x), hinner]

/-- **Site-Permutation Invariance of `wilsonHaarLinkMeasure`:** reindexing the sites of a link
    configuration by any bijection of `Lat4 L` preserves the product Haar measure. -/
theorem wilsonHaar_map_siteEquiv_eq (N L : ℕ) [NeZero L] (σ : Lat4 L ≃ Lat4 L) :
    letI := borel (GaugeGroup N)
    Measure.map (fun U : LinkConfig N L => fun x μ => U (σ x) μ) (wilsonHaarLinkMeasure N L) =
      wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : ∀ _ : Lat4 L,
      IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    fun _ => inferInstance
  have h_meas : Measurable (fun U : LinkConfig N L => fun x μ => U (σ x) μ) :=
    measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ =>
      (measurable_pi_apply μ).comp (measurable_pi_apply (σ x))
  unfold wilsonHaarLinkMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply h_meas (MeasurableSet.univ_pi hs)]
  have h_pre :
      (fun U : LinkConfig N L => fun x μ => U (σ x) μ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun y : Lat4 L => s (σ.symm y)) := by
    ext U
    rw [Set.mem_preimage, Set.mem_pi, Set.mem_pi]
    simp only [Set.mem_univ, forall_true_left]
    constructor
    · intro hU y
      have hx : U (σ (σ.symm y)) ∈ s (σ.symm y) := hU (σ.symm y)
      rwa [σ.apply_symm_apply] at hx
    · intro hU x
      have hx : U (σ x) ∈ s (σ.symm (σ x)) := hU (σ x)
      rwa [σ.symm_apply_apply] at hx
  rw [h_pre, Measure.pi_pi]
  exact Fintype.prod_equiv (σ.symm) _ _ fun _ => rfl

/-- Predecessor retraction `Fin 4 → Fin 3` splitting the four link directions into the temporal
    direction `0` and the three spatial directions: `pd3 (Fin.succ j) = j` and, for `μ ≠ 0`,
    `Fin.succ (pd3 μ) = μ`. -/
private def pd3 : Fin 4 → Fin 3 :=
  fun μ => if h : μ.val = 0 then 0 else ⟨μ.val - 1, by have := μ.isLt; omega⟩

private lemma pd3_succ (j : Fin 3) : pd3 (Fin.succ j) = j := by
  have h0 : (Fin.succ j).val ≠ 0 := by simp
  rw [pd3, dif_neg h0]
  exact Fin.eq_of_val_eq (by simp)

private lemma succ_pd3 (μ : Fin 4) (hμ : μ ≠ 0) : Fin.succ (pd3 μ) = μ := by
  have h0 : μ.val ≠ 0 := fun hc => hμ (Fin.ext hc)
  have hpd : (pd3 μ).val = μ.val - 1 := by
    rw [pd3, dif_neg h0]
  have hsucc : ((pd3 μ).succ : Fin 4).val = (pd3 μ).val + 1 := rfl
  exact Fin.eq_of_val_eq (by rw [hsucc, hpd]; omega)

/-- Reindexing a product of identical probability measures by an index bijection preserves the
    product measure. -/
private theorem pi_map_comp_left_eq {ι : Type} [Fintype ι] {β : Type} [MeasurableSpace β]
    (κ : Measure β) [IsProbabilityMeasure κ] (e : ι ≃ ι) :
    Measure.map (fun h : ι → β => h ∘ e) (Measure.pi fun _ : ι => κ) =
      Measure.pi fun _ : ι => κ := by
  classical
  have hmeas : Measurable (fun h : ι → β => h ∘ e) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply (e x)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun h : ι → β => h ∘ e) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun y => s (e.symm y)) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro hh y
      have hy := hh (e.symm y)
      rwa [e.apply_symm_apply] at hy
    · intro hh x
      have hx := hh (e x)
      rwa [e.symm_apply_apply] at hx
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-- The four-link product Haar measure on a single site splits into the temporal Haar factor and
    the three-spatial-direction product Haar measure. -/
private theorem suHaarPi4_map_split_eq (N : ℕ) :
    letI := borel (GaugeGroup N)
    Measure.map
      (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j)))
      (Measure.pi fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N))) =
      (suHaar N).prod (Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have hτdef : (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j))) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => GaugeGroup N) 0) := by
    funext f
    simp only [MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [hτdef]
  exact (measurePreserving_piFinSuccAbove (fun _ => (suHaar N : Measure (GaugeGroup N))) 0).map_eq

/-- The link-configuration product Haar measure splits into the temporal-layer product measure
    and the spatial-layer product measure under the per-site time/spatial disentangling. -/
private theorem wilsonHaarLinkMeasure_map_split_eq (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    Measure.map
      (fun U : LinkConfig N L => ((fun x => U x 0), fun x j => U x (Fin.succ j)))
      (wilsonHaarLinkMeasure N L) =
      (Measure.pi fun _ : Lat4 L => (suHaar N : Measure (GaugeGroup N))).prod
        (Measure.pi fun _ : Lat4 L =>
          Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : ∀ _ : Lat4 L,
      IsProbabilityMeasure (Measure.pi (fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    fun _ => inferInstance
  have hτmeas : Measurable (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j))) :=
    Measurable.prodMk (measurable_pi_apply 0)
      (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.succ j))
  have hΦmeas : Measurable
      (fun (U : LinkConfig N L) (x : Lat4 L) => ((U x 0), fun j => U x (Fin.succ j))) :=
    measurable_pi_lambda _ fun x => hτmeas.comp (measurable_pi_apply x)
  haveI : IsProbabilityMeasure
      (Measure.map (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j)))
        (Measure.pi fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) :=
    Measure.isProbabilityMeasure_map hτmeas.aemeasurable
  have hΦ : Measure.map
      (fun (U : LinkConfig N L) (x : Lat4 L) => ((U x 0), fun j => U x (Fin.succ j)))
      (wilsonHaarLinkMeasure N L) =
      Measure.pi (fun _ : Lat4 L =>
        Measure.map (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j)))
          (Measure.pi fun _ : Fin 4 => (suHaar N : Measure (GaugeGroup N)))) := by
    unfold wilsonHaarLinkMeasure
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hΦmeas (MeasurableSet.univ_pi hs)]
    have hpre :
        (fun (U : LinkConfig N L) (x : Lat4 L) => ((U x 0), fun j => U x (Fin.succ j))) ⁻¹'
          (Set.univ.pi s) =
          Set.univ.pi (fun x : Lat4 L =>
            (fun f : Fin 4 → GaugeGroup N => (f 0, fun j => f (Fin.succ j))) ⁻¹' (s x)) := by
      ext U
      simp only [Set.mem_preimage, Set.mem_univ_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Measure.map_apply hτmeas (hs x)]
  have harrow :=
    (measurePreserving_arrowProdEquivProdArrow (GaugeGroup N) (Fin 3 → GaugeGroup N) (Lat4 L)
      (fun _ => (suHaar N : Measure (GaugeGroup N)))
      (fun _ => (Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))))).map_eq
  have hτfun :
      (fun U : LinkConfig N L => ((fun x => U x 0), fun x j => U x (Fin.succ j))) =
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow (GaugeGroup N) (Fin 3 → GaugeGroup N) (Lat4 L)) ∘
          (fun (U : LinkConfig N L) (x : Lat4 L) => ((U x 0), fun j => U x (Fin.succ j))) := by
    funext U
    rfl
  rw [hτfun, ← Measure.map_map
    (MeasurableEquiv.arrowProdEquivProdArrow (GaugeGroup N) (Fin 3 → GaugeGroup N)
      (Lat4 L)).measurable hΦmeas, hΦ, suHaarPi4_map_split_eq N, harrow]

/-- **Time–Spatial Independent Reindexing Invariance of `wilsonHaarLinkMeasure`:** permuting the
    temporal links by the site equiv `e₀` and the spatial links by the site equiv `ρ` (applied
    independently) preserves the product Haar measure. -/
theorem wilsonHaar_map_timeSpatialEquiv_eq (N L : ℕ) [NeZero L] (e₀ ρ : Lat4 L ≃ Lat4 L) :
    letI := borel (GaugeGroup N)
    Measure.map
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then U (e₀ x) 0 else U (ρ x) μ)
      (wilsonHaarLinkMeasure N L) = wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have hsplit := wilsonHaarLinkMeasure_map_split_eq N L
  have hRmeas : Measurable
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) := by
    refine measurable_pi_lambda _ fun x => measurable_pi_iff.mpr fun μ => ?_
    by_cases hμ : μ = 0
    · have hfun : (fun U : LinkConfig N L => if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) =
          (fun U : LinkConfig N L => U (e₀ x) 0) := by simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply 0).comp (measurable_pi_apply (e₀ x))
    · have hfun : (fun U : LinkConfig N L => if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) =
          (fun U : LinkConfig N L => U (ρ x) μ) := by simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply μ).comp (measurable_pi_apply (ρ x))
  have hτmeas : Measurable
      (fun U : LinkConfig N L => ((fun x => U x 0), fun x j => U x (Fin.succ j))) :=
    Measurable.prodMk (measurable_pi_lambda _ fun x =>
        (measurable_pi_apply 0).comp (measurable_pi_apply x))
      (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (Fin.succ j)).comp (measurable_pi_apply x))
  have hΨmeas : Measurable
      (fun (p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N)) (x : Lat4 L)
        (μ : Fin 4) => if μ = 0 then p.1 x else p.2 x (pd3 μ)) := by
    refine measurable_pi_lambda _ fun x => measurable_pi_iff.mpr fun μ => ?_
    by_cases hμ : μ = 0
    · have hfun : (fun p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N) =>
          if μ = 0 then p.1 x else p.2 x (pd3 μ)) =
          (fun p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N) => p.1 x) := by
        simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply x).comp measurable_fst
    · have hfun : (fun p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N) =>
          if μ = 0 then p.1 x else p.2 x (pd3 μ)) =
          (fun p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N) =>
            p.2 x (pd3 μ)) := by
        simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply (pd3 μ)).comp ((measurable_pi_apply x).comp measurable_snd)
  have hFmeas : Measurable (fun h : Lat4 L → GaugeGroup N => h ∘ e₀) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply (e₀ x)
  have hGmeas : Measurable (fun g : Lat4 L → Fin 3 → GaugeGroup N => g ∘ ρ) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply (ρ x)
  have hΘmeas : Measurable (Prod.map (fun h : Lat4 L → GaugeGroup N => h ∘ e₀)
      (fun g : Lat4 L → Fin 3 → GaugeGroup N => g ∘ ρ)) := hFmeas.prodMap hGmeas
  have hΘ : Measure.map (Prod.map (fun h : Lat4 L → GaugeGroup N => h ∘ e₀)
      (fun g : Lat4 L → Fin 3 → GaugeGroup N => g ∘ ρ))
      ((Measure.pi fun _ : Lat4 L => (suHaar N : Measure (GaugeGroup N))).prod
        (Measure.pi fun _ : Lat4 L =>
          Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N)))) =
      (Measure.pi fun _ : Lat4 L => (suHaar N : Measure (GaugeGroup N))).prod
        (Measure.pi fun _ : Lat4 L =>
          Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))) := by
    rw [← Measure.map_prod_map (Measure.pi fun _ : Lat4 L => (suHaar N : Measure (GaugeGroup N)))
      (Measure.pi fun _ : Lat4 L =>
        Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))) hFmeas hGmeas,
      pi_map_comp_left_eq (suHaar N) e₀,
      pi_map_comp_left_eq
        (Measure.pi fun _ : Fin 3 => (suHaar N : Measure (GaugeGroup N))) ρ]
  have hΨτ : ((fun (p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N)) (x : Lat4 L)
        (μ : Fin 4) => if μ = 0 then p.1 x else p.2 x (pd3 μ)) ∘
      (fun U : LinkConfig N L => ((fun x => U x 0), fun x j => U x (Fin.succ j)))) =
      (id : LinkConfig N L → LinkConfig N L) := by
    funext U x μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, μ = Fin.succ j := ⟨pd3 μ, (succ_pd3 μ hμ).symm⟩
      simp [pd3_succ]
  have hRfun :
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) =
      (fun (p : (Lat4 L → GaugeGroup N) × (Lat4 L → Fin 3 → GaugeGroup N)) (x : Lat4 L)
        (μ : Fin 4) => if μ = 0 then p.1 x else p.2 x (pd3 μ)) ∘
      (Prod.map (fun h : Lat4 L → GaugeGroup N => h ∘ e₀)
        (fun g : Lat4 L → Fin 3 → GaugeGroup N => g ∘ ρ)) ∘
      (fun U : LinkConfig N L => ((fun x => U x 0), fun x j => U x (Fin.succ j))) := by
    funext U x μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, μ = Fin.succ j := ⟨pd3 μ, (succ_pd3 μ hμ).symm⟩
      simp [pd3_succ]
  rw [hRfun, ← Measure.map_map hΨmeas (hΘmeas.comp hτmeas),
    ← Measure.map_map hΘmeas hτmeas, hsplit, hΘ, ← hsplit,
    Measure.map_map hΨmeas hτmeas, hΨτ, Measure.map_id]

/-- **OS Link Reflection Measure Invariance (abstract form):** inverting the temporal link at the
    `e₀`-reindexed site while permuting the spatial links by `ρ` preserves the product Haar
    measure. This is the measure-theoretic core of the Osterwalder–Seiler reflection step. -/
theorem wilsonHaar_map_timeInvSpatial_eq (N L : ℕ) [NeZero L] (e₀ ρ : Lat4 L ≃ Lat4 L) :
    letI := borel (GaugeGroup N)
    Measure.map
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then (U (e₀ x) 0)⁻¹ else U (ρ x) μ)
      (wilsonHaarLinkMeasure N L) = wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  haveI : SecondCountableTopology (GaugeGroup N) :=
    Topology.IsInducing.secondCountableTopology
      (⟨rfl⟩ : Topology.IsInducing (Subtype.val : GaugeGroup N → Matrix (Fin N) (Fin N) ℂ))
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have hg0 : Measurable (fun u : GaugeGroup N => u⁻¹) := continuous_inv.measurable
  have hRmeas : Measurable
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) := by
    refine measurable_pi_lambda _ fun x => measurable_pi_iff.mpr fun μ => ?_
    by_cases hμ : μ = 0
    · have hfun : (fun U : LinkConfig N L => if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) =
          (fun U : LinkConfig N L => U (e₀ x) 0) := by simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply 0).comp (measurable_pi_apply (e₀ x))
    · have hfun : (fun U : LinkConfig N L => if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) =
          (fun U : LinkConfig N L => U (ρ x) μ) := by simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply μ).comp (measurable_pi_apply (ρ x))
  have hImeas : Measurable
      (fun (V : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then (V x 0)⁻¹ else V x μ) := by
    refine measurable_pi_lambda _ fun x => measurable_pi_iff.mpr fun μ => ?_
    by_cases hμ : μ = 0
    · have hfun : (fun V : LinkConfig N L => if μ = 0 then (V x 0)⁻¹ else V x μ) =
          (fun V : LinkConfig N L => (V x 0)⁻¹) := by simp [hμ]
      rw [hfun]
      exact hg0.comp ((measurable_pi_apply 0).comp (measurable_pi_apply x))
    · have hfun : (fun V : LinkConfig N L => if μ = 0 then (V x 0)⁻¹ else V x μ) =
          (fun V : LinkConfig N L => V x μ) := by simp [hμ]
      rw [hfun]
      exact (measurable_pi_apply μ).comp (measurable_pi_apply x)
  have hcomp :
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then (U (e₀ x) 0)⁻¹ else U (ρ x) μ) =
      (fun (V : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then (V x 0)⁻¹ else V x μ) ∘
      (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
        if μ = 0 then U (e₀ x) 0 else U (ρ x) μ) := by
    funext U x μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · simp [hμ]
  rw [hcomp, ← Measure.map_map hImeas hRmeas,
    wilsonHaar_map_timeSpatialEquiv_eq N L e₀ ρ, wilsonHaar_map_invTime_eq N L]

/-! ### Pi-measure toolkit for the glue pushforward -/

section PiToolkit

variable {α : Type*} [MeasurableSpace α]

/-- **Pointwise transport:** applying, at each coordinate, a measure-preserving self-map of
`α` pushes a product of identical probability measures to itself. -/
theorem mp_pi_pointwise {ν : Measure α} [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι]
    (T : ι → α → α) (hT : ∀ i, MeasurePreserving (T i) ν ν) :
    MeasurePreserving (fun F : ι → α => fun i => T i (F i))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hmap : Measurable (fun F : ι → α => fun i => T i (F i)) :=
    measurable_pi_iff.mpr fun i => (hT i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmap, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun F : ι → α => fun i => T i (F i)) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi (fun i => (T i) ⁻¹' (s i)) := rfl
  rw [Measure.map_apply hmap (MeasurableSet.univ_pi hs), hpre,
    Measure.pi_pi (fun _ => ν) (fun i => (T i) ⁻¹' (s i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hT i).measurable (hs i), (hT i).map_eq]

/-- **Coordinate marginal:** precomposing with an injective index map pushes the big product
measure to the small product measure; the coordinates outside the image integrate to `1`. -/
theorem mp_pi_comp_injective {ν : Measure α} [IsProbabilityMeasure ν] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (θ : κ → ι) (hθ : Function.Injective θ) :
    MeasurePreserving (fun v : ι → α => fun j => v (θ j))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hmap : Measurable (fun v : ι → α => fun j => v (θ j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (θ j)
  refine ⟨hmap, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  classical
  set g : ι → Set α := fun i => {a : α | ∀ j : κ, θ j = i → a ∈ s j} with hgdef
  have hgmeas : ∀ i, MeasurableSet (g i) := by
    intro i
    have hi : g i = ⋂ j ∈ Finset.univ.filter (fun j : κ => θ j = i), s j := by
      ext a
      simp only [hgdef, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter]
    rw [hi]
    exact MeasurableSet.biInter (Finset.finite_toSet _).countable fun j _ => hs j
  have hpre : (fun v : ι → α => fun j => v (θ j)) ⁻¹' (Set.univ.pi s) = Set.univ.pi g := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi]
    constructor
    · intro h i _
      simp only [hgdef, Set.mem_setOf_eq]
      intro j hj
      have hjmem : v (θ j) ∈ s j := h j (Set.mem_univ j)
      rwa [hj] at hjmem
    · intro h j _
      have h2 : v (θ j) ∈ g (θ j) := h (θ j) (Set.mem_univ _)
      rw [hgdef, Set.mem_setOf_eq] at h2
      exact h2 j rfl
  have hg_apply (j : κ) : g (θ j) = s j := by
    ext a
    simp only [hgdef, Set.mem_setOf_eq]
    constructor
    · intro h
      exact h j rfl
    · intro h j' hj'
      have hj'j : j' = j := hθ hj'
      rw [hj'j]
      exact h
  have hg_out (i : ι) (hi : i ∉ Finset.univ.image θ) : g i = Set.univ := by
    ext a
    simp only [hgdef, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro j hj
    exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩) hi
  rw [Measure.map_apply hmap (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi _ g]
  have h1 : (∏ i : ι, ν (g i)) = ∏ i ∈ Finset.univ.image θ, ν (g i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    rw [hg_out i hi, measure_univ]
  have h2 : (∏ i ∈ Finset.univ.image θ, ν (g i)) = ∏ j : κ, ν (g (θ j)) := by
    refine Finset.prod_image (s := Finset.univ) ?_
    exact fun a _ b _ hab => hθ hab
  rw [h1, h2]
  exact Finset.prod_congr rfl fun j _ => by rw [hg_apply j]

/-- **Disjoint assembly:** identifying the index type with a two-block disjoint sum,
assembling the configuration blockwise pushes the product of the two block measures to the
full product measure. -/
theorem mp_pi_assembly {ν : Measure α} [IsProbabilityMeasure ν] {ι κ l : Type*}
    [Fintype ι] [Fintype κ] [Fintype l] (e : ι ≃ κ ⊕ l) :
    MeasurePreserving
      (fun p : (κ → α) × (l → α) => fun i => Sum.elim p.1 p.2 (e i))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν))
      (Measure.pi fun _ => ν) := by
  have hmap : Measurable
      (fun p : (κ → α) × (l → α) => fun i => Sum.elim p.1 p.2 (e i)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    rcases h : e i with j | k
    · simpa only [Sum.elim_inl] using (measurable_pi_apply j).comp measurable_fst
    · simpa only [Sum.elim_inr] using (measurable_pi_apply k).comp measurable_snd
  refine ⟨hmap, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun p : (κ → α) × (l → α) => fun i => Sum.elim p.1 p.2 (e i)) ⁻¹'
      (Set.univ.pi s)
      = (Set.univ.pi fun j => s (e.symm (Sum.inl j))) ×ˢ
        (Set.univ.pi fun k => s (e.symm (Sum.inr k))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j _ => ?_, fun k _ => ?_⟩
      · have hie : e (e.symm (Sum.inl j)) = Sum.inl j := e.apply_symm_apply _
        simpa only [hie, Sum.elim_inl] using
          h (e.symm (Sum.inl j)) (Set.mem_univ _)
      · have hie : e (e.symm (Sum.inr k)) = Sum.inr k := e.apply_symm_apply _
        simpa only [hie, Sum.elim_inr] using
          h (e.symm (Sum.inr k)) (Set.mem_univ _)
    · intro h i _
      rcases hie : e i with j | k
      · have hic : e.symm (Sum.inl j) = i := by rw [← hie, Equiv.symm_apply_apply]
        rw [Sum.elim_inl, ← hic]
        exact h.1 j (Set.mem_univ j)
      · have hic : e.symm (Sum.inr k) = i := by rw [← hie, Equiv.symm_apply_apply]
        rw [Sum.elim_inr, ← hic]
        exact h.2 k (Set.mem_univ k)
  rw [Measure.map_apply hmap (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi _ _, Measure.pi_pi _ _]
  have key : (∏ j : κ, ν (s (e.symm (Sum.inl j)))) * ∏ k : l, ν (s (e.symm (Sum.inr k)))
      = ∏ i : ι, ν (s i) := by
    rw [← Fintype.prod_sum_type (fun i' : κ ⊕ l => ν (s (e.symm i')))]
    exact Fintype.prod_bijective e.symm e.symm.bijective _ _ fun _ => rfl
  exact key

end PiToolkit


/-- The link measure is the nested product measure. -/
theorem wilsonHaarLinkMeasure_eq (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    wilsonHaarLinkMeasure N L
      = Measure.pi (fun _ : Lat4 L => Measure.pi fun _ : Fin 4 => suHaar N) := rfl

/-- **Currying:** flattening a link configuration into a configuration over the product index
`Lat4 L × Fin 4` carries the nested link product measure measure-preservingly to the flat
product measure. -/
theorem measurePreserving_curryLink (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    MeasurePreserving
      (fun (F : Lat4 L → Fin 4 → GaugeGroup N) (p : Lat4 L × Fin 4) => F p.1 p.2)
      (wilsonHaarLinkMeasure N L)
      (Measure.pi fun _ : Lat4 L × Fin 4 => suHaar N) := by
  letI := borel (GaugeGroup N)
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  have hmap : Measurable
      (fun (F : Lat4 L → Fin 4 → GaugeGroup N) (p : Lat4 L × Fin 4) => F p.1 p.2) := by
    refine measurable_pi_iff.mpr fun p => ?_
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmap, ?_⟩
  refine (Measure.pi_eq fun t ht => ?_).symm
  have hpre : (fun (F : Lat4 L → Fin 4 → GaugeGroup N) (p : Lat4 L × Fin 4) => F p.1 p.2) ⁻¹'
      (Set.univ.pi t)
      = Set.univ.pi fun x : Lat4 L => Set.univ.pi fun μ : Fin 4 => t (x, μ) := by
    ext F
    simp only [Set.mem_preimage, Set.mem_pi]
    constructor
    · intro h x _ μ _
      exact h (x, μ) (Set.mem_univ _)
    · intro h p _
      exact h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)
  rw [Measure.map_apply hmap (MeasurableSet.univ_pi ht), hpre]
  have hL : (wilsonHaarLinkMeasure N L)
      (Set.univ.pi fun x : Lat4 L => Set.univ.pi fun μ : Fin 4 => t (x, μ))
      = ∏ x : Lat4 L, ∏ μ : Fin 4, suHaar N (t (x, μ)) := by
    rw [wilsonHaarLinkMeasure_eq, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    show (Measure.pi fun _ : Fin 4 => suHaar N) (Set.univ.pi fun μ : Fin 4 => t (x, μ))
      = ∏ μ : Fin 4, suHaar N (t (x, μ))
    exact Measure.pi_pi (fun _ : Fin 4 => suHaar N) (fun μ : Fin 4 => t (x, μ))
  rw [hL]
  exact (Fintype.prod_prod_type (fun p : Lat4 L × Fin 4 => suHaar N (t p))).symm

end Imscribing.YangMills.CanonicalHaar4D

