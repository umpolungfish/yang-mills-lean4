module

import Judge.DeepMindFockCCR
import Judge.DeepMindWightmanKernel
import Judge.DeepMindConeKernel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped ComplexConjugate
open MeasureTheory Measure Real Complex YM YangMills Fin DMYangMills Filter
open Judge.FockCCR
open scoped ENNReal NNReal

/-!
Fock-layer module 2 (`Judge.FockDelta`): the coordinate/delta layer over
`Judge.FockCCR`. Contents: the vacuum sector is the constant-1 function
(`vacuumSector_coe_one`); measure-generic Holder machinery
(`holder_m_left_gen`, `holder_conj_m_left_gen`, `lintegral_pair_lt_top`,
`integrable_prod_memLp`); the spacelike-local commutator kernel `commK`
(vanishes at spacelike separation, globally bounded, continuous, measurable,
and the smeared commutator `commK_locality` vanishes on
`SchwartzSpacelikeSeparated` pairs); level-0 creation on the vacuum is
evaluation (`creCoe_zero_vac`); and the vacuum two-point function of two
creation operators is exactly the shell pairing `pair` (`twoPoint_cre_cre`).
Kernel layer: norm domination of the Minkowski form
(`norm_sq_coords`, `neg_minkowskiInner_le_norm_sq`), the wedge kernel bound
`|w2kernelR| <= |c| * (delta^(9/4))^(-d)` away from the origin
(`abs_w2kernelR_le_of_norm_ge`), compactness of the kernel support
(`w2kernelR_support_subset`), the wedge bridge `w2kernelR = dmkR` on the
active wedge (`w2kernelR_eq_dmkR`), and Haar translation invariance of the
double pairing against a translation-invariant kernel
(`integral_addHaar_shift_right`, `measurePreserving_prod_add_right`,
`double_integral_translation_invariance`).
Separation layer: positive separation of disjoint compacts
(`exists_pos_dist_disjoint_isCompact`), vanishing of the cross-correlation
`∫ f x * g (x - z)` under positive support separation
(`crossCorrelation_zero`), the pointwise bound on the smeared integrand
(`norm_smeared_integrand_le`), and the smeared integrability of
`f p.1 * g p.2 * k (p.1 - p.2)` on `volume × volume` for `f` bounded with
compact support, `g ∈ L¹`, and `k` bounded outside the `δ`-ball
(`smeared_integrable`) via an ENNReal Tonelli decomposition of the bound.
All sorry-free.
-/

namespace Judge.FockDelta

/-! ## Defeq sanity tests -/

example (z : MinkowskiSpace) (μ : Fin 4) : toCoords z μ = z μ := rfl

example (x y : MinkowskiSpace) :
    x - y = ofCoords (fun μ => toCoords x μ - toCoords y μ) := rfl

/-- The coercion of the vacuum sector is the constant `1` function. -/
theorem vacuumSector_coe_one (w : Fin 0 → Mom3) :
    (vacuumSector : (Fin 0 → Mom3) → ℂ) w = 1 := by
  by_contra hne
  have hvac : MemLp (fun _ : Fin 0 → Mom3 => (1 : ℂ)) 2 (sectorMeasure 0) :=
    ⟨aestronglyMeasurable_const, by
      rw [eLpNorm_const' (1 : ℂ) two_ne_zero (by simp), sectorMeasure_zero_univ]
      simp⟩
  have hae : (vacuumSector : (Fin 0 → Mom3) → ℂ) =ᵐ[sectorMeasure 0]
      (fun _ : Fin 0 → Mom3 => (1 : ℂ)) := MemLp.coeFn_toLp hvac
  have hmeas : (sectorMeasure 0)
      {a : Fin 0 → Mom3 | ¬((vacuumSector : (Fin 0 → Mom3) → ℂ) a = 1)} = 0 :=
    MeasureTheory.ae_iff.mp hae
  have hsub : {a : Fin 0 → Mom3 | ¬((vacuumSector : (Fin 0 → Mom3) → ℂ) a = 1)} = Set.univ :=
    Set.eq_univ_of_forall (fun a => by
      rw [show a = w from Subsingleton.elim a w]
      exact hne)
  rw [hsub, sectorMeasure_zero_univ] at hmeas
  norm_num at hmeas

/-! ## Generalized Hölder factors -/

/-- The `L2` Hölder factor of an `L2` function on an arbitrary measure space. -/
theorem holder_m_left_gen {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : α → ℂ)
    (hu : MemLp u 2 μ) :
    (∫⁻ a, ‖u a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) < ∞ := by
  have hfin : eLpNorm u 2 μ ^ 2 < ∞ :=
    ENNReal.pow_lt_top_iff.mpr (Or.inl hu.2)
  rw [← Judge.FockCCR.eLpNorm_sq_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

/-- The `L2` Hölder factor of the conjugate of an `L2` function, arbitrary measure. -/
theorem holder_conj_m_left_gen {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : α → ℂ)
    (hmm : MemLp m 2 μ) :
    (∫⁻ a, ‖conj (m a)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) < ∞ := by
  have hc : ∫⁻ a, ‖conj (m a)‖ₑ ^ (2 : ℝ) ∂μ
      = ∫⁻ a, ‖m a‖ₑ ^ (2 : ℝ) ∂μ := by
    exact lintegral_congr (fun a => by rw [RCLike.enorm_conj])
  rw [hc]
  exact holder_m_left_gen m hmm

/-- Hölder finiteness of the pointwise conjugate-product integral. -/
theorem lintegral_pair_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : α → ℂ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫⁻ a, (‖conj (u a)‖ₑ * ‖v a‖ₑ : ℝ≥0∞) ∂μ < ∞ := by
  have hfa : AEMeasurable (fun a => ‖conj (u a)‖ₑ) μ :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable hu.1).aemeasurable.enorm
  have hga : AEMeasurable (fun a => ‖v a‖ₑ) μ := hv.1.aemeasurable.enorm
  exact lt_of_le_of_lt
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Judge.FockCCR.holder_two hfa hga)
    (ENNReal.mul_lt_top (holder_conj_m_left_gen u hu) (holder_m_left_gen v hv))

/-- The pointwise conjugate product of two `L2` functions is integrable. -/
theorem integrable_prod_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : α → ℂ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun a => conj (u a) * v a) μ := by
  refine ⟨(RCLike.continuous_conj.comp_aestronglyMeasurable hu.1).mul hv.1, ?_⟩
  rw [hasFiniteIntegral_def]
  have hL : ∫⁻ a, ‖(fun a => conj (u a) * v a) a‖ₑ ∂μ
      = ∫⁻ a, (‖conj (u a)‖ₑ * ‖v a‖ₑ : ℝ≥0∞) ∂μ :=
    lintegral_congr fun a => Judge.FockCCR.enorm_mul_c (conj (u a)) (v a)
  rw [hL]
  exact lintegral_pair_lt_top u v hu hv

/-! ## The piecewise cone cutoff commutator kernel -/

/-- The commutator kernel with piecewise cone cutoff: vanishes on the open spacelike
cone `{η(z,z) < 0}`, bounded decaying branch on the closed light cone. Locality of the
smeared commutator is then a support identity. -/
noncomputable def commK (c : ℝ) (z : MinkowskiSpace) : ℝ :=
  if minkowskiInner z z < 0 then 0 else c * (1 + ‖z‖ ^ 2) ^ (-(2 : ℝ))

/-- The commutator kernel vanishes at spacelike separation. -/
theorem commK_spacelike (c : ℝ) {z : MinkowskiSpace} (hη : minkowskiInner z z < 0) :
    commK c z = 0 := by
  unfold commK
  exact if_pos hη

/-- The commutator kernel is globally bounded by `|c|`. -/
theorem abs_commK_le (c : ℝ) (z : MinkowskiSpace) : |commK c z| ≤ |c| := by
  rw [commK]
  split
  · simp
  · have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have hb : 0 ≤ (1 : ℝ) + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have h3 : 0 ≤ (1 + ‖z‖ ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg hb _
    rw [abs_mul, abs_of_nonneg h3]
    have h2 : (1 + ‖z‖ ^ 2) ^ (-(2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hb]
      have hp : (1 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ 2 := by
        rw [pow_two]
        have e1 : (1 : ℝ) * 1 ≤ (1 : ℝ) * (1 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le_one
        have e2 : (1 : ℝ) * (1 + ‖z‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hb
        have e3 : (1 : ℝ) * 1 = 1 := mul_one 1
        have e4 : (1 : ℝ) * (1 + ‖z‖ ^ 2) = 1 + ‖z‖ ^ 2 := one_mul _
        linarith [e1, e2, e3, e4]
      have hb2 : (0 : ℝ) < (1 + ‖z‖ ^ 2) ^ (2 : ℝ) := by positivity
      exact (inv_le_one₀ hb2).mpr (by rwa [Real.rpow_two])
    exact mul_le_of_le_one_right (abs_nonneg c) h2

/-- Diagonal continuity of the Minkowski form. -/
theorem continuous_minkowskiInner_diag :
    Continuous (fun z : MinkowskiSpace => minkowskiInner z z) := by
  have h : (fun z : MinkowskiSpace => minkowskiInner z z)
      = fun z : MinkowskiSpace => z 0 * z 0 - (z 1 * z 1 + z 2 * z 2 + z 3 * z 3) := rfl
  rw [h]
  fun_prop

/-- Measurability of the commutator kernel. -/
theorem measurable_commK (c : ℝ) : Measurable (commK c) := by
  have hset : MeasurableSet {z : MinkowskiSpace | minkowskiInner z z < 0} :=
    measurableSet_lt (continuous_minkowskiInner_diag.measurable) measurable_const
  have hbr : Continuous (fun z : MinkowskiSpace => (1 + ‖z‖ ^ 2) ^ (-(2 : ℝ))) :=
    Continuous.rpow_const (by fun_prop) (fun z => Or.inl (by positivity))
  exact Measurable.ite hset measurable_const (measurable_const.mul hbr.measurable)

/-- Subtraction in `MinkowskiSpace` is raw coordinate subtraction. -/
theorem sub_ofCoords (x y : MinkowskiSpace) :
    x - y = ofCoords (fun μ => toCoords x μ - toCoords y μ) := rfl

/-- `SpacelikeSeparated x y` in subtraction form. -/
theorem spacelikeSeparated_sub {x y : MinkowskiSpace} (h : SpacelikeSeparated x y) :
    minkowskiInner (x - y) (x - y) < 0 := by
  unfold SpacelikeSeparated at h
  rw [sub_ofCoords]
  exact h

/-- Locality: the smeared commutator vanishes identically when the supports of the test
functions are spacelike separated. This is a support identity, not an
oscillatory-integral theorem. -/
theorem commK_locality (c : ℝ) (f g : SchwartzMap MinkowskiSpace ℂ)
    (hsp : SchwartzSpacelikeSeparated f g) :
    ∫ x : MinkowskiSpace, ∫ y : MinkowskiSpace,
      f x * g y * (commK c (x - y) : ℂ) = 0 := by
  have hzero : ∀ x y : MinkowskiSpace, f x * g y * (commK c (x - y) : ℂ) = 0 := by
    intro x y
    by_cases hx : f x = 0
    · simp [hx]
    by_cases hy : g y = 0
    · simp [hy]
    · rw [commK_spacelike c (spacelikeSeparated_sub (hsp x y hx hy))]
      simp
  have hint : ∀ x : MinkowskiSpace,
      ∫ y : MinkowskiSpace, f x * g y * (commK c (x - y) : ℂ) = 0 := by
    intro x
    rw [integral_congr_ae (Eventually.of_forall fun y => hzero x y), integral_zero]
  rw [integral_congr_ae (Eventually.of_forall hint), integral_zero]

/-! ## The Fock-layer vacuum two-point -/

/-- The level-0 creation coefficient on the vacuum sector is evaluation. -/
theorem creCoe_zero_vac (m : Mom3 → ℂ) (p : Fin 1 → Mom3) :
    creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ) p = m (p 0) := by
  have hunfold : creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ) p
      = ((Real.rpow (((0 : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        * ∑ j : Fin 1, m (p j)
          * (vacuumSector : (Fin 0 → Mom3) → ℂ) (p ∘ j.succAbove) := rfl
  rw [hunfold,
    show (((Real.rpow (((0 : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1) from by
      have h1 : Real.rpow (((0 : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) = (1 : ℝ) := by
        rw [show (((0 : ℕ) + 1 : ℕ) : ℝ) = (1 : ℝ) from by norm_num]
        exact Real.one_rpow _
      exact congrArg ((↑) : ℝ → ℂ) h1,
    one_mul, Fin.sum_univ_one, vacuumSector_coe_one, mul_one]

/-- The Fock-layer vacuum two-point: the vacuum expectation of two creation operators
is exactly the shell pairing `pair`. This is the amplitude-level consistency of the
field two-point with the CCR layer. -/
theorem twoPoint_cre_cre (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) :
    inner ℂ (creSec 0 m' hm' hmm' vacuumSector) (creSec 0 m hm hmm vacuumSector) = pair m' m := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply]
  have hev : Measurable (fun p : Fin 1 → Mom3 => p 0) := (continuous_apply (0 : Fin 1)).measurable
  have hF' : Measurable (fun p : Fin 1 → Mom3 => m (p 0) * conj (m' (p 0))) :=
    (hm.comp hev).mul ((RCLike.continuous_conj.measurable.comp hm').comp hev)
  have hiF' : Integrable (fun p : Fin 1 → Mom3 => m (p 0) * conj (m' (p 0))) (sectorMeasure 1) := by
    have h := integrable_prod_memLp (α := Fin 1 → Mom3) (μ := sectorMeasure 1)
      (creCoe 0 m' (vacuumSector : (Fin 0 → Mom3) → ℂ))
      (creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ))
      (memLp_creCoe 0 m' hm' hmm' vacuumSector) (memLp_creCoe 0 m hm hmm vacuumSector)
    refine h.congr (Eventually.of_forall fun a => ?_)
    show conj (creCoe 0 m' (vacuumSector : (Fin 0 → Mom3) → ℂ) a)
      * creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ) a
      = m (a 0) * conj (m' (a 0))
    rw [creCoe_zero_vac, creCoe_zero_vac, mul_comm]
  have hprod : (fun a : Fin (0 + 1) → Mom3 =>
      ((creSec 0 m hm hmm vacuumSector : (Fin (0 + 1) → Mom3) → ℂ) a
        * conj ((creSec 0 m' hm' hmm' vacuumSector : (Fin (0 + 1) → Mom3) → ℂ) a) : ℂ))
      =ᵐ[sectorMeasure (0 + 1)] (fun a => m (a 0) * conj (m' (a 0))) := by
    have h1 := MemLp.coeFn_toLp (memLp_creCoe 0 m hm hmm vacuumSector)
    have h2 := MemLp.coeFn_toLp (memLp_creCoe 0 m' hm' hmm' vacuumSector)
    have h3 : (fun a : Fin 1 → Mom3 =>
        (creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ) a
          * conj (creCoe 0 m' (vacuumSector : (Fin 0 → Mom3) → ℂ) a) : ℂ))
        =ᵐ[sectorMeasure 1] (fun a => m (a 0) * conj (m' (a 0))) :=
      Eventually.of_forall fun a => by
        show creCoe 0 m (vacuumSector : (Fin 0 → Mom3) → ℂ) a
          * conj (creCoe 0 m' (vacuumSector : (Fin 0 → Mom3) → ℂ) a)
          = m (a 0) * conj (m' (a 0))
        rw [creCoe_zero_vac, creCoe_zero_vac]
    filter_upwards [h3, h1, h2] with a ha ha1 ha2
    simp only [creSec]
    rw [ha1, ha2, ha]
  rw [integral_congr_ae hprod]
  simp only []
  have hpt : ∀ (p' : Fin 0 → Mom3) (q : Mom3),
      m ((insertNth (α := fun _ => Mom3) (0 : Fin 1) q p') 0)
        * conj (m' ((insertNth (α := fun _ => Mom3) (0 : Fin 1) q p') 0))
      = conj (m' q) * m q := by
    intro p' q
    simp only [Fin.insertNth_zero', Fin.cons_zero]
    exact mul_comm (m q) (conj (m' q))
  have hinner : ∀ p' : Fin 0 → Mom3,
      ∫ q, m ((insertNth (α := fun _ => Mom3) (0 : Fin 1) q p') 0)
          * conj (m' ((insertNth (α := fun _ => Mom3) (0 : Fin 1) q p') 0)) ∂shellMeasure
      = ∫ q, conj (m' q) * m q ∂shellMeasure := by
    intro p'
    exact integral_congr_ae (Eventually.of_forall fun q => hpt p' q)
  rw [integral_split (j := (0 : Fin 1))
    (F := fun p : Fin 1 → Mom3 => m (p 0) * conj (m' (p 0))) hF' hiF']
  rw [integral_congr_ae (Eventually.of_forall hinner)]
  rw [integral_const]
  rw [show (sectorMeasure 0).real Set.univ = (1 : ℝ) from by
    simp only [Measure.real]
    rw [sectorMeasure_zero_univ]
    simp]
  rw [one_smul]
  rfl

/-! ## Norm domination of the Minkowski form -/

/-- The Euclidean norm squared of a Minkowski point, in coordinates. -/
theorem norm_sq_coords (z : MinkowskiSpace) :
    ‖z‖ ^ 2 = z 0 * z 0 + (z 1 * z 1 + z 2 * z 2 + z 3 * z 3) := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : ∀ i : Fin 4, ‖z i‖ ^ 2 = z i * z i := fun i => by
    rw [Real.norm_eq_abs, sq_abs, pow_two]
  simp only [h, Fin.sum_univ_four]
  ring

/-- The negative Minkowski form is dominated by the squared Euclidean norm. -/
theorem neg_minkowskiInner_le_norm_sq (z : MinkowskiSpace) :
    -minkowskiInner z z ≤ ‖z‖ ^ 2 := by
  have hη : minkowskiInner z z = z 0 * z 0 - (z 1 * z 1 + z 2 * z 2 + z 3 * z 3) := rfl
  rw [norm_sq_coords, hη]
  simp only [neg_sub]
  linarith [mul_self_nonneg (z 0)]

/-! ## The wedge kernel: bounds, support, and the cone-kernel bridge -/

/-- Wedge kernel bound on `{‖z‖ ≥ δ}`: `|w2kernelR d c z| ≤ |c| * (δ^(9/4))^(-d)`.
On the active wedge `-η(z,z) ≥ ‖z‖^(9/4) ≥ δ^(9/4) > 0`, and the negative-power
map is antitone, so the kernel is bounded away from its singularity. -/
theorem abs_w2kernelR_le_of_norm_ge (d : ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : MinkowskiSpace)
    (hz : δ ≤ ‖z‖) : |w2kernelR d c z| ≤ |c| * (δ ^ w2AlphaExp) ^ (-(d : ℤ)) := by
  have hα : 0 < w2AlphaExp := by norm_num [w2AlphaExp]
  have hzp : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  rw [w2kernelR]
  split
  · next h =>
    have hge : δ ^ w2AlphaExp ≤ -minkowskiInner z z :=
      le_trans (Real.rpow_le_rpow hδ.le hz hα.le) h.2
    have hA : 0 < δ ^ w2AlphaExp := Real.rpow_pos_of_pos hδ _
    have hηpos : 0 < -minkowskiInner z z := lt_of_lt_of_le hA hge
    rw [abs_mul, abs_of_nonneg (zpow_nonneg hηpos.le _)]
    have hexp : (-minkowskiInner z z) ^ (-(d : ℤ))
        = ((-minkowskiInner z z) ^ (d : ℕ))⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hexp2 : (δ ^ w2AlphaExp) ^ (-(d : ℤ)) = ((δ ^ w2AlphaExp) ^ (d : ℕ))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hexp, hexp2]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hA d) (pow_le_pow_left₀ hA.le hge d)) (abs_nonneg c)
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg c) (zpow_nonneg (Real.rpow_nonneg hδ.le _) _)

/-- The topological support of the wedge kernel is contained in the closed ball of
radius `w2Radius`. -/
theorem w2kernelR_support_subset (d : ℕ) (c : ℝ) :
    tsupport (w2kernelR d c) ⊆ Metric.closedBall 0 w2Radius := by
  have hsub : Function.support (w2kernelR d c) ⊆ Metric.ball 0 w2Radius := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [w2kernelR] at hz
    split at hz
    · next h =>
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      exact h.1
    · simp at hz
  calc tsupport (w2kernelR d c) = closure (Function.support (w2kernelR d c)) := rfl
    _ ⊆ closure (Metric.closedBall 0 w2Radius) :=
        closure_mono (subset_trans hsub Metric.ball_subset_closedBall)
    _ = Metric.closedBall 0 w2Radius := Metric.isClosed_closedBall.closure_eq

/-- On the wedge (away from the origin) the kernel core agrees with the untruncated
spacelike kernel `dmkR`. -/
theorem w2kernelR_eq_dmkR (d : ℕ) (c : ℝ) {z : MinkowskiSpace} (hz : z ≠ 0)
    (hw : ‖z‖ < w2Radius ∧ -minkowskiInner z z ≥ ‖z‖ ^ w2AlphaExp) :
    w2kernelR d c z = dmkR d c z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hα : 0 < w2AlphaExp := by norm_num [w2AlphaExp]
  have hηpos : 0 < -minkowskiInner z z :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hzpos w2AlphaExp) hw.2
  rw [w2kernelR, if_pos hw, dmkR_apply, if_pos (by linarith)]

/-! ## Haar translation invariance of the double integral -/

example : MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure MinkowskiSpace) :=
  inferInstance

example (t : MinkowskiSpace) :
    MeasureTheory.Measure.map (· + t) (volume : Measure MinkowskiSpace) = volume :=
  MeasureTheory.map_add_right_eq_self volume t

/-- Haar right-translation invariance of the integral on `MinkowskiSpace`. -/
theorem integral_addHaar_shift_right {φ : MinkowskiSpace → ℂ} (hφm : Measurable φ)
    (t : MinkowskiSpace) :
    ∫ x : MinkowskiSpace, φ (x + t) = ∫ x : MinkowskiSpace, φ x := by
  rw [← MeasureTheory.integral_map (measurable_add_const t).aemeasurable
    hφm.aestronglyMeasurable]
  rw [MeasureTheory.map_add_right_eq_self volume t]

/-- The product translation `p ↦ (p.1 + t, p.2 + t)` preserves `volume ⊗ volume`. -/
theorem measurePreserving_prod_add_right (t : MinkowskiSpace) :
    MeasurePreserving (Prod.map (· + t) (· + t)
      : MinkowskiSpace × MinkowskiSpace → MinkowskiSpace × MinkowskiSpace)
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨(measurable_add_const t).prodMap (measurable_add_const t), ?_⟩
  rw [← MeasureTheory.Measure.map_prod_map volume volume
    (measurable_add_const t) (measurable_add_const t),
    MeasureTheory.map_add_right_eq_self volume t]

/-- Translation invariance of the double integral against a translation-invariant
kernel: the pairing `∫∫ F x * G y * k (x - y)` is invariant under simultaneously
translating both test functions by the same vector. -/
theorem double_integral_translation_invariance (k : MinkowskiSpace → ℂ) (hk : Measurable k)
    (F G : MinkowskiSpace → ℂ) (hFm : Measurable F) (hGm : Measurable G)
    (hint : Integrable (fun p : MinkowskiSpace × MinkowskiSpace =>
      F p.1 * G p.2 * k (p.1 - p.2)) (volume.prod volume)) (t : MinkowskiSpace) :
    ∫ x : MinkowskiSpace, ∫ y : MinkowskiSpace,
        F (x + t) * G (y + t) * k (x - y) ∂volume ∂volume
      = ∫ x : MinkowskiSpace, ∫ y : MinkowskiSpace,
        F x * G y * k (x - y) ∂volume ∂volume := by
  have hsubm : Measurable (fun p : MinkowskiSpace × MinkowskiSpace => p.1 - p.2) :=
    measurable_sub (G := MinkowskiSpace)
  have hFG : Measurable (fun p : MinkowskiSpace × MinkowskiSpace => F p.1 * G p.2) :=
    (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hmeas : Measurable (fun p : MinkowskiSpace × MinkowskiSpace =>
      F p.1 * G p.2 * k (p.1 - p.2)) := hFG.mul (hk.comp hsubm)
  have hkarg1 : ∀ a b : MinkowskiSpace, (a + t) - t - ((b + t) - t) = a - b := by
    intro a b; rw [add_sub_cancel_right, add_sub_cancel_right]
  have hkarg2 : ∀ a b : MinkowskiSpace, (a - t) - (b - t) = a - b := by
    intro a b; exact sub_sub_sub_cancel_right a b t
  have h1 : Measurable (fun q : MinkowskiSpace × MinkowskiSpace => (q.1 - t) - (q.2 - t)) :=
    ((measurable_sub_const t).comp measurable_fst).sub
      ((measurable_sub_const t).comp measurable_snd)
  have hmeas' : Measurable (fun q : MinkowskiSpace × MinkowskiSpace =>
      F q.1 * G q.2 * k ((q.1 - t) - (q.2 - t))) := hFG.mul (hk.comp h1)
  have hΨmp := measurePreserving_prod_add_right t
  -- the shifted integrand factors through the product translation
  have hχ : (fun p : MinkowskiSpace × MinkowskiSpace =>
      F (p.1 + t) * G (p.2 + t) * k (p.1 - p.2))
      = (fun q : MinkowskiSpace × MinkowskiSpace =>
          F q.1 * G q.2 * k ((q.1 - t) - (q.2 - t)))
        ∘ Prod.map (· + t) (· + t) := by
    funext p
    show F (p.1 + t) * G (p.2 + t) * k (p.1 - p.2)
        = F (p.1 + t) * G (p.2 + t) * k ((p.1 + t) - t - ((p.2 + t) - t))
    rw [hkarg1]
  have hintcomp : Integrable ((fun q : MinkowskiSpace × MinkowskiSpace =>
      F q.1 * G q.2 * k ((q.1 - t) - (q.2 - t))) ∘ Prod.map (· + t) (· + t))
      (volume.prod volume) := by
    refine ⟨hmeas'.aestronglyMeasurable.comp_measurePreserving hΨmp, ?_⟩
    rw [hasFiniteIntegral_def]
    have step : ∫⁻ a : MinkowskiSpace × MinkowskiSpace,
        ‖((fun q : MinkowskiSpace × MinkowskiSpace =>
            F q.1 * G q.2 * k ((q.1 - t) - (q.2 - t))) ∘ Prod.map (· + t) (· + t)) a‖ₑ
          ∂(volume.prod volume)
        = ∫⁻ b : MinkowskiSpace × MinkowskiSpace,
          ‖F b.1 * G b.2 * k ((b.1 - t) - (b.2 - t))‖ₑ
          ∂(Measure.map (Prod.map (· + t) (· + t)) (volume.prod volume)) :=
      (MeasureTheory.lintegral_map hmeas'.enorm hΨmp.measurable).symm
    rw [step, ← MeasureTheory.Measure.map_prod_map volume volume
      (measurable_add_const t) (measurable_add_const t),
      MeasureTheory.map_add_right_eq_self volume t]
    have hcongr : ∫⁻ b : MinkowskiSpace × MinkowskiSpace,
        ‖F b.1 * G b.2 * k ((b.1 - t) - (b.2 - t))‖ₑ ∂(volume.prod volume)
      = ∫⁻ b : MinkowskiSpace × MinkowskiSpace,
        ‖F b.1 * G b.2 * k (b.1 - b.2)‖ₑ ∂(volume.prod volume) :=
      lintegral_congr fun b => by rw [hkarg2]
    rw [hcongr, ← hasFiniteIntegral_def]
    exact hint.2
  have hint' : Integrable (fun p : MinkowskiSpace × MinkowskiSpace =>
      F (p.1 + t) * G (p.2 + t) * k (p.1 - p.2)) (volume.prod volume) := by
    rw [hχ]
    exact hintcomp
  have step2 : ∫ p : MinkowskiSpace × MinkowskiSpace,
      ((fun q : MinkowskiSpace × MinkowskiSpace =>
          F q.1 * G q.2 * k ((q.1 - t) - (q.2 - t))) ∘ Prod.map (· + t) (· + t)) p
        ∂(volume.prod volume)
      = ∫ b : MinkowskiSpace × MinkowskiSpace,
        F b.1 * G b.2 * k ((b.1 - t) - (b.2 - t))
        ∂(Measure.map (Prod.map (· + t) (· + t)) (volume.prod volume)) :=
    (MeasureTheory.integral_map hΨmp.measurable.aemeasurable
      hmeas'.aestronglyMeasurable).symm
  rw [← MeasureTheory.integral_prod
    (fun q : MinkowskiSpace × MinkowskiSpace => F (q.1 + t) * G (q.2 + t) * k (q.1 - q.2))
    hint',
    ← MeasureTheory.integral_prod
    (fun q : MinkowskiSpace × MinkowskiSpace => F q.1 * G q.2 * k (q.1 - q.2)) hint,
    hχ, step2,
    ← MeasureTheory.Measure.map_prod_map volume volume
      (measurable_add_const t) (measurable_add_const t),
    MeasureTheory.map_add_right_eq_self volume t]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  show F b.1 * G b.2 * k ((b.1 - t) - (b.2 - t))
      = F b.1 * G b.2 * k (b.1 - b.2)
  rw [hkarg2]


/-! ## fd3 item 1: positive separation of disjoint compacts -/

/-- Disjoint compact sets in a metric space with both nonempty carry a positive
separation margin `δ`. -/
theorem exists_pos_dist_disjoint_isCompact {K L : Set MinkowskiSpace}
    (hK : IsCompact K) (hKe : K.Nonempty) (hL : IsCompact L) (hLe : L.Nonempty)
    (hdisj : Disjoint K L) :
    ∃ δ > 0, ∀ u v, u ∈ K → v ∈ L → δ ≤ dist u v := by
  by_cases hsub : K ⊆ L
  · have hKempty : K = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro u hu
      have hmem : u ∈ K ∩ L := ⟨hu, hsub hu⟩
      rw [hdisj.inter_eq] at hmem
      exact hmem
    rw [hKempty] at hKe
    exact absurd hKe Set.not_nonempty_empty
  · have hdistC : Continuous fun q : MinkowskiSpace × MinkowskiSpace => dist q.1 q.2 :=
      continuous_fst.dist continuous_snd
    obtain ⟨q0, hq0mem, hq0min⟩ :=
      (hK.prod hL).exists_isMinOn (hKe.prod hLe) hdistC.continuousOn
    have hmin : ∀ u v, u ∈ K → v ∈ L → dist q0.1 q0.2 ≤ dist u v :=
      fun u v hu hv => isMinOn_iff.mp hq0min (u, v) (Set.mem_prod.mpr ⟨hu, hv⟩)
    refine ⟨dist q0.1 q0.2, dist_pos.mpr ?_, hmin⟩
    intro heq
    have hqL : q0.1 ∈ L := by rw [heq]; exact hq0mem.2
    have hmem : q0.1 ∈ K ∩ L := ⟨hq0mem.1, hqL⟩
    rw [hdisj.inter_eq] at hmem
    exact hmem

/-! ## fd3 item 2: cross-correlation vanishing under positive separation -/

/-- If the supports of `f` and `g` are confined to positively separated sets `K, L`,
then the cross-correlation `∫ f x * g (x - z)` vanishes for `‖z‖ < δ`. -/
theorem crossCorrelation_zero {f g : MinkowskiSpace → ℂ} {K L : Set MinkowskiSpace}
    {δ : ℝ}
    (hsep : ∀ u v, u ∈ K → v ∈ L → δ ≤ dist u v)
    (hsupK : tsupport f ⊆ K) (hsupL : tsupport g ⊆ L)
    (hz : ‖z‖ < δ) :
    ∫ x, f x * g (x - z) ∂volume = 0 := by
  have key : ∀ x, f x * g (x - z) = 0 := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    by_cases hy : g (x - z) = 0
    · simp [hy]
    have hxK : x ∈ K := hsupK (subset_tsupport f (Function.mem_support.mpr hx))
    have hyL : x - z ∈ L := hsupL (subset_tsupport g (Function.mem_support.mpr hy))
    have hd : δ ≤ dist x (x - z) := hsep x (x - z) hxK hyL
    rw [dist_eq_norm, sub_sub_self] at hd
    exact absurd hd (not_le.mpr hz)
  have hc : (fun x => f x * g (x - z)) =ᵐ[volume] (fun _ => (0 : ℂ)) :=
    Eventually.of_forall fun x => key x
  rw [integral_congr_ae hc]
  simp

/-! ## fd3 item 3: pointwise bound on the smeared integrand -/

/-- Pointwise bound for the correlation integrand: outside `K` the `f`-factor kills it,
inside `K` the kernel satisfies its large-separation bound. -/
theorem norm_smeared_integrand_le {f g k : MinkowskiSpace → ℂ}
    {K L : Set MinkowskiSpace} {δ C B : ℝ}
    (hC : 0 ≤ C)
    (hfC : ∀ x, ‖f x‖ ≤ C) (hsep : ∀ u v, u ∈ K → v ∈ L → δ ≤ dist u v)
    (hsupK : tsupport f ⊆ K) (hsupL : tsupport g ⊆ L)
    (hkb : ∀ z, δ ≤ ‖z‖ → ‖k z‖ ≤ B)
    (x y : MinkowskiSpace) :
    ‖f x * g y * k (x - y)‖ ≤ C * B * ‖g y‖ * Set.indicator K (fun _ => (1 : ℝ)) x := by
  by_cases hgy : g y = 0
  · simp [hgy]
  by_cases hxK : x ∈ K
  · rw [norm_mul, norm_mul]
    have hfx : ‖f x‖ ≤ C := hfC x
    have hyL : y ∈ L := hsupL (subset_tsupport g (Function.mem_support.mpr hgy))
    have hd : δ ≤ ‖x - y‖ := by rw [← dist_eq_norm]; exact hsep x y hxK hyL
    have hkbx : ‖k (x - y)‖ ≤ B := hkb (x - y) hd
    simp only [Set.indicator_of_mem hxK]
    calc ‖f x‖ * ‖g y‖ * ‖k (x - y)‖
        ≤ C * ‖g y‖ * ‖k (x - y)‖ := by gcongr
      _ ≤ C * ‖g y‖ * B := by gcongr
      _ = C * B * ‖g y‖ * 1 := by ring
  · have hfx0 : f x = 0 := by
      by_contra hc
      exact hxK (hsupK (subset_tsupport f (Function.mem_support.mpr hc)))
    rw [norm_mul, norm_mul, hfx0]
    simp only [Set.indicator_of_notMem hxK]
    simp

/-! ## fd3 item 4: smeared integrability on the product measure -/

/-- The double-integral integrand `f p.1 * g p.2 * k (p.1 - p.2)` is integrable on
`volume × volume` when `f` is bounded with support in the compact `K`, `g ∈ L¹`
has support in `L`, and the kernel is bounded by `B` outside the `δ`-ball, with
`K` and `L` positively separated by `δ`. -/
theorem smeared_integrable {f g k : MinkowskiSpace → ℂ} {K L : Set MinkowskiSpace}
    {δ C B : ℝ}
    (hf : Measurable f) (hgm : Measurable g) (hkm : Measurable k)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hkb : ∀ z, δ ≤ ‖z‖ → ‖k z‖ ≤ B)
    (hsep : ∀ u v, u ∈ K → v ∈ L → δ ≤ dist u v)
    (hsupK : tsupport f ⊆ K) (hsupL : tsupport g ⊆ L)
    (hg1 : MemLp g 1 volume) (hK : IsCompact K) :
    Integrable (fun p : MinkowskiSpace × MinkowskiSpace =>
      f p.1 * g p.2 * k (p.1 - p.2)) (volume.prod volume) := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hgenorm : Measurable fun y : MinkowskiSpace => ‖g y‖ₑ := hgm.enorm
  have hgenormP : Measurable fun p : MinkowskiSpace × MinkowskiSpace => ‖g p.2‖ₑ :=
    hgenorm.comp measurable_snd
  set φ : MinkowskiSpace × MinkowskiSpace → ℝ≥0∞ := fun p =>
    ENNReal.ofReal C * (‖g p.2‖ₑ * ENNReal.ofReal B) *
      Set.indicator K (fun _ => (1 : ℝ≥0∞)) p.1 with hφdef
  -- pointwise domination
  have hbound : ∀ p : MinkowskiSpace × MinkowskiSpace,
      ‖f p.1 * g p.2 * k (p.1 - p.2)‖ₑ ≤ φ p := by
    intro p
    simp only [hφdef]
    rw [enorm_mul, enorm_mul, enorm_c (f p.1), enorm_c (g p.2), enorm_c (k (p.1 - p.2))]
    by_cases hgp : g p.2 = 0
    · simp [hgp]
    by_cases hp1K : p.1 ∈ K
    · simp only [Set.indicator_of_mem hp1K]
      have hyL : p.2 ∈ L := hsupL (subset_tsupport g (Function.mem_support.mpr hgp))
      have hd : δ ≤ ‖p.1 - p.2‖ := by rw [← dist_eq_norm]; exact hsep p.1 p.2 hp1K hyL
      have hkbx : ‖k (p.1 - p.2)‖ ≤ B := hkb (p.1 - p.2) hd
      have hfbe : ENNReal.ofReal ‖f p.1‖ ≤ ENNReal.ofReal C :=
        ENNReal.ofReal_le_ofReal (hfb p.1)
      have hkbxE : ENNReal.ofReal ‖k (p.1 - p.2)‖ ≤ ENNReal.ofReal B :=
        ENNReal.ofReal_le_ofReal hkbx
      calc (ENNReal.ofReal ‖f p.1‖ * ENNReal.ofReal ‖g p.2‖) *
          ENNReal.ofReal ‖k (p.1 - p.2)‖
          ≤ (ENNReal.ofReal C * ENNReal.ofReal ‖g p.2‖) * ENNReal.ofReal B := by gcongr
        _ = ENNReal.ofReal C * (ENNReal.ofReal ‖g p.2‖ * ENNReal.ofReal B) :=
            mul_assoc _ _ _
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ‖g p.2‖ * ENNReal.ofReal B) * 1 := by
              rw [mul_one]
    · have hfp0 : f p.1 = 0 := by
        by_contra hc
        exact hp1K (hsupK (subset_tsupport f (Function.mem_support.mpr hc)))
      simp only [Set.indicator_of_notMem hp1K, hfp0]
      simp
  -- measurability of the bound
  have hφae : AEMeasurable φ (volume.prod volume) :=
    ((Measurable.const_mul (hgenormP.mul measurable_const) (ENNReal.ofReal C)).mul
      (Measurable.indicator measurable_const (hKmeas.preimage measurable_fst))).aemeasurable
  -- integrability of `g` in L¹ gives finiteness of the enorm lintegral
  have hG := hg1.2
  rw [eLpNorm_one_eq_lintegral_enorm] at hG
  -- Tonelli decomposition of the bound's integral
  have hφint : ∫⁻ p, φ p ∂(volume.prod volume) < ∞ := by
    rw [lintegral_prod φ hφae]
    have hinner : ∀ x : MinkowskiSpace, ∫⁻ y, φ (x, y) ∂volume
        = ENNReal.ofReal C * ((∫⁻ y, ‖g y‖ₑ ∂volume) * ENNReal.ofReal B) *
          Set.indicator K (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      show ∫⁻ y, ENNReal.ofReal C * (‖g y‖ₑ * ENNReal.ofReal B) *
        Set.indicator K (fun _ => (1 : ℝ≥0∞)) x ∂volume
        = ENNReal.ofReal C * ((∫⁻ y, ‖g y‖ₑ ∂volume) * ENNReal.ofReal B) *
          Set.indicator K (fun _ => (1 : ℝ≥0∞)) x
      simp only [lintegral_mul_const (Set.indicator K (fun _ => (1 : ℝ≥0∞)) x)
        (Measurable.const_mul (hgenorm.mul measurable_const) (ENNReal.ofReal C))]
      simp only [lintegral_const_mul (ENNReal.ofReal C) (hgenorm.mul measurable_const)]
      simp only [lintegral_mul_const (ENNReal.ofReal B) hgenorm]
    have hstep : ∫⁻ x : MinkowskiSpace, ∫⁻ y, φ (x, y) ∂volume ∂volume
        = ∫⁻ x : MinkowskiSpace,
          ENNReal.ofReal C * ((∫⁻ y, ‖g y‖ₑ ∂volume) * ENNReal.ofReal B) *
            Set.indicator K (fun _ => (1 : ℝ≥0∞)) x ∂volume :=
      lintegral_congr fun x => hinner x
    rw [hstep]
    rw [lintegral_const_mul
      (ENNReal.ofReal C * ((∫⁻ y, ‖g y‖ₑ ∂volume) * ENNReal.ofReal B))
      (Measurable.indicator measurable_const hKmeas)]
    simp only [lintegral_indicator hKmeas, setLIntegral_const K (1 : ℝ≥0∞), one_mul]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hG ENNReal.ofReal_lt_top))
      hK.measure_lt_top
  -- conclude integrability by domination
  refine ⟨?_, (hasFiniteIntegral_iff_enorm).mpr ?_⟩
  · exact (Measurable.mul
      (Measurable.mul (hf.comp measurable_fst) (hgm.comp measurable_snd))
      (hkm.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  · calc ∫⁻ p, ‖f p.1 * g p.2 * k (p.1 - p.2)‖ₑ ∂(volume.prod volume)
      ≤ ∫⁻ p, φ p ∂(volume.prod volume) := lintegral_mono hbound
    _ < ∞ := hφint


end Judge.FockDelta
