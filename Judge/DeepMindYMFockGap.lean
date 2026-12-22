module

/-
8n20 mass gap on the Fock model `(YMHilb, vacuumF, genDomain, ymHamiltonian)`:
the spectral gap clause with `Δ := 1` and the finite-excitation clause with `M := 2`,
in the exact clause shape of `DMYangMills.HasMassGap`.
-/
import Judge.DeepMindYangMills
import Imscribing.YangMills.YMFock

set_option maxHeartbeats 1000000

namespace Judge.YMFockGap

open scoped Real ENNReal InnerProductSpace ComplexConjugate Classical
open MeasureTheory Set Filter Topology
open YM

/-- The sector-0 configuration space is a single point. -/
instance : Subsingleton (Fin 0 → Mom3) :=
  ⟨fun a b => funext fun i => i.elim0⟩

/-! ### Sector 0: orthogonality to the vacuum forces the zero component -/

private theorem coeFn_vacuumSector :
    ((YM.vacuumSector : SectorL2 0) : (Fin 0 → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure 0)] fun _ => (1 : ℂ) :=
  MemLp.coeFn_toLp ⟨aestronglyMeasurable_const, by
    rw [eLpNorm_const' (1 : ℂ) two_ne_zero (by simp), YM.sectorMeasure_zero_univ]
    simp⟩

private theorem inner_vacuumSector_eq (g : SectorL2 0) :
    inner ℂ YM.vacuumSector g = ((g : (Fin 0 → Mom3) → ℂ) 0) := by
  rw [MeasureTheory.L2.inner_def]
  have hint : ∫ p : Fin 0 → Mom3,
      inner ℂ (((YM.vacuumSector : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p)
        (((g : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p) ∂(sectorMeasure 0)
      = ∫ _p : Fin 0 → Mom3, ((g : SectorL2 0) : (Fin 0 → Mom3) → ℂ) 0 ∂(sectorMeasure 0) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_vacuumSector] with p hp
    rw [hp, Subsingleton.elim p 0]
    simp [RCLike.inner_apply, map_one]
  rw [hint, MeasureTheory.integral_const, measureReal_def, YM.sectorMeasure_zero_univ]
  simp

private theorem norm_sector0_eq_zero {u : YMHilb} (hvac : inner ℂ YM.vacuumF u = 0) :
    ‖u 0‖ = 0 := by
  have h0 : inner ℂ YM.vacuumSector (u 0) = 0 := (YM.inner_vacuumF_left u).symm.trans hvac
  have hval : ((u 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) 0 = 0 := by
    rw [← inner_vacuumSector_eq]
    exact h0
  have hns := YM.norm_sq_sector 0 (u 0)
  have hint : ∫ p : Fin 0 → Mom3, ‖((u 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p‖ ^ 2
      ∂(sectorMeasure 0) = 0 := by
    have hae : (fun p : Fin 0 → Mom3 => ‖((u 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p‖ ^ 2)
        =ᵐ[sectorMeasure 0] fun _ => (0 : ℝ) := by
      refine Filter.Eventually.of_forall fun p => ?_
      show ‖((u 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p‖ ^ 2 = (0 : ℝ)
      rw [Subsingleton.elim p 0, hval]
      simp
    rw [MeasureTheory.integral_congr_ae hae]
    simp
  exact sq_eq_zero_iff.mp (hns.trans hint)

/-! ### The spectral gap clause -/

private theorem one_le_hamWeight {n : ℕ} (hn : 0 < n) (p : Fin n → Mom3) :
    (1 : ℝ) ≤ YM.hamWeight n p := by
  show (1 : ℝ) ≤ ∑ j : Fin n, YM.omega1 (p j)
  haveI : NeZero n := ⟨hn.ne'⟩
  exact (YM.one_le_omega1 (p 0)).trans
    (Finset.single_le_sum (f := fun j => YM.omega1 (p j)) (fun j _ => YM.omega1_nonneg _)
      (Finset.mem_univ 0))

private theorem norm_weightedSector_eq (w : YM.GenWeight) (u : YMHilb) (hu : YM.genDomProp u)
    (n : ℕ) : ‖YM.weightedSector w u hu n‖
    = (eLpNorm (fun p => ((w.weight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p) 2
      (sectorMeasure n)).toReal := by
  show ‖MemLp.toLp (fun p => ((w.weight n p : ℂ)) *
      (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)
      (YM.memLp_mulWeight w.weight w.measurable' w.abs_le_ham u hu n)‖ = _
  rw [Lp.norm_toLp]

private theorem norm_term_le {u : YMHilb} (hu : YM.genDomProp u)
    (hvac : inner ℂ YM.vacuumF u = 0) (n : ℕ) :
    ‖u n‖ ^ 2 ≤ ‖YM.weightedSector YM.hamGenWeight u hu n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    rw [norm_sector0_eq_zero hvac, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have hn1 : 0 < n := Nat.pos_of_ne_zero hn
    have hp : ∀ᵐ p ∂(sectorMeasure n),
        ‖((u n : SectorL2 n) : (Fin n → Mom3) → ℂ) p‖
        ≤ ‖((YM.hamWeight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p‖ :=
      Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_ofReal_eq_abs, abs_of_nonneg (YM.hamWeight_nonneg n p)]
        exact (one_mul _).symm.le.trans
          (mul_le_mul_of_nonneg_right (one_le_hamWeight hn1 p) (norm_nonneg _))
    have hmono : eLpNorm ((u n : SectorL2 n) : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)
        ≤ eLpNorm (fun p => ((YM.hamWeight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p) 2
          (sectorMeasure n) := eLpNorm_mono_ae hp
    have hnetop : eLpNorm ((u n : SectorL2 n) : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n) ≠ ⊤ :=
      (MeasureTheory.Lp.memLp (u n)).2.ne
    rw [Lp.norm_def (u n), norm_weightedSector_eq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_le_toReal hnetop (YM.genDom_one_nontop u hu n)).mpr hmono) 2

/-- Sector-0 vanishing under orthogonality gives the `Δ := 1` spectral gap
    `1 * ‖ψ‖ ≤ ‖ymHamiltonian ψ‖` on `genDomain`. -/
theorem ymFock_norm_gap {u : YMHilb} (hu : YM.genDomProp u)
    (hvac : inner ℂ YM.vacuumF u = 0) :
    ‖u‖ ≤ ‖YM.ymHamiltonian ⟨u, hu⟩‖ := by
  have h2 : ((2 : ℝ≥0∞)).toReal = 2 := by simp
  have hsumu : Summable fun n : ℕ => ‖u n‖ ^ 2 := by
    have h := (lp.memℓp u).summable (by rw [h2]; norm_num)
    simpa only [h2, Real.rpow_two] using h
  have hsumw : Summable fun n : ℕ => ‖YM.weightedSector YM.hamGenWeight u hu n‖ ^ 2 := by
    have h := (YM.memlp_weightedFamily YM.hamGenWeight u hu).summable (by rw [h2]; norm_num)
    simpa only [h2, Real.rpow_two] using h
  have hsum : ∑' n : ℕ, ‖u n‖ ^ 2
      ≤ ∑' n : ℕ, ‖YM.weightedSector YM.hamGenWeight u hu n‖ ^ 2 :=
    Summable.tsum_le_tsum (fun n => norm_term_le hu hvac n) hsumu hsumw
  rw [YM.normYMHilb_eq u,
    show ‖YM.ymHamiltonian ⟨u, hu⟩‖
        = Real.sqrt (∑' n : ℕ, ‖YM.weightedSector YM.hamGenWeight u hu n‖ ^ 2) from
      (YM.normYMHilb_eq (YM.ymHamiltonian ⟨u, hu⟩)).trans
        (congrArg Real.sqrt (tsum_congr fun n => rfl))]
  exact Real.sqrt_le_sqrt hsum

/-! ### The finite-energy excitation -/

private theorem excBall_measurable :
    MeasurableSet (Metric.closedBall (0 : Mom3) 1) :=
  Metric.isClosed_closedBall.measurableSet

private def excSet : Set (Fin 1 → Mom3) :=
  Set.univ.pi fun _ : Fin 1 => Metric.closedBall (0 : Mom3) 1

private theorem excSet_measurable : MeasurableSet excSet :=
  MeasurableSet.univ_pi fun _ => excBall_measurable

private theorem mem_excSet {p : Fin 1 → Mom3} (hp : p ∈ excSet) : ‖p 0‖ ≤ (1 : ℝ) := by
  have h0 : p 0 ∈ Metric.closedBall (0 : Mom3) 1 := hp 0 (Set.mem_univ _)
  rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h0

private noncomputable def excFun : (Fin 1 → Mom3) → ℂ := excSet.indicator fun _ => (1 : ℂ)

private theorem excFun_apply (p : Fin 1 → Mom3) :
    excFun p = if p ∈ excSet then (1 : ℂ) else 0 := by
  simp [excFun, Set.indicator_apply]

private theorem enorm_pow_excFun (p : Fin 1 → Mom3) :
    ‖excFun p‖ₑ ^ ((2 : ℝ≥0∞).toReal) = (if p ∈ excSet then (1 : ℝ≥0∞) else 0) := by
  rw [show ((2 : ℝ≥0∞)).toReal = 2 from by simp, excFun_apply]
  by_cases hp : p ∈ excSet <;> simp [hp]

private theorem lintegral_enorm_excFun :
    ∫⁻ p, ‖excFun p‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂(sectorMeasure 1) = sectorMeasure 1 excSet := by
  refine Eq.trans (lintegral_congr (fun p => enorm_pow_excFun p)) ?_
  show ∫⁻ p : Fin 1 → Mom3, (excSet.indicator (fun _ => (1 : ℝ≥0∞))) p ∂(sectorMeasure 1)
    = sectorMeasure 1 excSet
  rw [lintegral_indicator_const excSet_measurable (1 : ℝ≥0∞)]
  simp

private theorem sectorMeasure_excSet_eq :
    sectorMeasure 1 excSet = YM.shellMeasure (Metric.closedBall (0 : Mom3) 1) := by
  show (Measure.pi fun _ : Fin 1 => YM.shellMeasure)
    (Set.univ.pi fun _ : Fin 1 => Metric.closedBall (0 : Mom3) 1) = _
  rw [Measure.pi_pi]
  simp

private theorem shellMeasure_excBall_pos :
    0 < YM.shellMeasure (Metric.closedBall (0 : Mom3) 1) := by
  rw [YM.shellMeasure_apply excBall_measurable]
  have hw : ∀ p ∈ Metric.closedBall (0 : Mom3) 1,
      ENNReal.ofReal ((2 * Real.sqrt 2)⁻¹) ≤ YM.shellDensity p := by
    intro p hp
    have hnorm : ‖p‖ ≤ (1 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hp; exact hp
    have how : YM.omega1 p ≤ Real.sqrt 2 := by
      show Real.sqrt (‖p‖ ^ 2 + 1) ≤ Real.sqrt 2
      refine Real.sqrt_le_sqrt ?_
      have hpow : ‖p‖ ^ 2 ≤ (1 : ℝ) := by
        have h := pow_le_pow_left₀ (norm_nonneg p) hnorm 2
        simpa using h
      linarith
    simp only [YM.shellDensity, inv_eq_one_div]
    refine ENNReal.ofReal_le_ofReal ?_
    exact one_div_le_one_div_of_le
      (mul_pos two_pos (lt_of_lt_of_le zero_lt_one (YM.one_le_omega1 p))) (by linarith)
  have hle : ∫⁻ p in Metric.closedBall (0 : Mom3) 1,
      ENNReal.ofReal ((2 * Real.sqrt 2)⁻¹) ∂volume
      ≤ ∫⁻ p in Metric.closedBall (0 : Mom3) 1, YM.shellDensity p ∂volume :=
    setLIntegral_mono YM.measurable_shellDensity hw
  have hconst : ∫⁻ p in Metric.closedBall (0 : Mom3) 1,
      ENNReal.ofReal ((2 * Real.sqrt 2)⁻¹) ∂volume
      = ENNReal.ofReal ((2 * Real.sqrt 2)⁻¹) * volume (Metric.closedBall (0 : Mom3) 1) :=
    setLIntegral_const _ _
  rw [hconst] at hle
  have hvpos : 0 < volume (Metric.closedBall (0 : Mom3) 1) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Mom3) (by norm_num))
      (measure_mono Metric.ball_subset_closedBall)
  exact lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_ne_zero_iff.mpr
      (inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr two_pos))))
    hvpos.ne') hle

private theorem shellMeasure_excBall_lt_top :
    YM.shellMeasure (Metric.closedBall (0 : Mom3) 1) < ∞ := by
  calc YM.shellMeasure (Metric.closedBall (0 : Mom3) 1)
      ≤ volume (Metric.closedBall (0 : Mom3) 1) := YM.shellMeasure_le_volume excBall_measurable
    _ ≤ volume (Metric.ball (0 : Mom3) 2) :=
        measure_mono (Metric.closedBall_subset_ball (by norm_num))
    _ < ∞ := measure_ball_lt_top

private theorem eLpNorm_excFun_lt_top :
    eLpNorm excFun 2 (sectorMeasure 1) < ⊤ := by
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞)) (by simp) (by simp)]
  rw [lintegral_enorm_excFun, sectorMeasure_excSet_eq]
  exact shellMeasure_excBall_lt_top

private theorem excFun_memLp : MemLp excFun 2 (sectorMeasure 1) :=
  ⟨(measurable_const.indicator excSet_measurable).aestronglyMeasurable,
    eLpNorm_excFun_lt_top⟩

private noncomputable def excVec : YMHilb := YM.sectorVec 1 (MemLp.toLp excFun excFun_memLp)

private theorem coeFn_excVec_one_ae :
    ((excVec 1 : SectorL2 1) : (Fin 1 → Mom3) → ℂ) =ᶠ[ae (sectorMeasure 1)] excFun :=
  MemLp.coeFn_toLp excFun_memLp

private theorem coeFn_excVec_ne (n : ℕ) (hn : n ≠ 1) :
    ((excVec n : SectorL2 n) : (Fin n → Mom3) → ℂ) =ᶠ[ae (sectorMeasure n)] fun _ => (0 : ℂ) := by
  have hfun : ((excVec n : SectorL2 n) : (Fin n → Mom3) → ℂ)
      = ((0 : SectorL2 n) : (Fin n → Mom3) → ℂ) := by
    simp [excVec, YM.sectorVec, hn]
  have h0 := Lp.coeFn_zero ℂ 2 (sectorMeasure n)
  rw [← hfun] at h0
  exact h0

private theorem excHamWeight_le_sqrt_two {p : Fin 1 → Mom3} (hp : p ∈ excSet) :
    YM.hamWeight 1 p ≤ Real.sqrt 2 := by
  have hnorm0 : ‖p 0‖ ≤ (1 : ℝ) := mem_excSet hp
  have hsum : YM.hamWeight 1 p = YM.omega1 (p 0) := by
    show (∑ j : Fin 1, YM.omega1 (p j)) = YM.omega1 (p 0)
    rw [Fin.sum_univ_one]
  rw [hsum]
  show Real.sqrt (‖p 0‖ ^ 2 + 1) ≤ Real.sqrt 2
  exact Real.sqrt_le_sqrt (by
    have hpow : ‖p 0‖ ^ 2 ≤ (1 : ℝ) := by
      have h := pow_le_pow_left₀ (norm_nonneg (p 0)) hnorm0 2
      simpa using h
    linarith)

private theorem excHamWeight_le_two {p : Fin 1 → Mom3} (hp : p ∈ excSet) :
    YM.hamWeight 1 p ≤ (2 : ℝ) :=
  (excHamWeight_le_sqrt_two hp).trans (Real.sqrt_two_lt_three_halves.trans (by norm_num)).le

private theorem excVec_genDomProp : YM.genDomProp excVec := by
  intro k
  have hzero : ∀ n : ℕ, n ≠ 1 →
      eLpNorm (fun p => ((YM.hamWeight n p ^ k : ℂ)) *
        ((excVec n : SectorL2 n) : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n) = 0 := by
    intro n hn
    refine Eq.trans (eLpNorm_congr_ae ?_) eLpNorm_zero'
    have hfun : ((excVec n : SectorL2 n) : (Fin n → Mom3) → ℂ)
        = ((0 : SectorL2 n) : (Fin n → Mom3) → ℂ) := by
      simp [excVec, YM.sectorVec, hn]
    filter_upwards [Filter.Eventually.of_forall fun p => congrFun hfun p,
      Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with p h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn : n = 1
    · subst hn
      have hcongr : eLpNorm (fun p => ((YM.hamWeight 1 p ^ k : ℂ)) *
          ((excVec 1 : SectorL2 1) : (Fin 1 → Mom3) → ℂ) p) 2 (sectorMeasure 1)
          = eLpNorm (fun p => ((YM.hamWeight 1 p ^ k : ℂ)) * excFun p) 2 (sectorMeasure 1) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [coeFn_excVec_one_ae] with p hp
        rw [hp]
      rw [hcongr]
      have hdom : eLpNorm (fun p => ((YM.hamWeight 1 p ^ k : ℂ)) * excFun p) 2 (sectorMeasure 1)
          ≤ eLpNorm (fun p => (((2 : ℝ) ^ k : ℝ) : ℂ) * excFun p) 2 (sectorMeasure 1) := by
        refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_ofReal_eq_abs, norm_ofReal_eq_abs, ← abs_pow]
        by_cases hp : p ∈ excSet
        · rw [abs_of_nonneg (pow_nonneg (YM.hamWeight_nonneg 1 p) k),
            abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (YM.hamWeight_nonneg 1 p) (excHamWeight_le_two hp) k)
            (norm_nonneg _)
        · rw [excFun_apply, if_neg hp]
          simp
      have hscal : eLpNorm (fun p => (((2 : ℝ) ^ k : ℝ) : ℂ) * excFun p) 2 (sectorMeasure 1)
          = ‖(((2 : ℝ) ^ k : ℝ) : ℂ)‖ₑ * eLpNorm excFun 2 (sectorMeasure 1) := by
        have hpi : (fun p => (((2 : ℝ) ^ k : ℝ) : ℂ) * excFun p)
            = (((2 : ℝ) ^ k : ℝ) : ℂ) • excFun := by
          funext p; simp
        rw [hpi, eLpNorm_const_smul]
      exact ne_top_of_lt (lt_of_le_of_lt hdom (by
        rw [hscal]
        exact ENNReal.mul_lt_top enorm_lt_top eLpNorm_excFun_lt_top))
    · rw [hzero n hn]
      exact ENNReal.zero_ne_top
  · refine Summable.congr (⟨_, hasSum_ite_eq (1 : ℕ)
      ((eLpNorm (fun p => ((YM.hamWeight 1 p ^ k : ℂ)) *
        ((excVec 1 : SectorL2 1) : (Fin 1 → Mom3) → ℂ) p) 2 (sectorMeasure 1)).toReal ^ 2)⟩)
      fun n => ?_
    by_cases hn : n = 1
    · subst hn; simp
    · rw [if_neg hn, hzero n hn]
      simp

private theorem excVec_norm_sq :
    ‖excVec‖ ^ 2 = (YM.shellMeasure (Metric.closedBall (0 : Mom3) 1)).toReal := by
  have hco := MemLp.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := sectorMeasure 1) excFun_memLp
  rw [show ‖excVec‖ = ‖(MemLp.toLp excFun excFun_memLp : SectorL2 1)‖ from
      YM.sectorVec_norm 1 _,
    YM.norm_sq_sector 1 (MemLp.toLp excFun excFun_memLp)]
  have hint : ∫ p : Fin 1 → Mom3,
      ‖((MemLp.toLp excFun excFun_memLp : SectorL2 1) : (Fin 1 → Mom3) → ℂ) p‖ ^ 2
      ∂(sectorMeasure 1)
      = ∫ p : Fin 1 → Mom3, (excSet.indicator (fun _ => (1 : ℝ))) p ∂(sectorMeasure 1) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hco] with p hp
    rw [hp, excFun_apply]
    by_cases hp2 : p ∈ excSet <;> simp [hp2]
  rw [hint, MeasureTheory.integral_indicator_const (1 : ℝ) excSet_measurable, measureReal_def,
    sectorMeasure_excSet_eq]
  simp

private theorem excVec_norm_pos : 0 < ‖excVec‖ := by
  have hsq : (0 : ℝ) < ‖excVec‖ ^ 2 := by
    rw [excVec_norm_sq]
    exact ENNReal.toReal_pos (ne_of_gt shellMeasure_excBall_pos)
      (ne_of_lt shellMeasure_excBall_lt_top)
  have hne : ‖excVec‖ ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hsq
    simp at hsq
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)

private theorem excVec_ortho : inner ℂ YM.vacuumF excVec = 0 := by
  rw [YM.inner_vacuumF_left]
  have h0 : excVec 0 = (0 : SectorL2 0) :=
    YM.sectorVec_of_ne (by norm_num : (0 : ℕ) ≠ 1) (MemLp.toLp excFun excFun_memLp)
  rw [h0]
  exact inner_zero_right _

private theorem excVec_H_bound :
    ‖YM.ymHamiltonian ⟨excVec, excVec_genDomProp⟩‖ ≤ (2 : ℝ) * ‖excVec‖ := by
  have hnorm : ‖YM.ymHamiltonian ⟨excVec, excVec_genDomProp⟩‖
      = Real.sqrt (∑' n : ℕ, ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp n‖ ^ 2) :=
    (YM.normYMHilb_eq _).trans (congrArg Real.sqrt (tsum_congr fun n => rfl))
  have hzero : ∀ n : ℕ, n ≠ 1 →
      ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp n‖ = 0 := by
    intro n hn
    exact norm_eq_zero.mpr (YM.weightedSector_eq_zero_of_vec YM.hamGenWeight excVec
      excVec_genDomProp n (coeFn_excVec_ne n hn))
  have hsingle : ∑' n : ℕ, ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp n‖ ^ 2
      = ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp 1‖ ^ 2 := by
    rw [tsum_eq_single 1 (fun b hb => by rw [hzero b hb, zero_pow two_ne_zero])]
  have hone : ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp 1‖
      ≤ Real.sqrt 2 * ‖excVec‖ := by
    rw [norm_weightedSector_eq]
    show (eLpNorm (fun p => ((YM.hamWeight 1 p : ℂ)) *
        ((excVec 1 : SectorL2 1) : (Fin 1 → Mom3) → ℂ) p) 2 (sectorMeasure 1)).toReal
      ≤ Real.sqrt 2 * ‖excVec‖
    have hcongr : eLpNorm (fun p => ((YM.hamWeight 1 p : ℂ)) *
        ((excVec 1 : SectorL2 1) : (Fin 1 → Mom3) → ℂ) p) 2 (sectorMeasure 1)
        = eLpNorm (fun p => ((YM.hamWeight 1 p : ℂ)) * excFun p) 2 (sectorMeasure 1) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [coeFn_excVec_one_ae] with p hp
      rw [hp]
    rw [hcongr]
    have hdom : eLpNorm (fun p => ((YM.hamWeight 1 p : ℂ)) * excFun p) 2 (sectorMeasure 1)
        ≤ eLpNorm (fun p => (((Real.sqrt 2 : ℝ) : ℂ)) * excFun p) 2 (sectorMeasure 1) := by
      refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, norm_ofReal_eq_abs, norm_ofReal_eq_abs]
      by_cases hp : p ∈ excSet
      · rw [abs_of_nonneg (YM.hamWeight_nonneg 1 p), abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact mul_le_mul_of_nonneg_right (excHamWeight_le_sqrt_two hp) (norm_nonneg _)
      · rw [excFun_apply, if_neg hp]
        simp
    have hscal : eLpNorm (fun p => (((Real.sqrt 2 : ℝ) : ℂ)) * excFun p) 2 (sectorMeasure 1)
        = ‖((Real.sqrt 2 : ℝ) : ℂ)‖ₑ * eLpNorm excFun 2 (sectorMeasure 1) := by
      have hpi : (fun p => (((Real.sqrt 2 : ℝ) : ℂ)) * excFun p)
          = ((Real.sqrt 2 : ℝ) : ℂ) • excFun := by
        funext p; simp
      rw [hpi, eLpNorm_const_smul]
    have hRHS : eLpNorm (fun p => (((Real.sqrt 2 : ℝ) : ℂ)) * excFun p) 2 (sectorMeasure 1)
        < ⊤ := by
      rw [hscal]
      exact ENNReal.mul_lt_top enorm_lt_top eLpNorm_excFun_lt_top
    refine le_trans (ENNReal.toReal_le_toReal
      (ne_top_of_lt (lt_of_le_of_lt hdom hRHS)) (ne_top_of_lt hRHS) |>.mpr hdom) ?_
    rw [hscal, ENNReal.toReal_mul]
    rw [show ‖((Real.sqrt 2 : ℝ) : ℂ)‖ₑ.toReal = Real.sqrt 2 from by
      simp [abs_of_nonneg (Real.sqrt_nonneg 2)]]
    rw [← Lp.norm_toLp (f := excFun) (p := (2 : ℝ≥0∞)) (μ := sectorMeasure 1)
      (hf := excFun_memLp)]
    rw [show ‖MemLp.toLp excFun excFun_memLp‖ = ‖excVec‖ from
      (YM.sectorVec_norm 1 (MemLp.toLp excFun excFun_memLp)).symm]
  rw [hnorm, hsingle]
  calc Real.sqrt (‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp 1‖ ^ 2)
      = ‖YM.weightedSector YM.hamGenWeight excVec excVec_genDomProp 1‖ :=
        Real.sqrt_sq (norm_nonneg _)
    _ ≤ Real.sqrt 2 * ‖excVec‖ := hone
    _ ≤ (2 : ℝ) * ‖excVec‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_two_lt_three_halves.trans (by norm_num)).le
          (norm_nonneg _)

/-! ### The mass gap clauses -/

/-- Clause 1 of `DMYangMills.HasMassGap` with `Δ := 1`. -/
theorem ymFock_massGap_clause1 (ψ : ↥YM.genDomain)
    (hvac : inner ℂ YM.vacuumF (ψ : YMHilb) = (0 : ℂ)) :
    (1 : ℝ) * ‖(ψ : YMHilb)‖ ≤ ‖YM.ymHamiltonian ψ‖ := by
  rw [one_mul]
  exact ymFock_norm_gap ψ.2 hvac

/-- Clause 2 of `DMYangMills.HasMassGap` with `M := 2`. -/
theorem ymFock_massGap_clause2 :
    ∃ (M : ℝ) (ψ : ↥YM.genDomain), 0 < M ∧ inner ℂ YM.vacuumF (ψ : YMHilb) = (0 : ℂ) ∧
      (ψ : YMHilb) ≠ 0 ∧ ‖YM.ymHamiltonian ψ‖ ≤ M * ‖(ψ : YMHilb)‖ := by
  refine ⟨2, ⟨excVec, excVec_genDomProp⟩, by norm_num, ?_, ?_, ?_⟩
  · show inner ℂ YM.vacuumF excVec = 0
    exact excVec_ortho
  · show excVec ≠ 0
    intro h
    exact excVec_norm_pos.ne (by rw [h, norm_zero])
  · show ‖YM.ymHamiltonian ⟨excVec, excVec_genDomProp⟩‖ ≤ (2 : ℝ) * ‖excVec‖
    exact excVec_H_bound

end Judge.YMFockGap
