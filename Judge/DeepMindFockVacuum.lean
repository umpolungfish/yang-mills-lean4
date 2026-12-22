module

import Judge.DeepMindYMFockGap
import Judge.DeepMindSpectral

/-!
# fd9: Fock-record clauses `vacuum_unique` and `spectral_condition`

On the YMFock generator domain, the DeepMind spectral condition holds and the
vacuum is the unique energy-zero state:

* `re_inner_weightedSector` : the real part of a weighted-sector inner product
  is the integral of the weight times the squared pointwise norm.
* `abs_re_inner_le_ham` : every weighted-sector expectation is dominated by the
  Hamiltonian expectation, sectorwise.
* `fock_energy_nonneg` : energy expectations are nonnegative.
* `norm_momVecSector_le` : the sector-`n` momentum-expectation vector is bounded
  by the sector energy.
* `fock_momentum_le_energy` : each momentum expectation is bounded by the energy.
* `fock_cone` : the closed forward cone inequality `E^2 >= P0^2 + P1^2 + P2^2`.
* `fock_spectral` : DeepMind's spectral condition for `(ymHamiltonian, ymMomentum)`.
* `fock_vacuum`, `fock_vacuum_unique` : the vacuum exists and is the unique
  energy-zero state up to a phase.
-/

set_option maxHeartbeats 1000000

namespace Judge.FockVacuum

open scoped Real ENNReal InnerProductSpace ComplexConjugate Classical
open MeasureTheory Set Filter Topology
open YM

/-! ### Pointwise inner-product identities -/

private theorem real_inner_apply (a b : ℝ) : inner ℝ a b = b * a := by
  rw [RCLike.inner_apply, RCLike.conj_to_real]

private theorem real_inner_toLp_apply {Q : Fin 3 → ℝ} (v : Mom3) :
    inner ℝ v (WithLp.toLp 2 Q) = ∑ i : Fin 3, WithLp.ofLp v i * Q i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private theorem inner_smul_coe (z : ℂ) (m : ℝ) :
    inner ℂ z ((m : ℂ) * z) = ((m * (‖z‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
  rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]

private theorem inner_to_integral (w : GenWeight) (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    inner ℂ ((u : YMHilb) n) (weightedSector w u hu n)
      = ∫ p : Fin n → Mom3, (((w.weight n p) * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 : ℝ) : ℂ)
          ∂(sectorMeasure n) := by
  simp only [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  have hp0 := MemLp.coeFn_toLp (memLp_mulWeight w.weight w.measurable' w.abs_le_ham u hu n)
  rw [show MemLp.toLp (fun p => ((w.weight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p)
      (memLp_mulWeight w.weight w.measurable' w.abs_le_ham u hu n)
      = weightedSector w u hu n from rfl] at hp0
  filter_upwards [hp0] with p hp
  simp only [hp, inner_smul_coe]

private theorem re_inner_weightedSector (w : GenWeight) (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    (inner ℂ ((u : YMHilb) n) (weightedSector w u hu n)).re
      = ∫ p : Fin n → Mom3, (w.weight n p) * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2
          ∂(sectorMeasure n) := by
  have hio := integral_ofReal (𝕜 := ℂ) (μ := sectorMeasure n)
    (f := fun p : Fin n → Mom3 => w.weight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)
  have hio2 : ∫ p : Fin n → Mom3,
      (((w.weight n p) * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 : ℝ) : ℂ)
        ∂(sectorMeasure n)
      = (((∫ p : Fin n → Mom3, (w.weight n p) * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2
          ∂(sectorMeasure n) : ℝ) : ℂ)) := hio
  rw [inner_to_integral w u hu n, hio2]
  first
    | exact Complex.ofReal_re
    | exact RCLike.ofReal_re
    | simp

theorem ymWeightOp_apply (w : GenWeight) (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    (ymWeightOp w ⟨u, hu⟩) n = weightedSector w u hu n := rfl

theorem re_inner_ymWeightOp (w : GenWeight) (u : YMHilb) (hu : genDomProp u) :
    (inner ℂ u (ymWeightOp w ⟨u, hu⟩)).re
      = ∑' n : ℕ, (inner ℂ ((u : YMHilb) n) (weightedSector w u hu n)).re := by
  rw [innerYMHilb_eq]
  show RCLike.re (∑' n : ℕ, inner ℂ ((u : YMHilb) n) ((ymWeightOp w ⟨u, hu⟩) n)) = _
  rw [re_tsum (summable_inner u (ymWeightOp w ⟨u, hu⟩))]
  have hpn : ∀ n : ℕ,
      RCLike.re (inner ℂ ((u : YMHilb) n) ((ymWeightOp w ⟨u, hu⟩) n))
        = (inner ℂ ((u : YMHilb) n) (weightedSector w u hu n)).re := fun n => rfl
  exact tsum_congr hpn

/-! ### Integral domination machinery -/

private theorem integral_le_pointwise {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X}
    {f g : X → ℝ} (hfnn : ∀ x, 0 ≤ f x) (hfaes : MeasureTheory.AEStronglyMeasurable f μ)
    (hg : MeasureTheory.AEStronglyMeasurable g μ) (hgnn : ∀ x, 0 ≤ g x)
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤) (hle : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  have h1 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hfnn) hfaes
  have h2 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hgnn) hg
  have hfinf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt
      (MeasureTheory.lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x))
      (lt_top_iff_ne_top.mpr hfin))
  rw [h1, h2]
  exact (ENNReal.toReal_le_toReal hfinf hfin).mpr
    (MeasureTheory.lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x))

private theorem one_le_hamWeight {n : ℕ} (hn : 0 < n) (p : Fin n → Mom3) :
    1 ≤ hamWeight n p :=
  le_trans (one_le_omega1 _) (Finset.single_le_sum (f := fun j => omega1 (p j))
    (fun j _ => omega1_nonneg (p j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

private theorem lintegral_hamCoe_ne_top (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    ∫⁻ p, ENNReal.ofReal (hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)
      ∂(sectorMeasure n) ≠ ⊤ := by
  have h2 : eLpNorm (fun q : Fin n → Mom3 =>
      ((hamWeight n q : ℂ)) * ((u n : (Fin n → Mom3) → ℂ) q)) 2
      (sectorMeasure n) < ⊤ :=
    lt_top_iff_ne_top.mpr (genDom_one_nontop u hu n)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞)) (by simp) (by simp)] at h2
  refine ne_top_of_lt (lt_of_le_of_lt (MeasureTheory.lintegral_mono fun p => ?_) h2)
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0
    rw [hamWeight_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le _
  · have hnn : 0 ≤ hamWeight n p := hamWeight_nonneg n p
    have hrho : 0 ≤ ‖(u n : (Fin n → Mom3) → ℂ) p‖ := norm_nonneg _
    have hpos : 0 ≤ hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ :=
      mul_nonneg hnn hrho
    have hhamle : hamWeight n p ≤ hamWeight n p ^ 2 := by
      nlinarith [one_le_hamWeight hn1 p]
    have hA : hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2
        ≤ (hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hhamle (sq_nonneg _)
    have hB : hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖
        = ‖((hamWeight n p : ℂ) * (u n : (Fin n → Mom3) → ℂ) p)‖ := by
      rw [norm_mul, norm_ofReal_eq_abs, abs_of_nonneg hnn]
    have hsq : ENNReal.ofReal ((hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖) ^ 2)
        = ENNReal.ofReal (hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖) ^ 2 := by
      rw [pow_two, ENNReal.ofReal_mul hpos, pow_two]
    have hfin2 : ENNReal.ofReal (hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖) ^ 2
        = ENNReal.ofReal ‖((hamWeight n p : ℂ) * (u n : (Fin n → Mom3) → ℂ) p)‖ ^ 2 := by
      rw [hB]
    refine le_trans (ENNReal.ofReal_le_ofReal hA) ?_
    rw [show ENNReal.toReal 2 = 2 from by simp]
    simp only [← ofReal_norm_eq_enorm]
    rw [ENNReal.rpow_two]
    exact (hsq.trans hfin2).le

private theorem abs_re_le_norm (z : ℂ) : |Complex.re z| ≤ ‖(z:ℂ)‖ := by
  have h1 : Complex.re z * Complex.re z ≤ Complex.normSq z := RCLike.re_sq_le_normSq z
  have h2 : Complex.normSq z = ‖(z:ℂ)‖ ^ 2 := RCLike.normSq_eq_def' z
  have h3 : |Complex.re z| * |Complex.re z| = Complex.re z * Complex.re z := abs_mul_abs_self _
  have h4 : |Complex.re z| * |Complex.re z| ≤ ‖(z:ℂ)‖ * ‖(z:ℂ)‖ := by
    rw [h3]; exact h1.trans (h2.trans (pow_two ‖(z:ℂ)‖)).le
  exact (mul_self_le_mul_self_iff (abs_nonneg _) (norm_nonneg _)).mpr h4

private theorem aesm_rho (u : YMHilb) (n : ℕ) :
    MeasureTheory.AEStronglyMeasurable
      (fun p => ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2) (sectorMeasure n) :=
  (MeasureTheory.Lp.aestronglyMeasurable (u n)).norm.pow 2

theorem abs_re_inner_le_ham (w : GenWeight) (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    |(inner ℂ ((u : YMHilb) n) (weightedSector w u hu n)).re|
      ≤ (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re := by
  have key1 := re_inner_weightedSector w u hu n
  have key2 : (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re
      = ∫ p : Fin n → Mom3, hamWeight n p *
          ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) :=
    re_inner_weightedSector hamGenWeight u hu n
  rw [key1, key2]
  refine le_trans abs_integral_le_integral_abs ?_
  have hsplit : ∫ p : Fin n → Mom3,
      |(w.weight n p) * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2| ∂(sectorMeasure n)
      = ∫ p : Fin n → Mom3, |w.weight n p| * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2
          ∂(sectorMeasure n) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show |w.weight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2|
        = |w.weight n p| * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (‖(u n : (Fin n → Mom3) → ℂ) p‖))]
  rw [hsplit]
  exact integral_le_pointwise (fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (((w.measurable' n).abs.aestronglyMeasurable).mul (aesm_rho u n))
    ((measurable_hamWeight n).aestronglyMeasurable.mul (aesm_rho u n))
    (fun p => mul_nonneg (hamWeight_nonneg n p) (sq_nonneg _))
    (lintegral_hamCoe_ne_top u hu n)
    (fun p => mul_le_mul_of_nonneg_right (w.abs_le_ham n p) (sq_nonneg _))

private theorem summable_hamB (u : YMHilb) (hu : genDomProp u) :
    Summable fun n => (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re := by
  have hu2 : Summable fun n => ‖(u : YMHilb) n‖ ^ 2 := by
    have h2 : ((2 : ℝ≥0∞)).toReal = 2 := by simp
    simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable (by rw [h2]; norm_num)
  have hsum2 : Summable fun n =>
      (eLpNorm (fun p => ((hamWeight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p) 2
        (sectorMeasure n)).toReal ^ 2 :=
    Summable.congr (hu 1).2 fun n => by rw [eLpNorm_hamWeight_one u hu n]
  have habs : ∀ n : ℕ,
      |(inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re| ≤
        (‖u n‖ ^ 2 + (eLpNorm (fun p => ((hamWeight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p) 2
          (sectorMeasure n)).toReal ^ 2) / 2 := by
    intro n
    have h1 : |(inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re|
        ≤ ‖u n‖ * ‖weightedSector hamGenWeight u hu n‖ := by
      have hstep : |(inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re|
          ≤ ‖inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)‖ :=
        abs_re_le_norm _
      exact le_trans hstep (norm_inner_le_norm _ _)
    have h2b := norm_weightedSector_le hamGenWeight u hu n
    have hepos : 0 ≤ (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
        ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal := ENNReal.toReal_nonneg
    have hAM : (2:ℝ) * (‖u n‖ * ‖weightedSector hamGenWeight u hu n‖)
        ≤ ‖u n‖ ^ 2 + ‖weightedSector hamGenWeight u hu n‖ ^ 2 :=
      by nlinarith [sq_nonneg (‖u n‖ - ‖weightedSector hamGenWeight u hu n‖)]
    have hwle : ‖weightedSector hamGenWeight u hu n‖ ^ 2
        ≤ (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
            ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal ^ 2 :=
      by nlinarith [h2b, hepos, norm_nonneg (weightedSector hamGenWeight u hu n)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [h1, hAM, hwle]
  have hsumabs : Summable fun n =>
      |(inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) habs
      (Summable.div_const (Summable.add hu2 hsum2) 2)
  exact summable_abs_iff.mp hsumabs

/-! ### Energy nonnegativity -/

theorem fock_energy_nonneg (u : YMHilb) (hu : genDomProp u) :
    (0 : ℝ) ≤ (inner ℂ u (ymWeightOp hamGenWeight ⟨u, hu⟩)).re := by
  rw [re_inner_ymWeightOp]
  exact tsum_nonneg fun n => by
    rw [re_inner_weightedSector]
    exact MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (hamWeight_nonneg n p) (sq_nonneg _)

/-! ### Momentum-expectation vectors -/

/-- Sector-`n` momentum-expectation vector. -/
noncomputable def momVecSector (u : YMHilb) (hu : genDomProp u) (n : ℕ) : Mom3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re)

private theorem inner_momVecSector (u : YMHilb) (hu : genDomProp u) (n : ℕ) (v : Mom3) :
    inner ℝ v (momVecSector u hu n) = ∑ i : Fin 3, (WithLp.ofLp v i) *
      (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re := by
  rw [momVecSector]
  exact real_inner_toLp_apply v

/-- The unit-direction weight: momentum expectation along a unit vector `v`. -/
private noncomputable def dirWeightOfUnit (v : Mom3) (hv : ‖v‖ = 1) : GenWeight :=
  ⟨fun m p => ∑ i : Fin 3, (WithLp.ofLp v i) * momWeight m i p,
    fun m => (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3))
      fun i (_ : i ∈ Finset.univ) =>
        (Measurable.const_mul (measurable_momWeight m i) (WithLp.ofLp v i)).stronglyMeasurable).measurable,
    fun m p => by
      have hre : ∑ i : Fin 3, (WithLp.ofLp v i) * momWeight m i p
          = ∑ j : Fin m, inner ℝ v (p j) := by
        show ∑ i : Fin 3, (WithLp.ofLp v i) * (∑ j : Fin m, WithLp.ofLp (p j) i) = _
        have h1 : ∑ i : Fin 3, (WithLp.ofLp v i) * (∑ j : Fin m, WithLp.ofLp (p j) i)
            = ∑ j : Fin m, ∑ i : Fin 3, (WithLp.ofLp v i) * WithLp.ofLp (p j) i := by
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
            (Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
              (t := (Finset.univ : Finset (Fin m)))
              (f := fun i j => WithLp.ofLp v i * WithLp.ofLp (p j) i))
          exact Finset.mul_sum (Finset.univ : Finset (Fin m)) (fun j => WithLp.ofLp (p j) i)
            (WithLp.ofLp v i)
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_apply, mul_comm]
      calc |∑ i : Fin 3, (WithLp.ofLp v i) * momWeight m i p|
          = |∑ j : Fin m, inner ℝ v (p j)| := by rw [hre]
        _ ≤ ∑ j : Fin m, |inner ℝ v (p j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, omega1 (p j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc |inner ℝ v (p j)| = ‖(inner ℝ v (p j) : ℝ)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖v‖ * ‖(p j : Mom3)‖ := norm_inner_le_norm _ _
              _ ≤ omega1 (p j) := by rw [hv, one_mul]; exact norm_le_omega1 _
        _ = hamWeight m p := rfl⟩

private theorem abs_inner_momVecSector_le (u : YMHilb) (hu : genDomProp u) (n : ℕ)
    (v : Mom3) (hv : ‖v‖ = 1) :
    |inner ℝ v (momVecSector u hu n)|
      ≤ (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re := by
  have hQint : ∀ i : Fin 3,
      (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re
      = ∫ p : Fin n → Mom3, (momWeight n i p) *
          ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) := by
    intro i
    rw [re_inner_weightedSector (momGenWeight i) u hu n]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hg : ∀ i : Fin 3, MeasureTheory.Integrable
      (fun p => (WithLp.ofLp v i) * ((momWeight n i p) *
        ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)) (sectorMeasure n) := by
    intro i
    refine ⟨?_, ?_⟩
    · exact (aestronglyMeasurable_const.mul
        ((measurable_momWeight n i).aestronglyMeasurable.mul (aesm_rho u n)))
    · refine (MeasureTheory.hasFiniteIntegral_iff_enorm).mpr ?_
      refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun p => ?_)
        (lt_top_iff_ne_top.mpr (lintegral_hamCoe_ne_top u hu n))
      simp only [← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (WithLp.ofLp v i),
        Real.norm_eq_abs (momWeight n i p),
        Real.norm_eq_abs (‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2),
        abs_of_nonneg (sq_nonneg (‖(u n : (Fin n → Mom3) → ℂ) p‖))]
      calc |WithLp.ofLp v i| * (|momWeight n i p| * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)
          ≤ 1 * (hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2) :=
            mul_le_mul
              (le_trans (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i) hv.le)
              (mul_le_mul (abs_momWeight_le n i p) le_rfl
                (sq_nonneg (‖(u n : (Fin n → Mom3) → ℂ) p‖)) (hamWeight_nonneg n p))
              (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
        _ = hamWeight n p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 := by rw [one_mul]
  have hint : ∑ i : Fin 3, (WithLp.ofLp v i) *
      (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re
      = ∫ p : Fin n → Mom3, (∑ i : Fin 3, (WithLp.ofLp v i) * (momWeight n i p)) *
          ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) := by
    calc ∑ i : Fin 3, (WithLp.ofLp v i) *
        (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re
        = ∑ i : Fin 3, (WithLp.ofLp v i) * ∫ p : Fin n → Mom3, (momWeight n i p) *
            ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQint i]
      _ = ∑ i : Fin 3, ∫ p : Fin n → Mom3, (WithLp.ofLp v i) * ((momWeight n i p) *
            ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2) ∂(sectorMeasure n) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (MeasureTheory.integral_const_mul (WithLp.ofLp v i)
              (fun p => momWeight n i p * ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)).symm
      _ = ∫ p : Fin n → Mom3, ∑ i : Fin 3, (WithLp.ofLp v i) * ((momWeight n i p) *
            ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2) ∂(sectorMeasure n) := by
            rw [MeasureTheory.integral_finset_sum (Finset.univ : Finset (Fin 3))
              (fun i (_ : i ∈ Finset.univ) => hg i)]
      _ = ∫ p : Fin n → Mom3, (∑ i : Fin 3, (WithLp.ofLp v i) * (momWeight n i p)) *
            ‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
              (Finset.sum_mul (Finset.univ : Finset (Fin 3))
                (fun i => WithLp.ofLp v i * momWeight n i p)
                (‖(u n : (Fin n → Mom3) → ℂ) p‖ ^ 2)).symm
            exact (mul_assoc _ _ _).symm
  have hmain := re_inner_weightedSector (dirWeightOfUnit v hv) u hu n
  simp only [show (∀ p : Fin n → Mom3,
      (dirWeightOfUnit v hv).weight n p = ∑ i : Fin 3, (WithLp.ofLp v i) * momWeight n i p)
      from fun _ => rfl] at hmain
  rw [inner_momVecSector, hint, ← hmain]
  exact abs_re_inner_le_ham (dirWeightOfUnit v hv) u hu n

private theorem norm_momVecSector_le (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    ‖momVecSector u hu n‖ ≤ (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re := by
  by_cases h0 : ‖momVecSector u hu n‖ = 0
  · rw [h0]
    rw [re_inner_weightedSector]
    exact MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (hamWeight_nonneg n p) (sq_nonneg _)
  · set v₀ : Mom3 := ((1 / ‖momVecSector u hu n‖ : ℝ)) • momVecSector u hu n with hv0
    have hnorm1 : ‖v₀‖ = 1 := by
      rw [hv0, norm_smul, Real.norm_eq_abs, one_div,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
    have hinner : inner ℝ v₀ (momVecSector u hu n) = ‖momVecSector u hu n‖ := by
      rw [hv0, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp
    have hb := abs_inner_momVecSector_le u hu n v₀ hnorm1
    rw [hinner, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb

/-! ### Total momentum vector and the cone -/

/-- Total momentum-expectation vector. -/
noncomputable def momVecTotal (u : YMHilb) (hu : genDomProp u) : Mom3 :=
  ∑' n : ℕ, momVecSector u hu n

private theorem summable_norm_momVecSector (u : YMHilb) (hu : genDomProp u) :
    Summable fun n => ‖momVecSector u hu n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_momVecSector_le u hu n)
    (summable_hamB u hu)

private theorem summable_momVecSector (u : YMHilb) (hu : genDomProp u) :
    Summable fun n => momVecSector u hu n :=
  Summable.of_norm (summable_norm_momVecSector u hu)

private theorem momVecTotal_coord (u : YMHilb) (hu : genDomProp u) (i : Fin 3) :
    WithLp.ofLp (momVecTotal u hu) i
      = ∑' n : ℕ, (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re := by
  have hproj : ∀ n : ℕ, (EuclideanSpace.proj i) (momVecSector u hu n)
      = (inner ℂ ((u : YMHilb) n) (weightedSector (momGenWeight i) u hu n)).re :=
    fun n => rfl
  rw [momVecTotal]
  show (EuclideanSpace.proj i) (∑' n : ℕ, momVecSector u hu n) = _
  rw [ContinuousLinearMap.map_tsum (EuclideanSpace.proj i) (summable_momVecSector u hu)]
  exact tsum_congr hproj

private theorem norm_momVecTotal_le (u : YMHilb) (hu : genDomProp u) :
    ‖momVecTotal u hu‖
      ≤ ∑' n : ℕ, (inner ℂ ((u : YMHilb) n) (weightedSector hamGenWeight u hu n)).re := by
  refine le_trans (norm_tsum_le_tsum_norm (summable_norm_momVecSector u hu)) ?_
  exact Summable.tsum_le_tsum (fun n => norm_momVecSector_le u hu n)
    (summable_norm_momVecSector u hu) (summable_hamB u hu)

private theorem re_momOp_coord (u : YMHilb) (hu : genDomProp u) (i : Fin 3) :
    (inner ℂ u (ymWeightOp (momGenWeight i) ⟨u, hu⟩)).re = WithLp.ofLp (momVecTotal u hu) i := by
  rw [re_inner_ymWeightOp, momVecTotal_coord]

private theorem norm_momVecTotal_le_energy (u : YMHilb) (hu : genDomProp u) :
    ‖momVecTotal u hu‖ ≤ (inner ℂ u (ymWeightOp hamGenWeight ⟨u, hu⟩)).re := by
  refine le_trans (norm_momVecTotal_le u hu) ?_
  exact le_of_eq (re_inner_ymWeightOp hamGenWeight u hu).symm

theorem fock_momentum_le_energy (u : YMHilb) (hu : genDomProp u) (i : Fin 3) :
    |(inner ℂ u (ymWeightOp (momGenWeight i) ⟨u, hu⟩)).re|
      ≤ (inner ℂ u (ymWeightOp hamGenWeight ⟨u, hu⟩)).re := by
  rw [re_momOp_coord u hu i]
  calc |WithLp.ofLp (momVecTotal u hu) i| = ‖(WithLp.ofLp (momVecTotal u hu) i : ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖momVecTotal u hu‖ := PiLp.norm_apply_le _ _
    _ ≤ (inner ℂ u (ymWeightOp hamGenWeight ⟨u, hu⟩)).re := norm_momVecTotal_le_energy u hu

theorem fock_cone (u : YMHilb) (hu : genDomProp u) :
    (inner ℂ u (ymWeightOp hamGenWeight ⟨u, hu⟩)).re ^ 2
      ≥ (inner ℂ u (ymWeightOp (momGenWeight 0) ⟨u, hu⟩)).re ^ 2
        + (inner ℂ u (ymWeightOp (momGenWeight 1) ⟨u, hu⟩)).re ^ 2
        + (inner ℂ u (ymWeightOp (momGenWeight 2) ⟨u, hu⟩)).re ^ 2 := by
  have hcoords : ∀ i : Fin 3, (inner ℂ u (ymWeightOp (momGenWeight i) ⟨u, hu⟩)).re
      = WithLp.ofLp (momVecTotal u hu) i := re_momOp_coord u hu
  have hsq : (WithLp.ofLp (momVecTotal u hu) (0 : Fin 3)) ^ 2
      + (WithLp.ofLp (momVecTotal u hu) (1 : Fin 3)) ^ 2
      + (WithLp.ofLp (momVecTotal u hu) (2 : Fin 3)) ^ 2 = ‖momVecTotal u hu‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have h0 : ‖(WithLp.ofLp (momVecTotal u hu) (0 : Fin 3) : ℝ)‖ ^ 2
        = (WithLp.ofLp (momVecTotal u hu) (0 : Fin 3)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖(WithLp.ofLp (momVecTotal u hu) (1 : Fin 3) : ℝ)‖ ^ 2
        = (WithLp.ofLp (momVecTotal u hu) (1 : Fin 3)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖(WithLp.ofLp (momVecTotal u hu) (2 : Fin 3) : ℝ)‖ ^ 2
        = (WithLp.ofLp (momVecTotal u hu) (2 : Fin 3)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [h0, h1, h2]
  rw [hcoords 0, hcoords 1, hcoords 2, hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_momVecTotal_le_energy u hu) 2

theorem fock_spectral (ψ : genDomain) :
    DMYangMills.ofCoords
      ![(inner ℂ (ψ : YMHilb) (ymHamiltonian ψ)).re, (inner ℂ (ψ : YMHilb) (ymMomentum 0 ψ)).re,
        (inner ℂ (ψ : YMHilb) (ymMomentum 1 ψ)).re, (inner ℂ (ψ : YMHilb) (ymMomentum 2 ψ)).re]
      ∈ DMYangMills.ClosedForwardLightCone :=
  Judge.DeepMindSpectral.dmSpectralCondition_of_scalar ymHamiltonian (fun i => ymMomentum i)
    (fun ψ => fock_energy_nonneg (ψ : YMHilb) ψ.property)
    (fun ψ => fock_cone (ψ : YMHilb) ψ.property)
    ψ

/-! ### Vacuum and its uniqueness -/

theorem fock_vacuum :
    ∃ Ω : genDomain, ‖(Ω : YMHilb)‖ = 1 ∧ ymHamiltonian Ω = 0 ∧ ∀ i : Fin 3, ymMomentum i Ω = 0 :=
  ⟨⟨vacuumF, genDomProp_vacuumF⟩, vacuumF_norm, ymHamiltonian_vacuum, ymMomentum_vacuum⟩

theorem fock_vacuum_unique (ψ : genDomain) (hψ : ymHamiltonian ψ = 0) :
    ∃ c : ℂ, (ψ : YMHilb) = c • vacuumF := by
  have hE : (inner ℂ (ψ : YMHilb) (ymHamiltonian ψ)).re = 0 := by
    simp [hψ]
  have hsum0 : ∑' n : ℕ,
      (inner ℂ ((ψ : YMHilb) n) (weightedSector hamGenWeight (ψ : YMHilb) ψ.property n)).re = 0 := by
    rw [← re_inner_ymWeightOp hamGenWeight (ψ : YMHilb) ψ.property]
    exact hE
  have hBnn : ∀ n : ℕ,
      0 ≤ (inner ℂ ((ψ : YMHilb) n) (weightedSector hamGenWeight (ψ : YMHilb) ψ.property n)).re := by
    intro n
    rw [re_inner_weightedSector]
    exact MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (hamWeight_nonneg n p) (sq_nonneg _)
  have hB0 : ∀ n : ℕ,
      (inner ℂ ((ψ : YMHilb) n) (weightedSector hamGenWeight (ψ : YMHilb) ψ.property n)).re = 0 := by
    intro n
    have h1 := Summable.sum_le_tsum ({n} : Finset ℕ)
      (fun i _ => hBnn i) (summable_hamB (ψ : YMHilb) ψ.property)
    rw [Finset.sum_singleton, hsum0] at h1
    exact le_antisymm h1 (hBnn n)
  have hkill : ∀ n : ℕ, 0 < n → (ψ : YMHilb) n = 0 := by
    intro n hn
    have hint0 : ∫ p : Fin n → Mom3, (hamWeight n p) *
        ‖(((ψ : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖ ^ 2 ∂(sectorMeasure n) = 0 := by
      have hkey := re_inner_weightedSector hamGenWeight (ψ : YMHilb) ψ.property n
      simp only [show (∀ p : Fin n → Mom3, (hamGenWeight.weight n p) = hamWeight n p)
        from fun _ => rfl] at hkey
      rw [← hkey]
      exact hB0 n
    have hfi : MeasureTheory.Integrable (fun p => (hamWeight n p) *
        ‖(((ψ : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖ ^ 2) (sectorMeasure n) := by
      refine ⟨?_, ?_⟩
      · exact ((measurable_hamWeight n).aestronglyMeasurable.mul (aesm_rho (ψ : YMHilb) n))
      · refine (MeasureTheory.hasFiniteIntegral_iff_enorm).mpr ?_
        refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun p => ?_)
          (lt_top_iff_ne_top.mpr (lintegral_hamCoe_ne_top (ψ : YMHilb) ψ.property n))
        simp only [← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs (hamWeight n p), abs_of_nonneg (hamWeight_nonneg n p),
          Real.norm_eq_abs (‖(((ψ : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖ ^ 2),
          abs_of_nonneg (sq_nonneg _)]
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => mul_nonneg (hamWeight_nonneg n p) (sq_nonneg _)) hfi).mp
      hint0
    rw [Lp.ext_iff]
    filter_upwards [hae0, Lp.coeFn_zero (α := Fin n → Mom3) (E := ℂ) (p := 2)
      (μ := sectorMeasure n)] with p h1 h2
    simp only [Pi.zero_apply] at h1 h2
    rw [h2]
    rcases mul_eq_zero.mp h1 with hh | hz
    · exact absurd hh (by have := one_le_hamWeight hn p; linarith)
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)
  set c : ℂ := ∫ p : Fin 0 → Mom3,
    (((ψ : YMHilb) 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p ∂(sectorMeasure 0) with hcdef
  have hconst : ∀ p : Fin 0 → Mom3,
      (((ψ : YMHilb) 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p = c := by
    intro p
    have hae : ∀ q : Fin 0 → Mom3,
        (((ψ : YMHilb) 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) q
        = (((ψ : YMHilb) 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) p := fun q =>
      by rw [Subsingleton.elim q p]
    haveI : MeasureTheory.IsProbabilityMeasure (sectorMeasure 0) :=
      ⟨sectorMeasure_zero_univ⟩
    rw [hcdef]
    exact (MeasureTheory.integral_eq_const (Filter.Eventually.of_forall hae)).symm
  have hcoevac : ((vacuumF 0 : SectorL2 0) : (Fin 0 → Mom3) → ℂ) =ᵐ[sectorMeasure 0]
      fun _ => (1 : ℂ) := by
    have hv0 : vacuumF 0 = vacuumSector := rfl
    rw [hv0]
    exact MemLp.coeFn_toLp (show MemLp (fun _ : Fin 0 → Mom3 => (1 : ℂ)) 2 (sectorMeasure 0) from
      ⟨aestronglyMeasurable_const, by
        rw [eLpNorm_const' (1 : ℂ) two_ne_zero (by simp), sectorMeasure_zero_univ]
        simp⟩)
  have hsec0 : (ψ : YMHilb) 0 = c • vacuumF 0 := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul c (vacuumF 0), hcoevac] with p h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, hconst p]
    simp
  refine ⟨c, ?_⟩
  refine lp.ext (funext fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hilb_smul_apply, hsec0]
  · rw [hilb_smul_apply, show vacuumF n = 0 from sectorVec_of_ne (by omega) vacuumSector,
      smul_zero]
    exact hkill n hn

end Judge.FockVacuum
