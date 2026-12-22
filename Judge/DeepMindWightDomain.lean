module

import Imscribing.YangMills.YMFock

/-!
# fd12b — Density of the generator domain in the Fock Hilbert space

`genDomain`, the common domain of the sector-energy generators, is dense in `YMHilb`.

Route:
* `omegaBall R n`, the region of sector `n` where every one-particle energy is at
  most `R`, is measurable, and on it the sector energy weight is bounded by `n * R`.
* `truncSector R f` cuts an `L²` sector vector off outside `omegaBall R n`.  It is
  an `L²` contraction, its weighted norms of every order are finite for `R ≥ 0`,
  and its squared `L²` error against `f` tends to zero as the cutoff radius grows,
  by dominated convergence.
* Composing the repo's sector-dense sequences (`ymSectorSeq`) with cutoffs whose
  radius grows with the index (`Nat.pair`-paired) gives per-sector dense sequences
  `truncSectorSeq n` whose elements have finite weighted norms of every order.
* The repo's finitely supported net `ymDenseVec truncSectorSeq` then lies in
  `genDomain` (per-sector weighted norms are finite, off-support sectors contribute
  zero, and a finitely supported series is summable), so `genDomain` is dense by
  `ymDenseVec_dense`.
-/

set_option maxHeartbeats 1000000

noncomputable section

open scoped Real ENNReal Classical
open MeasureTheory MeasureTheory.Measure Set Filter Topology Finset

namespace Judge.FockDomain

open YM

/-! ### §0 The energy cutoff region -/

/-- Region of sector `n` where every one-particle energy is at most `R`. -/
def omegaBall (R : ℝ) (n : ℕ) : Set (Fin n → Mom3) :=
  {q | ∀ j : Fin n, omega1 (q j) ≤ R}

theorem omegaBall_measurableSet (R : ℝ) (n : ℕ) : MeasurableSet (omegaBall R n) := by
  have h : omegaBall R n = (Set.univ : Set (Fin n)).pi fun j =>
      omega1 ⁻¹' {r : ℝ | r ≤ R} := by
    ext q
    simp [omegaBall, Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq]
  rw [h]
  exact MeasurableSet.pi Set.countable_univ fun _ _ =>
    measurableSet_preimage continuous_omega1.measurable measurableSet_Iic

theorem hamWeight_le_omegaBall (R : ℝ) (n : ℕ) {q : Fin n → Mom3}
    (hq : q ∈ omegaBall R n) : hamWeight n q ≤ n * R := by
  have hsum : hamWeight n q ≤ ∑ _j : Fin n, R :=
    Finset.sum_le_sum fun j _ => hq j
  have hsmul : ((n : ℕ) • (R : ℝ)) = n * R := by simp
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsmul] at hsum

private theorem rpow_half_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
  rcases lt_or_eq_of_le hx with hpos | hzero
  · rw [pow_two, ← Real.rpow_add hpos,
      show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by ring, Real.rpow_one]
  · rw [← hzero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    norm_num

/-! ### §1 The momentum cutoff of a sector vector -/

/-- Momentum cutoff of a sector vector: restrict to the energy ball `omegaBall R n`. -/
def truncSector (R : ℝ) {n : ℕ} (f : SectorL2 n) : SectorL2 n :=
  MemLp.toLp (fun q => if q ∈ omegaBall R n then (f : (Fin n → Mom3) → ℂ) q else 0)
    ⟨(MeasureTheory.Lp.memLp f).1.indicator (omegaBall_measurableSet R n),
      by
        refine lt_of_le_of_lt (eLpNorm_mono_ae
          (Filter.Eventually.of_forall fun q => ?_))
          (MeasureTheory.Lp.memLp f).2
        by_cases hq : q ∈ omegaBall R n
        · rw [if_pos hq]
        · rw [if_neg hq, norm_zero]
          exact norm_nonneg _⟩

theorem coe_truncSector (R : ℝ) {n : ℕ} (f : SectorL2 n) :
    ((truncSector R f : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)]
        (fun q => if q ∈ omegaBall R n then (f : (Fin n → Mom3) → ℂ) q else 0) :=
  MemLp.coeFn_toLp _

/-- Off the cutoff ball the truncated function agrees with the original, so the
difference is the original times the indicator of the complement. -/
theorem coe_sub_truncSector (R : ℝ) {n : ℕ} (f : SectorL2 n) :
    ((f - truncSector R f : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)]
        (fun q => (f : (Fin n → Mom3) → ℂ) q
          * (if q ∈ omegaBall R n then (0 : ℂ) else 1)) := by
  filter_upwards [Lp.coeFn_sub f (truncSector R f), coe_truncSector R f] with q h1 h2
  by_cases hq : q ∈ omegaBall R n
  · rw [h1, Pi.sub_apply, h2, if_pos hq, if_pos hq, mul_zero]
    simp
  · rw [h1, Pi.sub_apply, h2, if_neg hq, sub_zero, if_neg hq, mul_one]

/-- The cutoff of a difference is the difference times the indicator. -/
theorem coe_truncSector_sub (R : ℝ) {n : ℕ} (f g : SectorL2 n) :
    ((truncSector R f - truncSector R g : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)]
        (fun q => if q ∈ omegaBall R n then ((f : (Fin n → Mom3) → ℂ) q
          - (g : (Fin n → Mom3) → ℂ) q) else (0 : ℂ)) := by
  filter_upwards [Lp.coeFn_sub (truncSector R f) (truncSector R g), coe_truncSector R f,
    coe_truncSector R g] with q h1 h2 h3
  by_cases hq : q ∈ omegaBall R n
  · rw [h1, Pi.sub_apply, h2, h3, if_pos hq, if_pos hq, if_pos hq]
  · rw [h1, Pi.sub_apply, h2, h3, if_neg hq, if_neg hq, if_neg hq, sub_zero]

theorem eLpNorm_indicator_sub_le (R : ℝ) {n : ℕ} (f g : SectorL2 n) :
    eLpNorm (fun q => if q ∈ omegaBall R n then ((f : (Fin n → Mom3) → ℂ) q
        - (g : (Fin n → Mom3) → ℂ) q) else (0 : ℂ)) 2 (sectorMeasure n)
      ≤ eLpNorm (fun q => (f : (Fin n → Mom3) → ℂ) q - (g : (Fin n → Mom3) → ℂ) q)
        2 (sectorMeasure n) :=
  eLpNorm_mono_ae (Filter.Eventually.of_forall fun q => by
    by_cases hq : q ∈ omegaBall R n
    · rw [if_pos hq]
    · rw [if_neg hq, norm_zero]
      exact norm_nonneg _)

/-- Truncation is an `L²` contraction. -/
theorem norm_truncSector_sub (R : ℝ) {n : ℕ} (f g : SectorL2 n) :
    ‖truncSector R f - truncSector R g‖ ≤ ‖f - g‖ := by
  have hcoesub : eLpNorm (fun q => (f : (Fin n → Mom3) → ℂ) q - (g : (Fin n → Mom3) → ℂ) q)
      2 (sectorMeasure n)
      = eLpNorm ((f - g : SectorL2 n) : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n) :=
    (eLpNorm_congr_ae (Lp.coeFn_sub f g)).symm
  have htop : eLpNorm (fun q => (f : (Fin n → Mom3) → ℂ) q - (g : (Fin n → Mom3) → ℂ) q)
      2 (sectorMeasure n) ≠ ⊤ := by
    rw [hcoesub]
    exact lt_top_iff_ne_top.mp (MeasureTheory.Lp.memLp (f - g)).2
  have h1 : ‖truncSector R f - truncSector R g‖
      = (eLpNorm (fun q => if q ∈ omegaBall R n then ((f : (Fin n → Mom3) → ℂ) q
          - (g : (Fin n → Mom3) → ℂ) q) else (0 : ℂ)) 2 (sectorMeasure n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coe_truncSector_sub R f g)]
  have h2 : ‖f - g‖ = (eLpNorm ((f : (Fin n → Mom3) → ℂ) - (g : (Fin n → Mom3) → ℂ))
      2 (sectorMeasure n)).toReal := by
    rw [Lp.norm_def, ← eLpNorm_congr_ae (Lp.coeFn_sub f g)]
  rw [h1, h2]
  have hle := eLpNorm_indicator_sub_le R f g
  exact (ENNReal.toReal_le_toReal
    (ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop))) htop).mpr hle

/-- Weighted `eLpNorm` of a truncated vector: the cutoff ball bounds the sector
energy weight by `n * R`. -/
theorem eLpNorm_weighted_truncSector_le (R : ℝ) {n : ℕ} (k : ℕ) (f : SectorL2 n)
    (hR : 0 ≤ R) :
    eLpNorm (fun q => ((hamWeight n q) ^ k : ℂ) * ((truncSector R f : (Fin n → Mom3) → ℂ) q))
        2 (sectorMeasure n)
      ≤ ENNReal.ofReal ((n * R) ^ k)
        * eLpNorm ((truncSector R f : (Fin n → Mom3) → ℂ)) 2 (sectorMeasure n) := by
  have hRk0 : 0 ≤ (n * R : ℝ) := by positivity
  have hRkk : 0 ≤ ((n : ℝ) * R) ^ k := pow_nonneg hRk0 k
  have hmono : eLpNorm (fun q => ((hamWeight n q) ^ k : ℂ)
      * ((truncSector R f : (Fin n → Mom3) → ℂ) q)) 2 (sectorMeasure n)
      ≤ eLpNorm ((((((n : ℝ) * R) ^ k : ℝ) : ℂ)) •
        ((truncSector R f : (Fin n → Mom3) → ℂ)))
        2 (sectorMeasure n) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [coe_truncSector R f] with q hq
    by_cases hb : q ∈ omegaBall R n
    · rw [hq, if_pos hb, Pi.smul_apply, smul_eq_mul, hq, if_pos hb, norm_mul, norm_mul,
        norm_pow, norm_ofReal_eq_abs, norm_ofReal_eq_abs,
        abs_of_nonneg (hamWeight_nonneg n q), abs_of_nonneg hRkk]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hamWeight_nonneg n q) (hamWeight_le_omegaBall R n hb) k)
        (norm_nonneg _)
    · rw [hq, if_neg hb, Pi.smul_apply, smul_eq_mul, hq, if_neg hb, mul_zero, mul_zero,
        norm_zero]
  refine le_trans hmono ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, norm_ofReal_eq_abs, abs_of_nonneg hRkk]

theorem eLpNorm_weighted_truncSector_lt_top (R : ℝ) {n : ℕ} (k : ℕ) (f : SectorL2 n)
    (hR : 0 ≤ R) :
    eLpNorm (fun q => ((hamWeight n q) ^ k : ℂ) * ((truncSector R f : (Fin n → Mom3) → ℂ) q))
        2 (sectorMeasure n) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (eLpNorm_weighted_truncSector_le R k f hR) ?_)
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
    (MeasureTheory.Lp.memLp (truncSector R f)).2

/-! ### §2 The cutoff error tends to zero -/

/-- The real indicator function of the complement of the cutoff ball, in `if`-form,
is measurable. -/
private theorem aestronglyMeasurable_ball_compl_if (k : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun q => if q ∈ omegaBall k n then (0 : ℝ) else 1)
      (sectorMeasure n) := by
  have h : (fun q => if q ∈ omegaBall k n then (0 : ℝ) else 1)
      = (omegaBall k n)ᶜ.indicator fun _ => (1 : ℝ) := by
    funext q
    by_cases hq : q ∈ omegaBall k n <;> simp [hq]
  rw [h]
  exact (aestronglyMeasurable_const (b := (1 : ℝ))).indicator
    (omegaBall_measurableSet k n).compl

theorem integrable_sq_norm_coe (n : ℕ) (f : SectorL2 n) :
    Integrable (fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2) (sectorMeasure n) := by
  have h := (MeasureTheory.Lp.memLp f).integrable_norm_rpow (p := (2 : ℝ≥0∞)) (by simp)
  simpa using h

/-- The squared `L²` error of the momentum cutoff equals the integral of the squared
norm against the indicator of the complement of the cutoff ball. -/
theorem norm_sq_sub_truncSector (n : ℕ) (f : SectorL2 n) (k : ℕ) :
    ‖(f - truncSector ((k : ℝ)) f : SectorL2 n)‖ ^ 2
      = ∫ q, ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1) ∂(sectorMeasure n) := by
  have hpt : ∀ q : Fin n → Mom3,
      ‖((f : (Fin n → Mom3) → ℂ) q * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1))‖ ^ 2
        = ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1) := by
    intro q
    by_cases hq : q ∈ omegaBall ((k : ℝ)) n
    · rw [if_pos hq, if_pos hq, mul_zero, mul_zero, norm_zero]
      norm_num
    · rw [if_neg hq, if_neg hq, mul_one, mul_one]
  have hint := integrable_sq_norm_coe n f
  have h1 : ‖(f - truncSector ((k : ℝ)) f : SectorL2 n)‖
      = (eLpNorm ((f - truncSector ((k : ℝ)) f : SectorL2 n) : (Fin n → Mom3) → ℂ)
          2 (sectorMeasure n)).toReal :=
    Lp.norm_def _
  have h2 : eLpNorm ((f - truncSector ((k : ℝ)) f : SectorL2 n) : (Fin n → Mom3) → ℂ)
      2 (sectorMeasure n)
      = eLpNorm (fun q => (f : (Fin n → Mom3) → ℂ) q
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) 2 (sectorMeasure n) :=
    eLpNorm_congr_ae (coe_sub_truncSector ((k : ℝ)) f)
  have h3 : eLpNorm (fun q => (f : (Fin n → Mom3) → ℂ) q
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) 2 (sectorMeasure n)
      = (∫⁻ q, ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ₑ
        ^ ((2 : ℝ≥0∞).toReal) ∂(sectorMeasure n)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
  have h4 : ∫⁻ q, ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ₑ
      ^ ((2 : ℝ≥0∞).toReal) ∂(sectorMeasure n)
      = ∫⁻ q, ENNReal.ofReal (‖(fun q => (f : (Fin n → Mom3) → ℂ) q
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2)
        ∂(sectorMeasure n) := by
    refine lintegral_congr fun q => ?_
    rw [← ofReal_norm, show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by simp,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, pow_two]
  have hint2 : Integrable (fun q => ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2) (sectorMeasure n) := by
    have hEq : (fun q => ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
        * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2)
        = (fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1)) := funext hpt
    rw [hEq]
    refine Integrable.mono hint
      ((integrable_sq_norm_coe n f).1.mul (aestronglyMeasurable_ball_compl_if ((k : ℝ)) n)) ?_
    refine Filter.Eventually.of_forall fun q => ?_
    by_cases hq : q ∈ omegaBall ((k : ℝ)) n
    · rw [if_pos hq, mul_zero, norm_zero, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
      exact pow_nonneg (norm_nonneg _) 2
    · rw [if_neg hq, mul_one]
  have h5 : ENNReal.ofReal (∫ q, ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2 ∂(sectorMeasure n))
      = ∫⁻ q, ENNReal.ofReal (‖(fun q => (f : (Fin n → Mom3) → ℂ) q
          * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2)
        ∂(sectorMeasure n) :=
    ofReal_integral_eq_lintegral_ofReal hint2
      (Filter.Eventually.of_forall fun q => by
        simpa only [Pi.zero_apply] using pow_nonneg (norm_nonneg _) 2)
  have hnn : 0 ≤ ∫ q, ‖(fun q => (f : (Fin n → Mom3) → ℂ) q
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℂ) else 1)) q‖ ^ 2 ∂(sectorMeasure n) :=
    integral_nonneg fun q => by
      simpa only [Pi.zero_apply] using pow_nonneg (norm_nonneg _) 2
  have hexp : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  rw [h1, h2, h3, h4, ← h5, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hnn, hexp, rpow_half_sq _ hnn,
    integral_congr_ae (Filter.Eventually.of_forall fun q => hpt q)]

/-- The squared `L²` cutoff error tends to zero with the cutoff radius. -/
theorem norm_sq_sub_truncSector_tendsto (n : ℕ) (f : SectorL2 n) :
    Tendsto (fun k : ℕ => ‖(f - truncSector ((k : ℝ)) f : SectorL2 n)‖ ^ 2) atTop
      (nhds 0) := by
  have hint := integrable_sq_norm_coe n f
  have h_bound : ∀ k : ℕ, ∀ᵐ q ∂(sectorMeasure n),
      ‖(fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
        * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1)) q‖
        ≤ (fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2) q := by
    intro k
    refine Filter.Eventually.of_forall fun q => ?_
    by_cases hq : q ∈ omegaBall ((k : ℝ)) n
    · simp only [if_pos hq, mul_zero, norm_zero]
      exact pow_nonneg (norm_nonneg _) 2
    · simp only [if_neg hq, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
      exact le_rfl
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1)) (sectorMeasure n) := by
    intro k
    exact (integrable_sq_norm_coe n f).1.mul (aestronglyMeasurable_ball_compl_if ((k : ℝ)) n)
  have h_lim : ∀ᵐ q ∂(sectorMeasure n), Tendsto
      (fun k : ℕ => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
        * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1)) atTop (nhds 0) := by
    refine Filter.Eventually.of_forall fun q => ?_
    refine Filter.Tendsto.congr'
      (Filter.eventually_atTop.2 ⟨⌈hamWeight n q⌉₊ + 1, fun k hk => ?_⟩)
      tendsto_const_nhds
    have hmem : q ∈ omegaBall ((k : ℝ)) n := by
      show ∀ j : Fin n, omega1 (q j) ≤ ((k : ℝ))
      intro j
      have hj1 : omega1 (q j) ≤ hamWeight n q := by
        refine le_trans (Finset.single_le_sum
          (f := fun i : Fin n => omega1 (q i)) (fun i _ => omega1_nonneg _)
          (Finset.mem_univ j)) ?_
        rfl
      have hj2 : hamWeight n q ≤ (((⌈hamWeight n q⌉₊ : ℕ) : ℕ) : ℝ) := Nat.le_ceil _
      have hj3 : (((⌈hamWeight n q⌉₊ : ℕ) : ℕ) : ℝ)
          ≤ (((⌈hamWeight n q⌉₊ + 1 : ℕ) : ℕ) : ℝ) := by exact_mod_cast le_self_add
      have hj4 : (((⌈hamWeight n q⌉₊ + 1 : ℕ) : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast hk
      exact le_trans hj1 (le_trans hj2 (le_trans hj3 hj4))
    show (0 : ℝ) = ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1)
    rw [if_pos hmem, mul_zero]
  have hDCT := tendsto_integral_of_dominated_convergence
    (F := fun (k : ℕ) (q : Fin n → Mom3) => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2
      * (if q ∈ omegaBall ((k : ℝ)) n then (0 : ℝ) else 1))
    (f := fun _ => (0 : ℝ)) (fun q => ‖(f : (Fin n → Mom3) → ℂ) q‖ ^ 2)
    hF_meas hint h_bound h_lim
  simp only [norm_sq_sub_truncSector]
  simpa using hDCT

/-! ### §3 Dense cutoff-composed sequences -/

/-- Cutoff-composed dense sequence in sector `n`: the cutoff radius and the
dense-sequence index are paired into one natural number. -/
noncomputable def truncSectorSeq (n : ℕ) : ℕ → SectorL2 n :=
  fun j => truncSector (((Nat.unpair j).1 + 1 : ℕ) : ℝ) (ymSectorSeq n (Nat.unpair j).2)

theorem truncSectorSeq_apply (n j : ℕ) :
    truncSectorSeq n j
      = truncSector (((Nat.unpair j).1 + 1 : ℕ) : ℝ) (ymSectorSeq n (Nat.unpair j).2) :=
  rfl

theorem truncSectorSeq_dense (n : ℕ) : DenseRange (truncSectorSeq n) := by
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h2ε2 : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
  obtain ⟨m, hm⟩ :=
    Filter.eventually_atTop.mp
      ((norm_sq_sub_truncSector_tendsto n g).eventually (Iio_mem_nhds h2ε2))
  have hd := ymSectorSeq_dense n g
  rw [Metric.mem_closure_iff] at hd
  obtain ⟨i, hi, hdi⟩ := hd (ε / 2) (half_pos hε)
  obtain ⟨i', rfl⟩ := hi
  refine ⟨truncSectorSeq n (Nat.pair m i'), ⟨Nat.pair m i', rfl⟩, ?_⟩
  rw [dist_eq_norm, truncSectorSeq_apply, Nat.unpair_pair]
  have hsplit := norm_add_le (g - truncSector (((m + 1 : ℕ) : ℝ)) g)
      (truncSector (((m + 1 : ℕ) : ℝ)) g
        - truncSector (((m + 1 : ℕ) : ℝ)) (ymSectorSeq n i'))
  rw [sub_add_sub_cancel] at hsplit
  have hA : ‖truncSector (((m + 1 : ℕ) : ℝ)) g
      - truncSector (((m + 1 : ℕ) : ℝ)) (ymSectorSeq n i')‖ ≤ ‖g - ymSectorSeq n i'‖ :=
    norm_truncSector_sub _ _ _
  rw [dist_eq_norm] at hdi
  have hB : ‖g - truncSector (((m + 1 : ℕ) : ℝ)) g‖ ^ 2 < (ε / 2) ^ 2 :=
    hm (m + 1) (Nat.le_succ m)
  have hB' : ‖g - truncSector (((m + 1 : ℕ) : ℝ)) g‖ < ε / 2 := by
    have hsq : ‖g - truncSector (((m + 1 : ℕ) : ℝ)) g‖
        = Real.sqrt (‖g - truncSector (((m + 1 : ℕ) : ℝ)) g‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    have h₂ : Real.sqrt ((ε / 2) ^ 2) = ε / 2 := by
      rw [Real.sqrt_sq (show (0 : ℝ) ≤ ε / 2 by linarith)]
    rw [hsq]
    exact lt_of_lt_of_eq (Real.sqrt_lt_sqrt (by positivity) hB) h₂
  refine lt_of_le_of_lt hsplit ?_
  exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt (le_of_lt hB') (lt_of_le_of_lt hA hdi))
    (by ring)

/-! ### §4 Density of the generator domain -/

theorem genDomProp_truncSectorSeq_net (p : Σ s : Finset ℕ, {i // i ∈ s} → ℕ) :
    genDomProp (ymDenseVec truncSectorSeq p) := by
  intro k
  have hzero : ∀ n : ℕ, n ∉ p.1 →
      eLpNorm (fun q => ((hamWeight n q) ^ k : ℂ) *
        ((ymDenseVec truncSectorSeq p n : (Fin n → Mom3) → ℂ) q)) 2 (sectorMeasure n) = 0 := by
    intro n hn
    have hsec : (ymDenseVec truncSectorSeq p) n = (0 : SectorL2 n) := by
      rw [ymDenseVec_apply, dif_neg hn]
    refine Eq.trans (eLpNorm_congr_ae ?_) eLpNorm_zero'
    rw [hsec]
    filter_upwards [Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with q hq
    rw [hq, Pi.zero_apply, mul_zero]
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn : n ∈ p.1
    · have hsec : (ymDenseVec truncSectorSeq p) n
        = truncSector (((Nat.unpair (p.2 ⟨n, hn⟩)).1 + 1 : ℕ) : ℝ)
            (ymSectorSeq n (Nat.unpair (p.2 ⟨n, hn⟩)).2) := by
        rw [ymDenseVec_apply, dif_pos hn, truncSectorSeq_apply]
      rw [hsec]
      exact eLpNorm_weighted_truncSector_lt_top _ k _ (by positivity)
    · rw [hzero n hn]
      exact ENNReal.zero_ne_top
  · have hfin : ({n : ℕ | n ∈ p.1} : Set ℕ).Finite :=
      Set.Finite.ofFinset p.1 (fun x => Finset.mem_coe)
    have hcof : {n : ℕ | n ∉ p.1} ∈ (Filter.cofinite : Filter ℕ) :=
      Set.Finite.compl_mem_cofinite hfin
    refine Summable.congr_cofinite summable_zero ?_
    refine Filter.eventually_of_mem hcof fun n hn => ?_
    simp only []
    rw [hzero n hn]
    simp

theorem mem_genDomain_ymDenseVec (p : Σ s : Finset ℕ, {i // i ∈ s} → ℕ) :
    ymDenseVec truncSectorSeq p ∈ genDomain :=
  genDomProp_truncSectorSeq_net p

/-- The generator domain is dense in the Fock Hilbert space. -/
theorem genDomain_dense : Dense (genDomain : Set YMHilb) := by
  have hd : DenseRange (ymDenseVec truncSectorSeq) :=
    ymDenseVec_dense truncSectorSeq truncSectorSeq_dense
  have hsub : Set.range (ymDenseVec truncSectorSeq) ⊆ (genDomain : Set YMHilb) :=
    Set.range_subset_iff.2 fun p => mem_genDomain_ymDenseVec p
  exact Dense.mono hsub hd

end Judge.FockDomain

end
