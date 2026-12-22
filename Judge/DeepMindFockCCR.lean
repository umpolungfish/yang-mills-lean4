module

import Imscribing.YangMills.Core
import Imscribing.YangMills.YMFock

/-!
The Fock-space canonical commutation relation for the free scalar field, at the
coefficient-function level (`fockCCR`): `annSec (n+1) m creSec (n+1) m' = creSec n m' annSec n m + (pair m m') • psi`. All sorry-free.
-/

namespace Judge.FockCCR

open scoped ComplexConjugate
open MeasureTheory Measure Real Complex YM YangMills Fin
open scoped ENNReal NNReal

noncomputable def pair (m m' : Mom3 → ℂ) : ℂ := ∫ q, conj (m q) * m' q ∂shellMeasure

/-- Slot-0 insertion as a plain (non-dependent) function. -/
noncomputable def consMom {n : ℕ} (q : Mom3) (r : Fin n → Mom3) : Fin (n + 1) → Mom3 :=
  @Fin.cons n (fun _ => Mom3) q r

@[simp] theorem consMom_zero {n : ℕ} (q : Mom3) (r : Fin n → Mom3) :
    consMom q r 0 = q := by simp only [consMom, Fin.cons_zero]

@[simp] theorem consMom_succ {n : ℕ} (q : Mom3) (r : Fin n → Mom3) (i : Fin n) :
    consMom q r i.succ = r i := by simp only [consMom, Fin.cons_succ]

/-- Creation coefficient function on sector `n`. -/
noncomputable def creCoe (n : ℕ) (m : Mom3 → ℂ) (g : (Fin n → Mom3) → ℂ) :
    (Fin (n + 1) → Mom3) → ℂ :=
  fun p => Real.rpow ((n + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))
    * ∑ j : Fin (n + 1), m (p j) * g (p ∘ j.succAbove)

/-- Annihilation coefficient function (deletes slot 0). -/
noncomputable def annCoe (n : ℕ) (m : Mom3 → ℂ) (h : (Fin (n + 1) → Mom3) → ℂ) :
    (Fin n → Mom3) → ℂ :=
  fun p => Real.rpow ((n + 1 : ℕ) : ℝ) (1 / 2 : ℝ)
    * ∫ q, conj (m q) * h (consMom q p) ∂shellMeasure

/-- Inverse square-root pairing. -/
theorem rpow_cancel (x : ℝ) (hx : 0 < x) :
    Real.rpow x (1 / 2 : ℝ) * Real.rpow x (-(1 / 2 : ℝ)) = 1 := by
  show x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1
  rw [← Real.rpow_add hx]
  simp

theorem rpow_cancel' (x : ℝ) (hx : 0 < x) :
    Real.rpow x (-(1 / 2 : ℝ)) * Real.rpow x (1 / 2 : ℝ) = 1 := by
  rw [mul_comm]
  exact rpow_cancel x hx

theorem rpow_cancel_c (x : ℝ) (hx : 0 < x) :
    (↑(Real.rpow x (1 / 2 : ℝ)) * ↑(Real.rpow x (-(1 / 2 : ℝ))) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
  exact congrArg Complex.ofReal (rpow_cancel x hx)

theorem rpow_cancel'_c (x : ℝ) (hx : 0 < x) :
    (↑(Real.rpow x (-(1 / 2 : ℝ))) * ↑(Real.rpow x (1 / 2 : ℝ)) : ℂ) = 1 := by
  rw [mul_comm]
  exact rpow_cancel_c x hx

/-- Split the sector-`(n+1)` integral at slot `j`. -/
theorem integral_split (j : Fin (n + 1)) (F : (Fin (n + 1) → Mom3) → ℂ)
    (hF : Measurable F) (hiF : Integrable F (sectorMeasure (n + 1))) :
    ∫ p, F p ∂(sectorMeasure (n + 1))
      = ∫ p', ∫ q, F (insertNth j q p') ∂shellMeasure ∂(sectorMeasure n) := by
  have hpi : sectorMeasure (n + 1) = Measure.pi fun _ : Fin (n + 1) => shellMeasure := rfl
  have hmp := (measurePreserving_piFinSuccAbove (fun _ => shellMeasure) j).symm
  have hint : Integrable
      (fun x : Mom3 × (Fin n → Mom3) =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) j).symm x))
      ((shellMeasure).prod (Measure.pi fun _ => shellMeasure)) :=
    hmp.integrable_comp_of_integrable (g := F) hiF
  rw [hpi, ← hmp.map_eq, integral_map_equiv _ F, integral_prod_symm _ hint]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk]
  rfl

/-- Deleting the `(i.succ)`-slot of the cons-insertion returns the cons-insertion
into the `i`-deletion. -/
theorem insert_comp (n : ℕ) (g : Fin (n + 1) → Mom3) (q : Mom3) (i : Fin (n + 1)) :
    (consMom q g) ∘ ((i.succ).succAbove) = consMom q (g ∘ i.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [Function.comp_apply, succ_succAbove_zero, consMom_zero, consMom_zero]
  · rw [Function.comp_apply, succ_succAbove_succ, consMom_succ, consMom_succ,
      Function.comp_apply]

set_option maxHeartbeats 1000000 in
/-- The pointwise CCR at the coefficient level, at a single point: per-slice
integrability is only needed along the deletions of `p`. -/
theorem annCoe_creCoe_at (n : ℕ) (m m' : Mom3 → ℂ) (g : (Fin (n + 1) → Mom3) → ℂ)
    (hm : Measurable m) (hm' : Measurable m') (hg : Measurable g)
    (h1 : Integrable (fun q => conj (m q) * m' q) shellMeasure)
    (p : Fin (n + 1) → Mom3)
    (h2 : ∀ i : Fin (n + 1),
      Integrable (fun q => conj (m q) * g (consMom q (p ∘ i.succAbove))) shellMeasure) :
    annCoe (n + 1) m (creCoe (n + 1) m' g) p
      = pair m m' * g p + creCoe n m' (annCoe n m g) p := by
  have key0 : ∀ q : Mom3, consMom q p ∘ (0 : Fin (n + 2)).succAbove = p := by
    intro q
    funext j
    rw [Function.comp_apply, succAbove_zero, consMom_succ]
  have hPsucc : ∀ (q : Mom3) (i : Fin (n + 1)),
      consMom q p ∘ ((i.succ).succAbove) = consMom q (p ∘ i.succAbove) :=
    fun q i => insert_comp n p q i
  have hF0 : (fun q : Mom3 => conj (m q) * m' (consMom q p 0)
        * g (consMom q p ∘ (0 : Fin (n + 2)).succAbove))
      = fun q : Mom3 => g p * (conj (m q) * m' q) := by
    funext q
    rw [consMom_zero, key0, mul_comm (conj (m q) * m' q) (g p)]
  have hFi : ∀ (i : Fin (n + 1)) (q : Mom3), conj (m q) * m' (consMom q p i.succ)
        * g (consMom q p ∘ (i.succ).succAbove)
      = m' (p i) * (conj (m q) * g (consMom q (p ∘ i.succAbove))) := by
    intro i q
    rw [consMom_succ, hPsucc q i]
    ring
  have hint0 : Integrable (fun q : Mom3 => conj (m q) * m' (consMom q p 0)
        * g (consMom q p ∘ (0 : Fin (n + 2)).succAbove)) shellMeasure := by
    rw [hF0]
    exact h1.const_mul (g p)
  have hinti : ∀ i : Fin (n + 1), Integrable (fun q : Mom3 => conj (m q)
        * m' (consMom q p i.succ) * g (consMom q p ∘ (i.succ).succAbove))
      shellMeasure := by
    intro i
    simp only [hFi i]
    exact (h2 i).const_mul (m' (p i))
  have hintsum' : ∀ j : Fin (n + 2), Integrable (fun q : Mom3 => conj (m q)
        * m' (consMom q p j) * g (consMom q p ∘ j.succAbove)) shellMeasure := by
    intro j
    refine Fin.cases (hint0) (fun i => hinti i) j
  have hstep1 : ∀ q : Mom3, conj (m q) * (Real.rpow (((n + 1 : ℕ) + 1 : ℕ) : ℝ)
        (-(1 / 2 : ℝ)) * ∑ j : Fin ((n + 1 : ℕ) + 1), m' (consMom q p j)
          * g (consMom q p ∘ j.succAbove))
      = Real.rpow (((n + 1 : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))
        * ∑ j : Fin ((n + 1 : ℕ) + 1), conj (m q) * m' (consMom q p j)
          * g (consMom q p ∘ j.succAbove) := by
    intro q
    rw [mul_left_comm (conj (m q)), Finset.mul_sum (a := conj (m q))]
    simp only [mul_assoc]
  have h0 : ∫ q, conj (m q) * m' (consMom q p 0)
        * g (consMom q p ∘ (0 : Fin (n + 2)).succAbove) ∂shellMeasure
      = pair m m' * g p := by
    rw [hF0, integral_const_mul, ← pair, mul_comm]
  have hi : ∀ i : Fin (n + 1), ∫ q, conj (m q) * m' (consMom q p i.succ)
        * g (consMom q p ∘ (i.succ).succAbove) ∂shellMeasure
      = m' (p i) * ∫ q, conj (m q) * g (consMom q (p ∘ i.succAbove)) ∂shellMeasure := by
    intro i
    simp only [hFi i]
    rw [integral_const_mul]
  have hRsum : ∑ i : Fin (n + 1), m' (p i) * (Real.rpow ((n + 1 : ℕ) : ℝ)
        (1 / 2 : ℝ) * ∫ q, conj (m q) * g (consMom q (p ∘ i.succAbove)) ∂shellMeasure)
      = Real.rpow ((n + 1 : ℕ) : ℝ) (1 / 2 : ℝ) * ∑ i : Fin (n + 1), m' (p i)
        * ∫ q, conj (m q) * g (consMom q (p ∘ i.succAbove)) ∂shellMeasure := by
    simp only [Finset.mul_sum, mul_left_comm]
  have hsplit : ∫ (a : Mom3), ∑ j : Fin ((n + 1 : ℕ) + 1), conj (m a)
        * m' (consMom a p j) * g (consMom a p ∘ j.succAbove) ∂shellMeasure
      = ∑ j : Fin ((n + 1 : ℕ) + 1), ∫ (a : Mom3), conj (m a) * m' (consMom a p j)
        * g (consMom a p ∘ j.succAbove) ∂shellMeasure :=
    integral_finset_sum Finset.univ (fun j _ => hintsum' j)
  simp only [annCoe, creCoe]
  have hpos : (0 : ℝ) < (((n + 1 : ℕ) + 1 : ℕ) : ℝ) := by positivity
  have hpos' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hr := rpow_cancel_c (((n + 1 : ℕ) + 1 : ℕ) : ℝ) hpos
  have hr' := rpow_cancel'_c ((n + 1 : ℕ) : ℝ) hpos'
  simp only [hstep1, integral_const_mul]
  rw [hsplit]
  simp only []
  rw [Fin.sum_univ_succ]
  rw [h0]
  simp only [hi]
  rw [hRsum, ← mul_assoc, hr, one_mul, ← mul_assoc, hr', one_mul]

/-- The pointwise CCR at the coefficient level. -/
theorem annCoe_creCoe (n : ℕ) (m m' : Mom3 → ℂ) (g : (Fin (n + 1) → Mom3) → ℂ)
    (hm : Measurable m) (hm' : Measurable m') (hg : Measurable g)
    (h1 : Integrable (fun q => conj (m q) * m' q) shellMeasure)
    (h2 : ∀ r : Fin n → Mom3,
      Integrable (fun q => conj (m q) * g (consMom q r)) shellMeasure) :
    annCoe (n + 1) m (creCoe (n + 1) m' g)
      = fun p => pair m m' * g p + creCoe n m' (annCoe n m g) p := by
  funext p
  exact annCoe_creCoe_at n m m' g hm hm' hg h1 p (fun i => h2 (p ∘ i.succAbove))

section L2Bounds

/-- Squaring the L2 eLpNorm recovers the squared-enorm lintegral. -/
theorem eLpNorm_sq_two {α : Type*} {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {μ : Measure α} :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by simp) (by simp)]
  rw [show ENNReal.toReal (2 : ℝ≥0∞) = 2 from by norm_num]
  rw [pow_two, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
    show ((1 : ℝ) / 2 + (1 : ℝ) / 2) = 1 from by norm_num, ENNReal.rpow_one]

/-- Pointwise Cauchy-Schwarz for finite complex sums (norm form). -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ‖∑ j, a j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, ‖a j‖ ^ 2 := by
  have h1 : ‖∑ j, a j‖ ≤ ∑ j, ‖a j‖ := norm_sum_le (Finset.univ : Finset ι) a
  have h2 : (∑ j : ι, ‖a j‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, ‖a j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun j => ‖a j‖)
      (fun _ => (1 : ℝ))
    rw [show (∑ j : ι, ‖a j‖ * 1) = ∑ j : ι, ‖a j‖ from by simp] at h
    rw [show (∑ _x : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) from by
      simp [Finset.sum_const, Finset.card_univ]] at h
    rwa [mul_comm] at h
  calc ‖∑ j, a j‖ ^ 2 ≤ (∑ j, ‖a j‖) ^ 2 := by gcongr
    _ ≤ (Fintype.card ι : ℝ) * ∑ j, ‖a j‖ ^ 2 := h2

theorem enorm_c (z : ℂ) : (‖z‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]
  rfl

theorem enorm_c_sq (z : ℂ) : (‖z‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [enorm_c, sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]

/-- Lintegrate split at slot `j` (ENNReal version of `integral_split`). -/
theorem lintegral_split (n : ℕ) (j : Fin (n + 1)) (G : (Fin (n + 1) → Mom3) → ℝ≥0∞)
    (hG : AEMeasurable G (sectorMeasure (n + 1))) :
    ∫⁻ p, G p ∂(sectorMeasure (n + 1))
      = ∫⁻ p', ∫⁻ q, G (insertNth j q p') ∂shellMeasure ∂(sectorMeasure n) := by
  have hpi : sectorMeasure (n + 1) = Measure.pi fun _ : Fin (n + 1) => shellMeasure := rfl
  have hmp := (measurePreserving_piFinSuccAbove (fun _ => shellMeasure) j).symm
  have hGmap : AEMeasurable G (Measure.map
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) j).symm
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure))) := by
    rw [hmp.map_eq]
    exact hG
  have hG' : AEMeasurable
      (fun z : Mom3 × (Fin n → Mom3) =>
        G ((MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) j).symm z))
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) :=
    AEMeasurable.comp_measurable hGmap hmp.measurable
  rw [hpi, MeasurePreserving.lintegral_map_equiv G _ hmp, lintegral_prod_symm _ hG']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  rfl

/-- Fubini factorization of the joint second-moment integral. -/
theorem lintegral_factor_m'u (n : ℕ) (j : Fin (n + 1)) (m' : Mom3 → ℂ) (hm' : Measurable m')
    (u : (Fin n → Mom3) → ℂ) (hu : AEMeasurable u (sectorMeasure n))
    (hu2 : AEMeasurable (fun p : Fin (n + 1) → Mom3 =>
      ‖m' (p j)‖ₑ ^ 2 * ‖u (p ∘ j.succAbove)‖ₑ ^ 2) (sectorMeasure (n + 1))) :
    ∫⁻ p : Fin (n + 1) → Mom3, ‖m' (p j)‖ₑ ^ 2 * ‖u (p ∘ j.succAbove)‖ₑ ^ 2
        ∂(sectorMeasure (n + 1))
      = (∫⁻ q : Mom3, ‖m' q‖ₑ ^ 2 ∂shellMeasure)
          * ∫⁻ p' : Fin n → Mom3, ‖u p'‖ₑ ^ 2 ∂(sectorMeasure n) := by
  have hsame : ∀ q : Mom3, ∀ p' : Fin n → Mom3,
      insertNth (α := fun _ => Mom3) j q p' j = q :=
    fun q p' => Fin.insertNth_apply_same (α := fun _ => Mom3) j q p'
  have hcomp : ∀ q : Mom3, ∀ p' : Fin n → Mom3,
      (insertNth (α := fun _ => Mom3) j q p') ∘ j.succAbove = p' := fun q p' => funext fun k => by
    rw [Function.comp_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ => Mom3) j q p' k
  rw [lintegral_split n j (fun p : Fin (n + 1) → Mom3 =>
    ‖m' (p j)‖ₑ ^ 2 * ‖u (p ∘ j.succAbove)‖ₑ ^ 2) hu2]
  dsimp only
  simp only [hsame, hcomp, lintegral_mul_const _ (hm'.enorm.pow_const 2)]
  rw [lintegral_const_mul'' _ (hu.enorm.pow_const 2)]

/-- Measurability of the coordinate-deletion map. -/
theorem measurable_consTail (n : ℕ) (j : Fin (n + 1)) :
    Measurable fun p : Fin (n + 1) → Mom3 => p ∘ j.succAbove :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (j.succAbove i)

/-- The creation coefficient of an L2 sector vector is L2 on the next sector,
with the sharp per-sector bound. -/
theorem eLpNorm_creCoe_sq_le (n : ℕ) (m' : Mom3 → ℂ) (hm' : Measurable m')
    (psi : SectorL2 n) :
    eLpNorm (creCoe n m' (psi : (Fin n → Mom3) → ℂ)) 2 (sectorMeasure (n + 1)) ^ 2
      ≤ (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m' 2 shellMeasure) ^ 2
        * (eLpNorm (psi : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)) ^ 2 := by
  have hL := eLpNorm_sq_two (f := creCoe n m' (psi : (Fin n → Mom3) → ℂ))
    (μ := sectorMeasure (n + 1))
  have hM := eLpNorm_sq_two (f := m') (μ := shellMeasure)
  have hP := eLpNorm_sq_two (f := (psi : (Fin n → Mom3) → ℂ)) (μ := sectorMeasure n)
  rw [hL, hM, hP]
  have hb1 : ∫⁻ x : Fin (n + 1) → Mom3,
      ‖creCoe n m' (psi : (Fin n → Mom3) → ℂ) x‖ₑ ^ (2 : ℝ) ∂(sectorMeasure (n + 1))
      = ∫⁻ x : Fin (n + 1) → Mom3,
      ‖creCoe n m' (psi : (Fin n → Mom3) → ℂ) x‖ₑ ^ 2 ∂(sectorMeasure (n + 1)) :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.rpow_natCast _ 2)
  have hb2 : ∫⁻ x : Mom3, ‖m' x‖ₑ ^ (2 : ℝ) ∂shellMeasure
      = ∫⁻ x : Mom3, ‖m' x‖ₑ ^ 2 ∂shellMeasure :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.rpow_natCast _ 2)
  have hb3 : ∫⁻ x : Fin n → Mom3,
      ‖(psi : (Fin n → Mom3) → ℂ) x‖ₑ ^ (2 : ℝ) ∂(sectorMeasure n)
      = ∫⁻ x : Fin n → Mom3, ‖(psi : (Fin n → Mom3) → ℂ) x‖ₑ ^ 2 ∂(sectorMeasure n) :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.rpow_natCast _ 2)
  rw [hb1, hb2, hb3]
  -- pointwise real bound
  have hpw : ∀ p : Fin (n + 1) → Mom3,
      (‖creCoe n m' (psi : (Fin n → Mom3) → ℂ) p‖ₑ : ℝ≥0∞) ^ 2
        ≤ ∑ j : Fin (n + 1),
          (‖m' (p j)‖ₑ : ℝ≥0∞) ^ 2
            * (‖(psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖ₑ : ℝ≥0∞) ^ 2 := by
    intro p
    have hcard : (0 : ℝ) < (((n : ℕ) + 1 : ℕ) : ℝ) := by positivity
    simp only [creCoe]
    have hcs := norm_sum_sq_le_card_mul_sum_sq
      (fun j : Fin (n + 1) => m' (p j) * (psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove))
    simp only [norm_mul] at hcs
    rw [Fintype.card_fin] at hcs
    have hscal : ‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖
        = Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) :=
      RCLike.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hcard) _)
    have hkey : (Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))) ^ 2
        * (((n : ℕ) + 1 : ℕ) : ℝ) = 1 := by
      have h2 : Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))
          * Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))
          = Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-1 : ℝ) := by
        show (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
            * (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
            = (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (-1 : ℝ))
        rw [← Real.rpow_add hcard (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)),
          show (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = (-1 : ℝ) from by norm_num]
      rw [pow_two, h2]
      show (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) * (↑(((n : ℕ) + 1 : ℕ) : ℝ)) = 1
      rw [Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hcard)]
    have hstep : ‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          * ∑ j : Fin (n + 1), m' (p j) * (psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖ ^ 2
        ≤ (Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))) ^ 2
          * ((((n : ℕ) + 1 : ℕ) : ℝ)
            * ∑ j : Fin (n + 1),
              (‖m' (p j)‖ * ‖(psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖) ^ 2) := by
      have h1 : ‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ)) : ℝ) : ℂ)
            * ∑ j : Fin (n + 1), m' (p j) * (psi : (Fin n → Mom3) → ℂ)
              (p ∘ j.succAbove)‖ ^ 2
          = (Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))) ^ 2
            * ‖∑ j : Fin (n + 1), m' (p j) * (psi : (Fin n → Mom3) → ℂ)
              (p ∘ j.succAbove)‖ ^ 2 := by
        rw [norm_mul, hscal, mul_pow]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    rw [enorm_c_sq]
    refine le_trans (ENNReal.ofReal_mono hstep) ?_
    rw [← mul_assoc, hkey, one_mul, ENNReal.ofReal_sum_of_nonneg
      (fun j _ => by positivity)]
    exact (Finset.sum_congr rfl fun j _ => by
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← enorm_c_sq,
        ← enorm_c_sq]).le
  -- ENNReal assembly
  refine le_trans (lintegral_mono fun p => hpw p) ?_
  have hsum : ∫⁻ p : Fin (n + 1) → Mom3,
      ∑ j : Fin (n + 1), (‖m' (p j)‖ₑ : ℝ≥0∞) ^ 2
        * (‖(psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖ₑ : ℝ≥0∞) ^ 2
      ∂(sectorMeasure (n + 1))
      = ∑ j : Fin (n + 1), ∫⁻ p : Fin (n + 1) → Mom3,
          (‖m' (p j)‖ₑ : ℝ≥0∞) ^ 2
            * (‖(psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖ₑ : ℝ≥0∞) ^ 2
          ∂(sectorMeasure (n + 1)) :=
    lintegral_finset_sum' Finset.univ (fun j _ =>
      (((hm'.comp (measurable_pi_apply j)).aemeasurable.enorm).pow_const 2).mul
        ((((MeasureTheory.Lp.stronglyMeasurable psi).comp_measurable
          (measurable_consTail n j)).aemeasurable.enorm).pow_const 2))
  have hsplit : ∀ j : Fin (n + 1),
      ∫⁻ p : Fin (n + 1) → Mom3, (‖m' (p j)‖ₑ : ℝ≥0∞) ^ 2
          * (‖(psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove)‖ₑ : ℝ≥0∞) ^ 2
        ∂(sectorMeasure (n + 1))
      = (∫⁻ q : Mom3, (‖m' q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure)
          * ∫⁻ p' : Fin n → Mom3,
            (‖(psi : (Fin n → Mom3) → ℂ) p'‖ₑ : ℝ≥0∞) ^ 2 ∂(sectorMeasure n) := by
    intro j
    exact lintegral_factor_m'u n j m' hm' (psi : (Fin n → Mom3) → ℂ)
      ((MeasureTheory.Lp.stronglyMeasurable psi).aemeasurable)
      ((((hm'.comp (measurable_pi_apply j)).aemeasurable.enorm).pow_const 2).mul
        ((((MeasureTheory.Lp.stronglyMeasurable psi).comp_measurable
          (measurable_consTail n j)).aemeasurable.enorm).pow_const 2))
  rw [hsum]
  simp only [hsplit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]

/-- Cauchy-Schwarz for complex integrals, in ENNReal form. -/
theorem enorm_integral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : α → ℂ)
    (hmf : AEMeasurable f μ) (hmg : AEMeasurable g μ) :
    (‖∫ a, conj (f a) * g a ∂μ‖ₑ : ℝ≥0∞)
      ≤ (∫⁻ a, (‖f a‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
        * (∫⁻ a, (‖g a‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  refine le_trans (enorm_integral_le_lintegral_enorm _) ?_
  rw [lintegral_congr_ae (Filter.Eventually.of_forall fun a => by
    rw [enorm_mul, RCLike.enorm_conj])]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hmf.enorm hmg.enorm

/-- Measurability of the slot-0 insertion with a fixed tail. -/
theorem measurable_consMom (n : ℕ) (p : Fin n → Mom3) :
    Measurable (fun q : Mom3 => consMom q p) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [consMom_zero] using measurable_id
  · simpa only [consMom_succ] using measurable_const

/-- Measurability of the slot-0 insertion as a two-variable map. -/
theorem measurable_consMomPair (n : ℕ) :
    Measurable (fun z : (Fin n → Mom3) × Mom3 => consMom z.2 z.1) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [consMom_zero] using measurable_snd
  · simpa only [consMom_succ] using (measurable_pi_apply i).comp measurable_fst

/-- Tonelli factorization of the annihilation second moment (cons-side). -/
theorem lintegral_slice_ann (n : ℕ) (u : (Fin (n + 1) → Mom3) → ℂ)
    (huM : AEMeasurable u (sectorMeasure (n + 1))) :
    ∫⁻ p : Fin n → Mom3,
        ∫⁻ q : Mom3, (‖u (consMom q p)‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure
      ∂(sectorMeasure n)
      = ∫⁻ r : Fin (n + 1) → Mom3, (‖u r‖ₑ : ℝ≥0∞) ^ 2 ∂(sectorMeasure (n + 1)) := by
  rw [lintegral_split n 0 (fun r : Fin (n + 1) → Mom3 => (‖u r‖ₑ : ℝ≥0∞) ^ 2)
    ((huM.enorm).pow_const 2)]
  simp only [Fin.insertNth_zero', consMom]

/-- The annihilation coefficient of an L2 sector vector is L2 on the previous sector,
with the sharp per-sector bound. -/
theorem eLpNorm_annCoe_sq_le (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (h : SectorL2 (n + 1)) :
    eLpNorm (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) 2 (sectorMeasure n) ^ 2
      ≤ (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
        * (eLpNorm (h : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))) ^ 2 := by
  have huM : AEMeasurable (h : (Fin (n + 1) → Mom3) → ℂ) (sectorMeasure (n + 1)) :=
    (MeasureTheory.Lp.stronglyMeasurable h).aemeasurable
  have hL := eLpNorm_sq_two (f := annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ))
    (μ := sectorMeasure n)
  have hM := eLpNorm_sq_two (f := m) (μ := shellMeasure)
  have hP := eLpNorm_sq_two (f := (h : (Fin (n + 1) → Mom3) → ℂ))
    (μ := sectorMeasure (n + 1))
  rw [hL, hM, hP]
  have hb1 : ∫⁻ p : Fin n → Mom3,
      ‖annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ) p‖ₑ ^ (2 : ℝ) ∂(sectorMeasure n)
      = ∫⁻ p : Fin n → Mom3,
      ‖annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ) p‖ₑ ^ 2 ∂(sectorMeasure n) :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun p => ENNReal.rpow_natCast _ 2)
  have hb2 : ∫⁻ q : Mom3, ‖m q‖ₑ ^ (2 : ℝ) ∂shellMeasure
      = ∫⁻ q : Mom3, ‖m q‖ₑ ^ 2 ∂shellMeasure :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun q => ENNReal.rpow_natCast _ 2)
  have hb3 : ∫⁻ r : Fin (n + 1) → Mom3,
      ‖(h : (Fin (n + 1) → Mom3) → ℂ) r‖ₑ ^ (2 : ℝ) ∂(sectorMeasure (n + 1))
      = ∫⁻ r : Fin (n + 1) → Mom3,
      ‖(h : (Fin (n + 1) → Mom3) → ℂ) r‖ₑ ^ 2 ∂(sectorMeasure (n + 1)) :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun r => ENNReal.rpow_natCast _ 2)
  rw [hb1, hb2, hb3]
  have hBmeas : AEMeasurable
      (fun p : Fin n → Mom3 =>
        ∫⁻ q : Mom3, (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2
          ∂shellMeasure)
      (sectorMeasure n) :=
    (((MeasureTheory.Lp.stronglyMeasurable h).comp_measurable
      (measurable_consMomPair n)).aemeasurable.enorm.pow_const 2).lintegral_prod_right'
  have hpos : (0 : ℝ) < (((n : ℕ) + 1 : ℕ) : ℝ) := by positivity
  have hscal : (‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ : ℝ≥0∞)
      = ENNReal.ofReal (Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ)) := by
    rw [enorm_c]
    exact congrArg ENNReal.ofReal
      (RCLike.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _))
  have hkey : (Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ)) ^ 2
      = (((n : ℕ) + 1 : ℕ) : ℝ) := by
    have h2 : Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ)
        * Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ)
        = (((n : ℕ) + 1 : ℕ) : ℝ) := by
      show (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
          * (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
          = (((n : ℕ) + 1 : ℕ) : ℝ)
      rw [← Real.rpow_add hpos (1 / 2 : ℝ) (1 / 2 : ℝ),
        show ((1 : ℝ) / 2 + (1 / 2 : ℝ)) = 1 from by norm_num, Real.rpow_one]
    rw [pow_two, h2]
  have hkeyE : (‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ : ℝ≥0∞) ^ 2
      = (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) := by
    have h1 : (‖(↑(Real.rpow (((n : ℕ) + 1 : ℕ) : ℝ) (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ : ℝ≥0∞)
        = ENNReal.ofReal (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := hscal
    have hkey' : (↑(((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2
        = (((n : ℕ) + 1 : ℕ) : ℝ) := hkey
    rw [h1, sq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hpos) (1 / 2 : ℝ)), ← sq,
      hkey', ENNReal.ofReal_eq_coe_nnreal (le_of_lt hpos)]
    norm_cast
  have hcsE : ∀ p : Fin n → Mom3,
      (‖∫ q : Mom3, conj (m q) * (h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)
          ∂shellMeasure‖ₑ : ℝ≥0∞) ^ 2
        ≤ (∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure)
          * (∫⁻ q : Mom3,
            (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2
            ∂shellMeasure) := by
    intro p
    have hcs := enorm_integral_cs (μ := shellMeasure) m
      (fun q : Mom3 => (h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p))
      hm.aemeasurable
      (((MeasureTheory.Lp.stronglyMeasurable h).comp_measurable
        (measurable_consMom n p)).aemeasurable)
    simp only [] at hcs
    have hA : ∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂shellMeasure
        = ∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun q => ENNReal.rpow_natCast _ 2)
    have hB : ∫⁻ q : Mom3,
        (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂shellMeasure
        = ∫⁻ q : Mom3,
        (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun q => ENNReal.rpow_natCast _ 2)
    rw [hA, hB] at hcs
    calc (‖∫ q : Mom3, conj (m q) * (h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)
          ∂shellMeasure‖ₑ : ℝ≥0∞) ^ 2
        ≤ ((∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure) ^ (1 / 2 : ℝ)
            * (∫⁻ q : Mom3,
              (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2
              ∂shellMeasure) ^ (1 / 2 : ℝ)) ^ 2 := ENNReal.pow_le_pow_left (n := 2) hcs
      _ = (∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure)
            * (∫⁻ q : Mom3,
              (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2
              ∂shellMeasure) := by
          have hcol : ∀ w : ℝ≥0∞, (w ^ (1 / 2 : ℝ)) ^ 2 = w := by
            intro w
            rw [sq, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num)
              (by norm_num), show ((1 : ℝ) / 2 + (1 / 2 : ℝ)) = 1 from by norm_num,
              ENNReal.rpow_one]
          rw [mul_pow, hcol, hcol]
  have hpw : ∀ p : Fin n → Mom3,
      (‖annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ) p‖ₑ : ℝ≥0∞) ^ 2
        ≤ (((n : ℕ) + 1 : ℕ) : ℝ≥0∞)
          * (∫⁻ q : Mom3, (‖m q‖ₑ : ℝ≥0∞) ^ 2 ∂shellMeasure)
          * (∫⁻ q : Mom3,
            (‖(h : (Fin (n + 1) → Mom3) → ℂ) (consMom q p)‖ₑ : ℝ≥0∞) ^ 2
            ∂shellMeasure) := by
    intro p
    simp only [annCoe]
    rw [enorm_mul, mul_pow, hkeyE]
    refine le_trans (mul_le_mul_left' (hcsE p) (((n : ℕ) + 1 : ℕ) : ℝ≥0∞)) ?_
    rw [mul_assoc]
  refine le_trans (lintegral_mono fun p => hpw p) ?_
  rw [lintegral_const_mul'' _ hBmeas, lintegral_slice_ann n
    (h : (Fin (n + 1) → Mom3) → ℂ) huM]

end L2Bounds

section LpElements

/-- Strong measurability of the creation coefficient. -/
theorem aestronglyMeasurable_creCoe (n : ℕ) (m : Mom3 → ℂ) (hmm : MemLp m 2 shellMeasure)
    (psi : SectorL2 n) :
    AEStronglyMeasurable (creCoe n m (psi : (Fin n → Mom3) → ℂ)) (sectorMeasure (n + 1)) := by
  have hterm : ∀ j : Fin (n + 1),
      AEStronglyMeasurable
        (fun p : Fin (n + 1) → Mom3 =>
          m (p j) * (psi : (Fin n → Mom3) → ℂ) (p ∘ j.succAbove))
        (sectorMeasure (n + 1)) :=
    fun j => (hmm.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => shellMeasure) j)).mul
      (((MeasureTheory.Lp.stronglyMeasurable psi).comp_measurable
        (measurable_consTail n j)).aestronglyMeasurable)
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ => hterm j)).const_mul
    (↑(Real.rpow ((n + 1 : ℕ) : ℝ) (-(1 / 2 : ℝ))))

/-- L2-membership of the creation coefficient on the next sector. -/
theorem memLp_creCoe (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (psi : SectorL2 n) :
    MemLp (creCoe n m (psi : (Fin n → Mom3) → ℂ)) 2 (sectorMeasure (n + 1)) := by
  refine ⟨aestronglyMeasurable_creCoe n m hmm psi, ?_⟩
  have hbound := eLpNorm_creCoe_sq_le n m hm psi
  have hfin : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
      * (eLpNorm (psi : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)) ^ 2 < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp)
        (ENNReal.pow_lt_top_iff.mpr (Or.inl hmm.2)))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl (MeasureTheory.Lp.eLpNorm_lt_top psi)))
  have hsq := lt_of_le_of_lt hbound hfin
  exact ((ENNReal.pow_lt_top_iff).mp hsq).resolve_right (by simp)

/-- Strong measurability of the annihilation coefficient (parameterized-integral route). -/
theorem aestronglyMeasurable_annCoe (n : ℕ) (m : Mom3 → ℂ) (hmm : MemLp m 2 shellMeasure)
    (h : SectorL2 (n + 1)) :
    AEStronglyMeasurable (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) (sectorMeasure n) := by
  have hmsnd : AEStronglyMeasurable
      (fun z : (Fin n → Mom3) × Mom3 => m z.2) ((sectorMeasure n).prod shellMeasure) :=
    hmm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hpsic : AEStronglyMeasurable
      (fun z : (Fin n → Mom3) × Mom3 =>
        (h : (Fin (n + 1) → Mom3) → ℂ) (consMom z.2 z.1))
      ((sectorMeasure n).prod shellMeasure) :=
    ((MeasureTheory.Lp.stronglyMeasurable h).comp_measurable
      (measurable_consMomPair n)).aestronglyMeasurable
  have hf : AEStronglyMeasurable
      (fun z : (Fin n → Mom3) × Mom3 =>
        conj (m z.2) * (h : (Fin (n + 1) → Mom3) → ℂ) (consMom z.2 z.1))
      ((sectorMeasure n).prod shellMeasure) :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable hmsnd).mul hpsic
  exact hf.integral_prod_right'.const_mul
    (↑(Real.rpow ((n + 1 : ℕ) : ℝ) (1 / 2 : ℝ)))

/-- L2-membership of the annihilation coefficient on the previous sector. -/
theorem memLp_annCoe (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (h : SectorL2 (n + 1)) :
    MemLp (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) 2 (sectorMeasure n) := by
  refine ⟨aestronglyMeasurable_annCoe n m hmm h, ?_⟩
  have hbound := eLpNorm_annCoe_sq_le n m hm h
  have hfin : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
      * (eLpNorm (h : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))) ^ 2 < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp)
        (ENNReal.pow_lt_top_iff.mpr (Or.inl hmm.2)))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl (MeasureTheory.Lp.eLpNorm_lt_top h)))
  have hsq := lt_of_le_of_lt hbound hfin
  exact ((ENNReal.pow_lt_top_iff).mp hsq).resolve_right (by simp)

/-- Creation operator on sector `n`, as an element of the next sector. -/
noncomputable def creSec (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (psi : SectorL2 n) : SectorL2 (n + 1) :=
  MemLp.toLp (creCoe n m (psi : (Fin n → Mom3) → ℂ)) (memLp_creCoe n m hm hmm psi)

/-- Annihilation operator on sector `n + 1`, as an element of sector `n`. -/
noncomputable def annSec (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (h : SectorL2 (n + 1)) : SectorL2 n :=
  MemLp.toLp (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) (memLp_annCoe n m hm hmm h)

/-- L2 norm bound for creation, square form. -/
theorem norm_creSec_sq_le (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (psi : SectorL2 n) :
    ‖creSec n m hm hmm psi‖ ^ 2
      ≤ (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖psi‖ ^ 2 := by
  have hbound := eLpNorm_creCoe_sq_le n m hm psi
  have hfin : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
      * (eLpNorm (psi : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)) ^ 2 < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp)
        (ENNReal.pow_lt_top_iff.mpr (Or.inl hmm.2)))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl (MeasureTheory.Lp.eLpNorm_lt_top psi)))
  have hae : eLpNorm (creSec n m hm hmm psi : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))
      = eLpNorm (creCoe n m (psi : (Fin n → Mom3) → ℂ)) 2 (sectorMeasure (n + 1)) :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_creCoe n m hm hmm psi))
  have hN : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞).toReal = (((n : ℕ) + 1 : ℕ) : ℝ) := by
    exact ENNReal.coe_toReal _
  calc ‖creSec n m hm hmm psi‖ ^ 2
      = (eLpNorm (creSec n m hm hmm psi : (Fin (n + 1) → Mom3) → ℂ) 2
          (sectorMeasure (n + 1))).toReal ^ 2 := by
        rw [MeasureTheory.Lp.norm_def]
    _ = (eLpNorm (creCoe n m (psi : (Fin n → Mom3) → ℂ)) 2
          (sectorMeasure (n + 1))).toReal ^ 2 := by rw [hae]
    _ = (eLpNorm (creCoe n m (psi : (Fin n → Mom3) → ℂ)) 2
          (sectorMeasure (n + 1)) ^ 2).toReal := (ENNReal.toReal_pow _ 2).symm
    _ ≤ ((((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
          * (eLpNorm (psi : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)) ^ 2).toReal :=
        ENNReal.toReal_mono hfin.ne hbound
    _ = (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * (eLpNorm (psi : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)).toReal ^ 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, hN]
    _ = (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖psi‖ ^ 2 := by
        rw [← MeasureTheory.Lp.norm_def psi]

/-- L2 norm bound for annihilation, square form. -/
theorem norm_annSec_sq_le (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (h : SectorL2 (n + 1)) :
    ‖annSec n m hm hmm h‖ ^ 2
      ≤ (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖h‖ ^ 2 := by
  have hbound := eLpNorm_annCoe_sq_le n m hm h
  have hfin : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
      * (eLpNorm (h : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))) ^ 2 < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp)
        (ENNReal.pow_lt_top_iff.mpr (Or.inl hmm.2)))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl (MeasureTheory.Lp.eLpNorm_lt_top h)))
  have hae : eLpNorm (annSec n m hm hmm h : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)
      = eLpNorm (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) 2 (sectorMeasure n) :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_annCoe n m hm hmm h))
  have hN : (((n : ℕ) + 1 : ℕ) : ℝ≥0∞).toReal = (((n : ℕ) + 1 : ℕ) : ℝ) := by
    exact ENNReal.coe_toReal _
  calc ‖annSec n m hm hmm h‖ ^ 2
      = (eLpNorm (annSec n m hm hmm h : (Fin n → Mom3) → ℂ) 2 (sectorMeasure n)).toReal ^ 2 := by
        rw [MeasureTheory.Lp.norm_def]
    _ = (eLpNorm (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) 2
          (sectorMeasure n)).toReal ^ 2 := by rw [hae]
    _ = (eLpNorm (annCoe n m (h : (Fin (n + 1) → Mom3) → ℂ)) 2
          (sectorMeasure n) ^ 2).toReal := (ENNReal.toReal_pow _ 2).symm
    _ ≤ ((((n : ℕ) + 1 : ℕ) : ℝ≥0∞) * (eLpNorm m 2 shellMeasure) ^ 2
          * (eLpNorm (h : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))) ^ 2).toReal :=
        ENNReal.toReal_mono hfin.ne hbound
    _ = (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * (eLpNorm (h : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1))).toReal ^ 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, hN]
    _ = (((n : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖h‖ ^ 2 := by
        rw [← MeasureTheory.Lp.norm_def h]

end LpElements

section AeTransport

/-- The slot-0 cons identifies with the `piFinSuccAbove` symmetric equiv. -/
theorem piFinSuccAbove_symm_consMom {n : ℕ} (q : Mom3) (p : Fin n → Mom3) :
    ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm (q, p) = consMom q p := by
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero', consMom]

/-- Product-form annihilation difference integrand. -/
noncomputable def annDiff (n : ℕ) (m : Mom3 → ℂ) (g₁ g₂ : (Fin (n + 1) → Mom3) → ℂ) :
    Mom3 × (Fin n → Mom3) → ℂ :=
  fun z => conj (m z.1) * (g₁ - g₂) (consMom z.1 z.2)

/-- Annihilation coefficients agree a.e. when the sector functions agree a.e. -/
theorem annCoe_congr_ae (n : ℕ) (m : Mom3 → ℂ)
    (g₁ g₂ : (Fin (n + 1) → Mom3) → ℂ) (hg : g₁ =ᵐ[sectorMeasure (n + 1)] g₂)
    (hI₁ : ∀ p : Fin n → Mom3,
      Integrable (fun q : Mom3 => conj (m q) * g₁ (consMom q p)) shellMeasure)
    (hI₂ : ∀ p : Fin n → Mom3,
      Integrable (fun q : Mom3 => conj (m q) * g₂ (consMom q p)) shellMeasure) :
    annCoe n m g₁ =ᵐ[sectorMeasure n] annCoe n m g₂ := by
  have hD : (g₁ - g₂) =ᵐ[sectorMeasure (n + 1)] 0 := by
    filter_upwards [hg] with r hr
    simp [Pi.sub_apply, hr]
  have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => shellMeasure) (0 : Fin (n + 1))).symm
  have hd2 : (g₁ - g₂) =ᵐ[Measure.map
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure))] 0 := by
    rw [hmp.map_eq]; exact hD
  have hcore : ∀ᵐ z : Mom3 × (Fin n → Mom3)
      ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)),
      (g₁ - g₂) (consMom z.1 z.2) = 0 := by
    have hcore' : ∀ᵐ z : Mom3 × (Fin n → Mom3)
        ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)),
        (g₁ - g₂) (⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm z)
          = (0 : (Fin (n + 1) → Mom3) → ℂ) (⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm z) :=
      (MeasurableEmbedding.ae_map_iff (MeasurableEquiv.measurableEmbedding
        (MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm)).mp hd2
    filter_upwards [hcore'] with z hz
    obtain ⟨q, p⟩ := z
    rw [Pi.zero_apply] at hz
    rwa [piFinSuccAbove_symm_consMom] at hz
  have hF0 : annDiff n m g₁ g₂
      =ᵐ[shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)] 0 := by
    filter_upwards [hcore] with z hz
    simp [annDiff, hz]
  have hfe0 : (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ)
      =ᵐ[shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)]
      (fun _ : Mom3 × (Fin n → Mom3) => (0 : ℝ≥0∞)) := by
    filter_upwards [hF0] with z hz
    simp [hz]
  have hfe : AEMeasurable (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ)
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) :=
    (aemeasurable_congr hfe0).mpr (aemeasurable_const)
  have hzero : ∫⁻ z : Mom3 × (Fin n → Mom3), ‖annDiff n m g₁ g₂ z‖ₑ
      ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) = 0 := by
    rw [lintegral_congr_ae hfe0]
    exact lintegral_zero
  have hGun : AEMeasurable (fun p : Fin n → Mom3 =>
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure)
      (Measure.pi fun _ : Fin n => shellMeasure) :=
    AEMeasurable.lintegral_prod_left' (μ := shellMeasure)
      (ν := Measure.pi fun _ : Fin n => shellMeasure) hfe
  have hG : ∫⁻ p : Fin n → Mom3,
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure
      ∂(Measure.pi fun _ : Fin n => shellMeasure) = 0 := by
    rw [← lintegral_prod_symm (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ) hfe,
      hzero]
  have hGae : (fun p : Fin n → Mom3 =>
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure)
      =ᵐ[Measure.pi fun _ : Fin n => shellMeasure] 0 :=
    (lintegral_eq_zero_iff' hGun).mp hG
  filter_upwards [hGae] with p hp
  have hbound : ‖∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure‖ₑ
      ≤ ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure :=
    enorm_integral_le_lintegral_enorm _
  rw [hp] at hbound
  have hint0 : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure = 0 := by
    rw [← enorm_eq_zero]
    exact le_antisymm hbound (zero_le _)
  have hintdiff : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure
      = ∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
        - ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure := by
    have hlin := integral_sub (hI₁ p) (hI₂ p)
    have hinteq : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure
        = ∫ q : Mom3, (conj (m q) * g₁ (consMom q p) - conj (m q) * g₂ (consMom q p)) ∂shellMeasure := by
      congr 1
      funext q
      exact mul_sub (conj (m q)) (g₁ (consMom q p)) (g₂ (consMom q p))
    rw [hinteq]
    exact hlin
  have hinteq2 : ∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
      = ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure := by
    have h2 : (∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
        - ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure) = 0 := by
      rw [← hintdiff, hint0]
    exact sub_eq_zero.mp h2
  simp only [annCoe]
  rw [hinteq2]

end AeTransport

section FockCCR

/-- A measure-preserving map is quasi-measure-preserving. -/
theorem mp_qmp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μa : Measure α}
    {μb : Measure β} {f : α → β} (h : MeasurePreserving f μa μb) :
    QuasiMeasurePreserving f μa μb :=
  ⟨h.measurable, by rw [h.map_eq]⟩

/-- The slot-`i` deletion map is quasi-measure-preserving between sectors. -/
theorem qmp_del (n : ℕ) (i : Fin (n + 1)) :
    QuasiMeasurePreserving (fun p : Fin (n + 1) → Mom3 => p ∘ i.succAbove)
      (sectorMeasure (n + 1)) (sectorMeasure n) := by
  have hcomp : (Prod.snd ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) i))
      = (fun p : Fin (n + 1) → Mom3 => p ∘ i.succAbove) := by
    funext p
    rfl
  rw [← hcomp]
  exact Measure.quasiMeasurePreserving_snd.comp
    (mp_qmp (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => shellMeasure) i))

/-- Enorm is multiplicative on `ℂ`. -/
theorem enorm_mul_c (z w : ℂ) : ‖z * w‖ₑ = ‖z‖ₑ * ‖w‖ₑ := by
  rw [enorm_c, enorm_c, enorm_c, norm_mul, ENNReal.ofReal_mul (norm_nonneg z)]

/-- Hölder conjugacy of `2` with itself. -/
theorem holder_two : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- The `L2` Hölder factor of an `L2` shell function. -/
theorem holder_m_left (u : Mom3 → ℂ) (hmm : MemLp u 2 shellMeasure) :
    (∫⁻ q : Mom3, ‖u q‖ₑ ^ (2 : ℝ) ∂shellMeasure) ^ (1 / 2 : ℝ) < ∞ := by
  have hfin : eLpNorm u 2 shellMeasure ^ 2 < ∞ :=
    ENNReal.pow_lt_top_iff.mpr (Or.inl hmm.2)
  rw [← eLpNorm_sq_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

/-- The `L2` Hölder factor of the conjugate of an `L2` shell function. -/
theorem holder_conj_m_left (m : Mom3 → ℂ) (hmm : MemLp m 2 shellMeasure) :
    (∫⁻ q : Mom3, ‖conj (m q)‖ₑ ^ (2 : ℝ) ∂shellMeasure) ^ (1 / 2 : ℝ) < ∞ := by
  have hc : ∫⁻ q : Mom3, ‖conj (m q)‖ₑ ^ (2 : ℝ) ∂shellMeasure
      = ∫⁻ q : Mom3, ‖m q‖ₑ ^ (2 : ℝ) ∂shellMeasure := by
    exact lintegral_congr (fun q => by rw [RCLike.enorm_conj])
  rw [hc]
  exact holder_m_left m hmm

/-- The pointwise product of two `L2` shell functions is integrable. -/
theorem integrable_pair (m m' : Mom3 → ℂ) (hmm : MemLp m 2 shellMeasure)
    (hmm' : MemLp m' 2 shellMeasure) :
    Integrable (fun q => conj (m q) * m' q) shellMeasure := by
  refine ⟨(RCLike.continuous_conj.comp_aestronglyMeasurable hmm.1).mul hmm'.1, ?_⟩
  rw [hasFiniteIntegral_def]
  have hfa : AEMeasurable (fun q => ‖conj (m q)‖ₑ) shellMeasure :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable hmm.1).aemeasurable.enorm
  have hga : AEMeasurable (fun q => ‖m' q‖ₑ) shellMeasure := hmm'.1.aemeasurable.enorm
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq shellMeasure holder_two hfa hga
  have hL : ∫⁻ q : Mom3, ‖(fun q => conj (m q) * m' q) q‖ₑ ∂shellMeasure
      = ∫⁻ q : Mom3, (‖conj (m q)‖ₑ * ‖m' q‖ₑ) ∂shellMeasure := by
    refine lintegral_congr (fun q => ?_)
    rw [enorm_mul_c]
  rw [hL]
  exact lt_of_le_of_lt hb
    (ENNReal.mul_lt_top (holder_conj_m_left m hmm) (holder_m_left m' hmm'))

/-- A nonnegative function with finite lintegral is bounded a.e. -/
theorem lintegral_lt_top_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {H : α → ℝ≥0∞}
    (hH : AEMeasurable H μ) (hfin : ∫⁻ a, H a ∂μ < ∞) : ∀ᵐ a ∂μ, H a < ∞ :=
  MeasureTheory.ae_lt_top' hH hfin.ne

/-- For an `L2` sector function, the pointwise product with the conjugate of an `L2` shell
function is integrable on a.e. slot-0 slice. -/
theorem sliceInt_ae (n : ℕ) (m : Mom3 → ℂ) (hmm : MemLp m 2 shellMeasure)
    (f : (Fin (n + 1) → Mom3) → ℂ) (hf : MemLp f 2 (sectorMeasure (n + 1))) :
    ∀ᵐ p ∂(sectorMeasure n), Integrable (fun q => conj (m q) * f (consMom q p)) shellMeasure := by
  have hswap : Measurable (Prod.swap : Mom3 × (Fin n → Mom3) → (Fin n → Mom3) × Mom3) :=
    measurable_snd.prodMk measurable_fst
  have hcons : Measurable (fun z : Mom3 × (Fin n → Mom3) => consMom z.1 z.2) :=
    (measurable_consMomPair n).comp hswap
  have hcons' : Measurable
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm := by
    have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm
        = (fun z : Mom3 × (Fin n → Mom3) => consMom z.1 z.2) := by
      funext z
      exact piFinSuccAbove_symm_consMom z.1 z.2
    rw [hfun]
    exact hcons
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm)
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) (sectorMeasure (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => shellMeasure) 0).symm
  have hfe' : AEMeasurable f
      (Measure.map ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm
        (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure))) := by
    rw [hmp.map_eq]
    exact hf.1.aemeasurable
  have hFae : AEMeasurable
      (fun z : Mom3 × (Fin n → Mom3) => f (consMom z.1 z.2))
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) := by
    have hcomp : AEMeasurable
        (f ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm)
        (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) :=
      hfe'.comp_measurable hcons'
    have hfun : (f ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm)
        = (fun z : Mom3 × (Fin n → Mom3) => f (consMom z.1 z.2)) := by
      funext z
      exact congrArg f (piFinSuccAbove_symm_consMom z.1 z.2)
    rw [hfun] at hcomp
    exact hcomp
  have hfe : AEMeasurable
      (fun z : Mom3 × (Fin n → Mom3) => ‖f (consMom z.1 z.2)‖ₑ ^ 2)
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) :=
    hFae.enorm.pow_const 2
  have hsliceae : ∀ᵐ p ∂(sectorMeasure n),
      AEStronglyMeasurable (fun q : Mom3 => f (consMom q p)) shellMeasure :=
    hFae.aestronglyMeasurable.prodMk_right
  have hHaesm : AEMeasurable (fun p : Fin n → Mom3 =>
      ∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ 2 ∂shellMeasure) (sectorMeasure n) :=
    hfe.lintegral_prod_left' (μ := shellMeasure)
      (ν := Measure.pi fun _ : Fin n => shellMeasure)
  have hint : ∫⁻ p : Fin n → Mom3,
      (∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ 2 ∂shellMeasure) ∂(sectorMeasure n)
      = ∫⁻ r : Fin (n + 1) → Mom3, ‖f r‖ₑ ^ 2 ∂(sectorMeasure (n + 1)) := by
    rw [lintegral_split n 0 (fun r : Fin (n + 1) → Mom3 => ‖f r‖ₑ ^ 2)
      (hf.1.aemeasurable.enorm.pow_const 2)]
    exact lintegral_congr (fun p => lintegral_congr (fun q => by
      rw [show insertNth (α := fun _ => Mom3) 0 q p = consMom q p from by
        simp [Fin.insertNth_zero', consMom]]))
  have hsq : (eLpNorm f 2 (sectorMeasure (n + 1))) ^ 2
      = ∫⁻ r : Fin (n + 1) → Mom3, ‖f r‖ₑ ^ 2 ∂(sectorMeasure (n + 1)) := by
    rw [eLpNorm_sq_two]
    exact lintegral_congr_ae (Filter.Eventually.of_forall
      (fun r : Fin (n + 1) → Mom3 => ENNReal.rpow_natCast (‖f r‖ₑ) 2))
  have hfin : ∫⁻ p : Fin n → Mom3,
      (∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ 2 ∂shellMeasure) ∂(sectorMeasure n) < ∞ := by
    rw [hint, hsq.symm]
    exact ENNReal.pow_lt_top_iff.mpr (Or.inl hf.2)
  have hae := lintegral_lt_top_ae hHaesm hfin
  filter_upwards [hae, hsliceae] with p hp hpsm
  have hpfin : (∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ 2 ∂shellMeasure) < ∞ := hp
  refine ⟨(RCLike.continuous_conj.comp_aestronglyMeasurable hmm.1).mul hpsm, ?_⟩
  rw [hasFiniteIntegral_def]
  have hfa : AEMeasurable (fun q => ‖conj (m q)‖ₑ) shellMeasure :=
    (RCLike.continuous_conj.comp_aestronglyMeasurable hmm.1).aemeasurable.enorm
  have hga : AEMeasurable (fun q => ‖f (consMom q p)‖ₑ) shellMeasure :=
    hpsm.aemeasurable.enorm
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq shellMeasure holder_two hfa hga
  have hL : ∫⁻ q : Mom3, ‖(fun q => conj (m q) * f (consMom q p)) q‖ₑ ∂shellMeasure
      = ∫⁻ q : Mom3, (‖conj (m q)‖ₑ * ‖f (consMom q p)‖ₑ) ∂shellMeasure := by
    refine lintegral_congr (fun q => ?_)
    rw [enorm_mul_c]
  have h2 : (∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ (2 : ℝ) ∂shellMeasure) ^ (1 / 2 : ℝ) < ∞ := by
    have hpow : ∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ (2 : ℝ) ∂shellMeasure
        = ∫⁻ q : Mom3, ‖f (consMom q p)‖ₑ ^ 2 ∂shellMeasure :=
      lintegral_congr_ae (Filter.Eventually.of_forall
        (fun q : Mom3 => ENNReal.rpow_natCast (‖f (consMom q p)‖ₑ) 2))
    rw [hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hpfin.ne
  rw [hL]
  exact lt_of_le_of_lt hb (ENNReal.mul_lt_top (holder_conj_m_left m hmm) h2)

/-- Annihilation coefficients agree a.e. when the sector functions agree a.e.
(a.e.-slice-integrability form). -/
theorem annCoe_congr_ae' (n : ℕ) (m : Mom3 → ℂ)
    (g₁ g₂ : (Fin (n + 1) → Mom3) → ℂ) (hg : g₁ =ᵐ[sectorMeasure (n + 1)] g₂)
    (hI₁ : ∀ᵐ p ∂(sectorMeasure n),
      Integrable (fun q => conj (m q) * g₁ (consMom q p)) shellMeasure)
    (hI₂ : ∀ᵐ p ∂(sectorMeasure n),
      Integrable (fun q => conj (m q) * g₂ (consMom q p)) shellMeasure) :
    annCoe n m g₁ =ᵐ[sectorMeasure n] annCoe n m g₂ := by
  have hD : (g₁ - g₂) =ᵐ[sectorMeasure (n + 1)] 0 := by
    filter_upwards [hg] with r hr
    simp [Pi.sub_apply, hr]
  have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => shellMeasure) (0 : Fin (n + 1))).symm
  have hd2 : (g₁ - g₂) =ᵐ[Measure.map
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure))] 0 := by
    rw [hmp.map_eq]; exact hD
  have hcore : ∀ᵐ z : Mom3 × (Fin n → Mom3)
      ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)),
      (g₁ - g₂) (consMom z.1 z.2) = 0 := by
    have hcore' : ∀ᵐ z : Mom3 × (Fin n → Mom3)
        ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)),
        (g₁ - g₂) (⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm z)
          = (0 : (Fin (n + 1) → Mom3) → ℂ)
            (⇑(MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) 0).symm z) :=
      (MeasurableEmbedding.ae_map_iff (MeasurableEquiv.measurableEmbedding
        (MeasurableEquiv.piFinSuccAbove (fun _ => Mom3) (0 : Fin (n + 1))).symm)).mp hd2
    filter_upwards [hcore'] with z hz
    obtain ⟨q, p⟩ := z
    rw [Pi.zero_apply] at hz
    rwa [piFinSuccAbove_symm_consMom] at hz
  have hF0 : annDiff n m g₁ g₂
      =ᵐ[shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)] 0 := by
    filter_upwards [hcore] with z hz
    simp [annDiff, hz]
  have hfe0 : (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ)
      =ᵐ[shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)]
      (fun _ : Mom3 × (Fin n → Mom3) => (0 : ℝ≥0∞)) := by
    filter_upwards [hF0] with z hz
    simp [hz]
  have hfe : AEMeasurable (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ)
      (shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) :=
    (aemeasurable_congr hfe0).mpr (aemeasurable_const)
  have hzero : ∫⁻ z : Mom3 × (Fin n → Mom3), ‖annDiff n m g₁ g₂ z‖ₑ
      ∂(shellMeasure.prod (Measure.pi fun _ : Fin n => shellMeasure)) = 0 := by
    rw [lintegral_congr_ae hfe0]
    exact lintegral_zero
  have hGun : AEMeasurable (fun p : Fin n → Mom3 =>
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure)
      (Measure.pi fun _ : Fin n => shellMeasure) :=
    AEMeasurable.lintegral_prod_left' (μ := shellMeasure)
      (ν := Measure.pi fun _ : Fin n => shellMeasure) hfe
  have hG : ∫⁻ p : Fin n → Mom3,
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure
      ∂(Measure.pi fun _ : Fin n => shellMeasure) = 0 := by
    rw [← lintegral_prod_symm (fun z : Mom3 × (Fin n → Mom3) => ‖annDiff n m g₁ g₂ z‖ₑ) hfe,
      hzero]
  have hGae : (fun p : Fin n → Mom3 =>
      ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure)
      =ᵐ[Measure.pi fun _ : Fin n => shellMeasure] 0 :=
    (lintegral_eq_zero_iff' hGun).mp hG
  filter_upwards [hGae, hI₁, hI₂] with p hp hI₁p hI₂p
  have hbound : ‖∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure‖ₑ
      ≤ ∫⁻ q : Mom3, ‖annDiff n m g₁ g₂ (q, p)‖ₑ ∂shellMeasure :=
    enorm_integral_le_lintegral_enorm _
  rw [hp] at hbound
  have hint0 : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure = 0 := by
    rw [← enorm_eq_zero]
    exact le_antisymm hbound (zero_le _)
  have hintdiff : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure
      = ∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
        - ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure := by
    have hlin := integral_sub hI₁p hI₂p
    have hinteq : ∫ q : Mom3, annDiff n m g₁ g₂ (q, p) ∂shellMeasure
        = ∫ q : Mom3, (conj (m q) * g₁ (consMom q p) - conj (m q) * g₂ (consMom q p)) ∂shellMeasure := by
      congr 1
      funext q
      exact mul_sub (conj (m q)) (g₁ (consMom q p)) (g₂ (consMom q p))
    rw [hinteq]
    exact hlin
  have hinteq2 : ∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
      = ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure := by
    have h2 : (∫ q : Mom3, conj (m q) * g₁ (consMom q p) ∂shellMeasure
        - ∫ q : Mom3, conj (m q) * g₂ (consMom q p) ∂shellMeasure) = 0 := by
      rw [← hintdiff, hint0]
    exact sub_eq_zero.mp h2
  simp only [annCoe]
  rw [hinteq2]

/-- Creation coefficients agree a.e. when the sector functions agree a.e. -/
theorem creCoe_congr_ae (n : ℕ) (m : Mom3 → ℂ) (f₁ f₂ : (Fin n → Mom3) → ℂ)
    (hf : f₁ =ᵐ[sectorMeasure n] f₂) :
    creCoe n m f₁ =ᵐ[sectorMeasure (n + 1)] creCoe n m f₂ := by
  have hsub : (f₁ - f₂) =ᵐ[sectorMeasure n] 0 := by
    filter_upwards [hf] with r hr
    simp [Pi.sub_apply, hr]
  have hd : ∀ j : Fin (n + 1),
      ((f₁ - f₂) ∘ fun p : Fin (n + 1) → Mom3 => p ∘ j.succAbove)
        =ᵐ[sectorMeasure (n + 1)]
      ((0 : (Fin n → Mom3) → ℂ) ∘ fun p : Fin (n + 1) → Mom3 => p ∘ j.succAbove) :=
    fun j => (qmp_del n j).ae_eq hsub
  have hall : ∀ᵐ p ∂(sectorMeasure (n + 1)), ∀ j : Fin (n + 1),
      f₁ (p ∘ j.succAbove) = f₂ (p ∘ j.succAbove) := by
    filter_upwards [Filter.eventually_all.mpr (fun j => hd j)] with p hp
    intro j
    have h5 := hp j
    simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply] at h5
    exact sub_eq_zero.mp h5
  filter_upwards [hall] with p hp
  simp only [creCoe]
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => by rw [hp j])]

/-- The coercion of `creSec` is in `L2`. -/
theorem memLp_creSec_coe (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) (psi : SectorL2 n) :
    MemLp (creSec n m hm hmm psi : (Fin (n + 1) → Mom3) → ℂ) 2 (sectorMeasure (n + 1)) := by
  have h1 := memLp_creCoe n m hm hmm psi
  have hco := MemLp.coeFn_toLp (memLp_creCoe n m hm hmm psi)
  have hco' : eLpNorm (creSec n m hm hmm psi : (Fin (n + 1) → Mom3) → ℂ) 2
      (sectorMeasure (n + 1))
      = eLpNorm (creCoe n m (psi : (Fin n → Mom3) → ℂ)) 2 (sectorMeasure (n + 1)) :=
    eLpNorm_congr_ae hco
  exact ⟨h1.1.congr hco.symm, by rw [hco']; exact h1.2⟩

/-- A.e. pointwise CCR at level `n + 1` for sector functions. -/
theorem annCoe_ae_creCoe (n : ℕ) (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) (psi : SectorL2 (n + 1)) :
    annCoe (n + 1) m (creCoe (n + 1) m' (psi : (Fin (n + 1) → Mom3) → ℂ))
      =ᵐ[sectorMeasure (n + 1)]
      (fun p => pair m m' * (psi : (Fin (n + 1) → Mom3) → ℂ) p
        + creCoe n m' (annCoe n m (psi : (Fin (n + 1) → Mom3) → ℂ)) p) := by
  have h1 := integrable_pair m m' hmm hmm'
  have hg : Measurable (psi : (Fin (n + 1) → Mom3) → ℂ) :=
    (MeasureTheory.Lp.stronglyMeasurable psi).measurable
  have hslices : ∀ i : Fin (n + 1), ∀ᵐ p ∂(sectorMeasure (n + 1)),
      Integrable (fun q => conj (m q)
        * (psi : (Fin (n + 1) → Mom3) → ℂ) (consMom q (p ∘ i.succAbove))) shellMeasure :=
    fun i => (qmp_del n i).ae (sliceInt_ae n m hmm _ (MeasureTheory.Lp.memLp psi))
  have hgood := Filter.eventually_all.mpr hslices
  filter_upwards [hgood] with p hp
  exact annCoe_creCoe_at n m m' _ hm hm' hg h1 p hp

/-- Fock-space CCR: `[a(m), a†(m')] psi = pair m m' • psi` on sector `n + 1`. -/
theorem fockCCR (n : ℕ) (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) (psi : SectorL2 (n + 1)) :
    annSec (n + 1) m hm hmm (creSec (n + 1) m' hm' hmm' psi)
      = creSec n m' hm' hmm' (annSec n m hm hmm psi) + (pair m m') • psi := by
  have hL : ((annSec (n + 1) m hm hmm (creSec (n + 1) m' hm' hmm' psi) :
        (Fin (n + 1) → Mom3) → ℂ))
      =ᵐ[sectorMeasure (n + 1)]
      annCoe (n + 1) m (creCoe (n + 1) m' (psi : (Fin (n + 1) → Mom3) → ℂ)) := by
    have hcoe := MemLp.coeFn_toLp (memLp_annCoe (n + 1) m hm hmm (creSec (n + 1) m' hm' hmm' psi))
    exact hcoe.trans (annCoe_congr_ae' (n + 1) m _ _
      (MemLp.coeFn_toLp (memLp_creCoe (n + 1) m' hm' hmm' psi))
      (sliceInt_ae (n + 1) m hmm _ (memLp_creSec_coe (n + 1) m' hm' hmm' psi))
      (sliceInt_ae (n + 1) m hmm _ (memLp_creCoe (n + 1) m' hm' hmm' psi)))
  have hT2 : creCoe n m' (annCoe n m (psi : (Fin (n + 1) → Mom3) → ℂ))
      =ᵐ[sectorMeasure (n + 1)]
      creCoe n m' ((annSec n m hm hmm psi : (Fin n → Mom3) → ℂ)) :=
    creCoe_congr_ae n m' _ _ (MemLp.coeFn_toLp (memLp_annCoe n m hm hmm psi)).symm
  have hC23 : (fun p => pair m m' * (psi : (Fin (n + 1) → Mom3) → ℂ) p
        + creCoe n m' (annCoe n m (psi : (Fin (n + 1) → Mom3) → ℂ)) p)
      =ᵐ[sectorMeasure (n + 1)]
      (fun p => pair m m' * (psi : (Fin (n + 1) → Mom3) → ℂ) p
        + creCoe n m' ((annSec n m hm hmm psi : (Fin n → Mom3) → ℂ)) p) := by
    filter_upwards [hT2] with p hp
    rw [hp]
  have hR : ((creSec n m' hm' hmm' (annSec n m hm hmm psi) + (pair m m') • psi :
        SectorL2 (n + 1)) : (Fin (n + 1) → Mom3) → ℂ)
      =ᵐ[sectorMeasure (n + 1)]
      (fun p => pair m m' * (psi : (Fin (n + 1) → Mom3) → ℂ) p
        + creCoe n m' ((annSec n m hm hmm psi : (Fin n → Mom3) → ℂ)) p) := by
    have hadd := Lp.coeFn_add (creSec n m' hm' hmm' (annSec n m hm hmm psi))
      ((pair m m') • psi)
    have hsmul := Lp.coeFn_smul (pair m m') psi
    have hcoe := MemLp.coeFn_toLp (memLp_creCoe n m' hm' hmm' (annSec n m hm hmm psi))
    filter_upwards [hadd, hsmul, hcoe] with p hp1 hp2 hp3
    have hp3' : (creSec n m' hm' hmm' (annSec n m hm hmm psi) :
        (Fin (n + 1) → Mom3) → ℂ) p
        = creCoe n m' ((annSec n m hm hmm psi : (Fin n → Mom3) → ℂ)) p := hp3
    rw [hp1, Pi.add_apply, hp2, hp3']
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact
    Lp.ext ((hL.trans (annCoe_ae_creCoe n m m' hm hm' hmm hmm' psi)).trans (hC23.trans hR.symm))

end FockCCR

end Judge.FockCCR
