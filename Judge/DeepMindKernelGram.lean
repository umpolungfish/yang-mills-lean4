module

/-
Copyright (c) 2025. All rights reserved.
-/
import Mathlib

/-!
# The kernel Gram layer: momentum representation of the reflected two-point form

This module lands the 1D integral toolkit (Jacobian change-of-variables on
`(0, oo)`, the ENNReal/Real bridge, Gamma-side moment integrals,
Cauchy-Schloemilch, heat subordination) and the Kallen-Lehmann spectral chain
built on it, culminating in the reflected Gram positivity core:

* `kernel_momentum`     : the Euclidean propagator as the spectral `mu`-integral
* `kernel_gram`         : the reflected time-Gram form of the kernel equals the
                          momentum-side total square of the coherent amplitude
* `kernel_gram_nonneg`  : that total square is nonnegative

The reflected Gram matrix of the massless kernel `((t i + t j)^2 + |r i - r j|^2)^(-d)`
for strictly positive times `t` is therefore positive semidefinite: this is the
kernel-level core that the OS reflection-positivity clause stands on.
-/

namespace DMYangMills

open Real MeasureTheory Measure Filter Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### Change-of-variables wrappers (Jacobian route) -/

/-- Generic wrapper for the 1D Jacobian substitution theorem. -/
private theorem cov_lintegral {f : ℝ → ℝ} {f' : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {s t : Set ℝ}
    (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt (fun y : ℝ => f y) (ContinuousLinearMap.toSpanSingleton ℝ (f' x)) s x)
    (hf : InjOn f s) (himg : f '' s = t) :
    ∫⁻ y in t, g y ∂volume = ∫⁻ x in s, ENNReal.ofReal |f' x| * g (f x) ∂volume := by
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hf]
  simp only [ContinuousLinearMap.det_toSpanSingleton]

/-- Linear substitution `y = c * x` on `Ioi 0`. -/
private theorem cov_lin {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} :
    ∫⁻ y in Ioi (0:ℝ), g y ∂volume
      = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal c * g (c * x) ∂volume := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasFDerivWithinAt (fun y : ℝ => c * y)
      (ContinuousLinearMap.toSpanSingleton ℝ c) (Ioi (0:ℝ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      have h2 := (hasDerivAt_id x).const_mul c
      rwa [mul_one] at h2
    exact h1.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun x : ℝ => c * x) (Ioi (0:ℝ)) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hc.ne' hxy
  have himg' : (fun x : ℝ => c * x) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos hc hx
    · intro hy
      exact ⟨y / c, mem_Ioi.mpr (div_pos hy hc), by field_simp⟩
  have hmain := cov_lintegral (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (g := g) hd hinj himg'
  rw [hmain, abs_of_pos hc]

/-- Square substitution `y = s * x ^ 2` on `Ioi 0`. -/
private theorem cov_square {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ≥0∞} :
    ∫⁻ y in Ioi (0:ℝ), g y ∂volume
      = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (2 * s * x) * g (s * x ^ 2) ∂volume := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasFDerivWithinAt (fun y : ℝ => s * y ^ 2)
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s * x)) (Ioi (0:ℝ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => s * y ^ 2) (s * (2 * x)) x := by
      have h2 : HasDerivAt (fun y : ℝ => s * y ^ 2) (s * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul s
      rwa [pow_one] at h2
    rw [show s * (2 * x) = 2 * s * x from by ring] at h1
    exact h1.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun x : ℝ => s * x ^ 2) (Ioi (0:ℝ)) := by
    intro x hx y hy hxy
    have h2 : x ^ 2 = y ^ 2 := mul_left_cancel₀ hs.ne' hxy
    have h3 : (x - y) * (x + y) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exfalso
      have hx0 : (0:ℝ) < x := hx
      have hy0 : (0:ℝ) < y := hy
      linarith
  have himg' : (fun x : ℝ => s * x ^ 2) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos hs (sq_pos_of_pos hx)
    · intro hy
      refine ⟨sqrt (y / s), mem_Ioi.mpr (sqrt_pos.mpr (div_pos hy hs)), ?_⟩
      show s * (sqrt (y / s)) ^ 2 = y
      rw [sq_sqrt (div_nonneg hy.le hs.le)]
      field_simp
  have hmain := cov_lintegral (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (g := g) hd hinj himg'
  rw [hmain]
  refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
  rw [abs_of_pos (mul_pos (by positivity : (0:ℝ) < 2 * s) (mem_Ioi.mp hx))]

/-- Scaled inversion substitution `y = b / x` on `Ioi 0`. -/
private theorem cov_inversion_scaled {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ≥0∞} :
    ∫⁻ y in Ioi (0:ℝ), g y ∂volume
      = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (b / x ^ 2) * g (b / x) ∂volume := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasFDerivWithinAt (fun y : ℝ => b / y)
      (ContinuousLinearMap.toSpanSingleton ℝ (b * -(x ^ 2)⁻¹)) (Ioi (0:ℝ)) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have h1 : HasDerivAt (fun y : ℝ => b / y) (b * -(x ^ 2)⁻¹) x := by
      have h2 : HasDerivAt (fun y : ℝ => b * y⁻¹) (b * -(x ^ 2)⁻¹) x :=
        (hasDerivAt_inv (ne_of_gt hx0)).const_mul b
      have h3 : (fun y : ℝ => b / y) = (fun y : ℝ => b * y⁻¹) := by
        funext y
        rw [div_eq_mul_inv]
      rw [h3]
      exact h2
    exact h1.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun x : ℝ => b / x) (Ioi (0:ℝ)) := by
    intro x hx y hy hxy
    simp only [div_eq_mul_inv] at hxy
    exact inv_injective (mul_left_cancel₀ hb.ne' hxy)
  have himg' : (fun x : ℝ => b / x) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hb hx
    · intro hy
      exact ⟨b / y, mem_Ioi.mpr (div_pos hb hy), by field_simp⟩
  have hmain := cov_lintegral (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (g := g) hd hinj himg'
  rw [hmain]
  refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos hb, abs_of_nonneg (sq_nonneg x), inv_eq_one_div,
    mul_one_div]

/-- Cauchy-Schloemilch substitution `w = t - t^{-1}`, mapping `Ioi 0` onto `univ`. -/
theorem cov_diff_inv {g : ℝ → ℝ≥0∞} :
    ∫⁻ w, g w ∂volume
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (1 + (t ^ 2)⁻¹) * g (t - (t : ℝ)⁻¹) ∂volume := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasFDerivWithinAt (fun y : ℝ => y - y⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (1 + (t ^ 2)⁻¹)) (Ioi (0:ℝ)) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => y - y⁻¹) ((1:ℝ) - (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_id t).sub (hasDerivAt_inv (ne_of_gt (mem_Ioi.mp ht)))
    rw [sub_neg_eq_add] at h1
    exact h1.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t - (t : ℝ)⁻¹) (Ioi (0:ℝ)) := by
    intro t ht u hu htu
    have ht0 : (0:ℝ) < t := ht
    have hu0 : (0:ℝ) < u := hu
    have h1 : (t - u) * (1 + (t * u)⁻¹) = (t - t⁻¹) - (u - u⁻¹) := by
      field_simp
      ring
    have htu' : t - t⁻¹ = u - u⁻¹ := htu
    have h2 : (t - u) * (1 + (t * u)⁻¹) = 0 := by
      rw [h1, htu']
      exact sub_self (u - u⁻¹)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exfalso
      have hpos : (0:ℝ) < 1 + (t * u)⁻¹ := by
        have h4 : (0:ℝ) < (t * u)⁻¹ := inv_pos.mpr (mul_pos ht0 hu0)
        linarith
      linarith
  have himg : (fun t : ℝ => t - (t : ℝ)⁻¹) '' Ioi (0:ℝ) = univ := by
    ext w
    constructor
    · intro _
      trivial
    · intro _
      by_cases h : w = 0
      · refine ⟨1, mem_Ioi.mpr one_pos, ?_⟩
        rw [h]
        norm_num
      · have hwnz : w ≠ 0 := h
        have hqpos : (0:ℝ) < sqrt (w ^ 2 + 4) := sqrt_pos.mpr (by positivity)
        have hq2 : (sqrt (w ^ 2 + 4)) ^ 2 = w ^ 2 + 4 := sq_sqrt (by positivity)
        have hqw : |w| < sqrt (w ^ 2 + 4) := by
          have h1 : w ^ 2 < (sqrt (w ^ 2 + 4)) ^ 2 := by
            rw [hq2]
            linarith
          have h2 : |w| < |sqrt (w ^ 2 + 4)| := sq_lt_sq.mp h1
          rw [abs_of_pos hqpos] at h2
          exact h2
        have hqw' := abs_lt.mp hqw
        refine ⟨(w + sqrt (w ^ 2 + 4)) / 2, mem_Ioi.mpr (by linarith), ?_⟩
        have h10 : (sqrt (w ^ 2 + 4) - w) * (w + sqrt (w ^ 2 + 4)) = (w ^ 2 + 4) - w ^ 2 := by
          have h11 : (sqrt (w ^ 2 + 4) - w) * (w + sqrt (w ^ 2 + 4))
              = (sqrt (w ^ 2 + 4)) ^ 2 - w ^ 2 := by
            ring
          rw [h11, hq2]
        have h9 : 2 / (w + sqrt (w ^ 2 + 4)) = (sqrt (w ^ 2 + 4) - w) / 2 := by
          rw [div_eq_div_iff (by linarith) two_ne_zero, h10]
          ring
        have h6 : ((w + sqrt (w ^ 2 + 4)) / 2)⁻¹ = 2 / (w + sqrt (w ^ 2 + 4)) := by
          field_simp
        have h7 : (w + sqrt (w ^ 2 + 4)) / 2 - w = (sqrt (w ^ 2 + 4) - w) / 2 := by
          field_simp
          ring
        have htmul : ((w + sqrt (w ^ 2 + 4)) / 2)⁻¹ = (w + sqrt (w ^ 2 + 4)) / 2 - w := by
          rw [h6, h7, h9]
        show (w + sqrt (w ^ 2 + 4)) / 2 - ((w + sqrt (w ^ 2 + 4)) / 2)⁻¹ = w
        rw [htmul]
        ring
  have hL1 := cov_lintegral (f := fun t : ℝ => t - (t : ℝ)⁻¹) (f' := fun t : ℝ => 1 + (t ^ 2)⁻¹)
    (g := fun w => g w) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hd hinj himg
  rw [Measure.restrict_univ] at hL1
  simp only [] at hL1
  have hL3 : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal |1 + (t ^ 2)⁻¹| * g (t - (t : ℝ)⁻¹)
      = ENNReal.ofReal (1 + (t ^ 2)⁻¹) * g (t - (t : ℝ)⁻¹) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    rw [abs_of_pos (by
      have hp : (0:ℝ) < (t ^ 2)⁻¹ := inv_pos.mpr (pow_pos (by linarith [mem_Ioi.mp ht]) 2)
      linarith)]
  rw [setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hL3] at hL1
  exact hL1

/-! ### ENNReal / Real bridges -/

/-- Bridge: ENNReal-lintegral of `ofReal f` equals `ofReal` of the Bochner integral. -/
private theorem lintegral_ofReal_eq_integral {f : ℝ → ℝ} (μ : Measure ℝ)
    (hpos : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hY := MeasureTheory.integral_eq_lintegral_of_nonneg_ae hpos hf.left
  have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun x => ?_) hf.right
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))
  rw [hY, ENNReal.ofReal_toReal (ne_of_lt hfin)]

/-- Bridge over `Ioi 0`. -/
private theorem lintegral_ofReal_eq_integral_Ioi {f : ℝ → ℝ}
    (hpos : ∀ x ∈ Ioi (0:ℝ), 0 ≤ f x) (hf : IntegrableOn f (Ioi (0:ℝ)) volume) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) ∂volume
      = ENNReal.ofReal (∫ x in Ioi (0:ℝ), f x ∂volume) := by
  show ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) ∂volume
      = ENNReal.ofReal (∫ x, f x ∂(volume.restrict (Ioi (0:ℝ))))
  have hposAE : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    ((MeasureTheory.ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))).mono fun x hx => hpos x hx)
  have hY := MeasureTheory.integral_eq_lintegral_of_nonneg_ae hposAE hf.left
  have hfin : (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) ∂volume) < ⊤ := by
    refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun x => ?_) hf.right
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))
  rw [hY, ENNReal.ofReal_toReal (ne_of_lt hfin)]

/-- Set-lintegral of a sum of integrands, one summand a.e.-measurable. -/
private theorem lintegral_add_set {f1 f2 : ℝ → ℝ≥0∞} {s : Set ℝ}
    (h2 : AEMeasurable f2 (volume.restrict s)) :
    ∫⁻ x in s, (f1 x + f2 x) ∂volume
      = (∫⁻ x in s, f1 x ∂volume) + (∫⁻ x in s, f2 x ∂volume) :=
  MeasureTheory.lintegral_add_right' f1 h2

/-- Constant out of a set-lintegral. -/
private theorem lintegral_const_mul_set (c : ℝ≥0∞) (hc : c ≠ ∞) {h : ℝ → ℝ≥0∞} {s : Set ℝ} :
    ∫⁻ x in s, c * h x ∂volume = c * ∫⁻ x in s, h x ∂volume :=
  MeasureTheory.lintegral_const_mul' c h hc

/-! ### Gamma-side moment integrals -/

/-- `int_0^oo x^k e^{-x} dx = k!`. -/
theorem pow_exp_Ioi_integral (k : ℕ) :
    ∫ x in Ioi (0:ℝ), x ^ (k:ℕ) * rexp (-x) ∂volume = (k.factorial : ℝ) := by
  have hG : Real.Gamma ((k : ℝ) + 1)
      = ∫ x in Ioi (0:ℝ), rexp (-x) * x ^ ((k : ℝ) + 1 - 1) ∂volume :=
    Real.Gamma_eq_integral (by positivity)
  have hF : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  rw [← hF, hG]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  rw [h1]
  simp only [Real.rpow_natCast]
  ring

/-- ENNReal version of `pow_exp_Ioi_integral`. -/
private theorem pow_exp_lintegral_Ioi (k : ℕ) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ (k:ℕ) * rexp (-y)) ∂volume
      = ENNReal.ofReal (k.factorial) := by
  have hconv : IntegrableOn (fun x : ℝ => x ^ (k:ℕ) * rexp (-x)) (Ioi (0:ℝ)) volume := by
    have h0 := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    have h3 : (fun x : ℝ => rexp (-x) * x ^ ((k : ℝ) + 1 - 1))
        = fun x : ℝ => rexp (-x) * x ^ (k:ℕ) := by
      funext x
      have h4 : ((k : ℝ) + 1 - 1) = ((k : ℕ) : ℝ) := by ring
      rw [h4, Real.rpow_natCast]
    have h5 : (fun x : ℝ => rexp (-x) * x ^ (k:ℕ)) = fun x : ℝ => x ^ (k:ℕ) * rexp (-x) := by
      funext x
      ring
    rw [h3, h5] at h0
    exact h0
  rw [lintegral_ofReal_eq_integral_Ioi
    (fun x hx => mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le k) (le_of_lt (exp_pos _))) hconv,
    pow_exp_Ioi_integral k]

/-- ℝ-pow version of `pow_exp_lintegral_Ioi`. -/
private theorem pow_exp_rpow_lintegral (k : ℕ) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ (k:ℝ) * rexp (-y)) ∂volume
      = ENNReal.ofReal (k.factorial) := by
  rw [setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
    (fun x _ => by rw [Real.rpow_natCast]), pow_exp_lintegral_Ioi k]

/-- Gaussian moment: `int_0^oo x^(2m+1) e^{-s x^2} dx = m! / (2 s^(m+1))` (ENNReal form). -/
theorem quad_moment_lintegral (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(s * x ^ 2))) ∂volume
      = ENNReal.ofReal ((m.factorial : ℝ) / (2 * s ^ ((m:ℝ) + 1))) := by
  have hpowgen : ∀ x : ℝ, 0 < x → (s * x ^ 2) ^ (m:ℝ) = s ^ (m:ℝ) * x ^ ((2 * m : ℕ) : ℝ) := by
    intro x hx0
    rw [Real.mul_rpow hs.le (sq_nonneg x), ← Real.rpow_two,
      ← Real.rpow_mul hx0.le 2 (m:ℝ)]
    congr 1
    norm_cast
  have hx2gen : ∀ x : ℝ, 0 < x → x * x ^ ((2 * m : ℕ) : ℝ) = x ^ ((2 * m + 1 : ℕ) : ℝ) := by
    intro x hx0
    rw [mul_comm x (x ^ ((2 * m : ℕ) : ℝ)),
      (Real.rpow_add_one (ne_of_gt hx0) ((2 * m : ℕ) : ℝ)).symm,
      show ((2 * m : ℕ) : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) from by norm_cast]
  have hstep : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(s * x ^ 2))) ∂volume
      = ENNReal.ofReal ((1 / 2) * s ^ (-((m:ℝ) + 1)))
        * ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ (m:ℝ) * rexp (-y)) ∂volume := by
    have h1 := cov_square (s := s) hs (g := fun y : ℝ => ENNReal.ofReal (y ^ (m:ℝ) * rexp (-y)))
    rw [h1, ← lintegral_const_mul_set (ENNReal.ofReal ((1 / 2) * s ^ (-((m:ℝ) + 1))))
      ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hid : (1 / 2) * s ^ (-((m:ℝ) + 1)) * ((2 * s * x) * ((s * x ^ 2) ^ (m:ℝ) * rexp (-(s * x ^ 2))))
        = x ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(s * x ^ 2)) := by
      rw [hpowgen x hx0,
        show (1 / 2) * s ^ (-((m:ℝ) + 1)) * ((2 * s * x) * (s ^ (m:ℝ) * x ^ ((2 * m : ℕ) : ℝ) * rexp (-(s * x ^ 2))))
          = ((2:ℝ) * (1 / 2)) * (s * s ^ (-((m:ℝ) + 1)) * s ^ (m:ℝ))
            * (x * x ^ ((2 * m : ℕ) : ℝ)) * rexp (-(s * x ^ 2)) from by ring,
        show ((2:ℝ) * (1 / 2)) = 1 from by norm_num, one_mul]
      have hs1 : s * s ^ (-((m:ℝ) + 1)) * s ^ (m:ℝ) = 1 := by
        rw [mul_assoc, ← Real.rpow_add hs,
          show ((-((m:ℝ) + 1)) + (m:ℝ)) = -(1:ℝ) from by ring,
          Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hs)]
      rw [hs1, one_mul, hx2gen x hx0]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.le) hx0.le),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (Real.rpow_nonneg hs.le _)),
      hid]
  rw [hstep, pow_exp_rpow_lintegral m,
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (Real.rpow_nonneg hs.le _))]
  congr 1
  have hsinv' : s ^ (-((m:ℝ) + 1)) = (s ^ ((m:ℝ) + 1))⁻¹ := Real.rpow_neg hs.le ((m:ℝ) + 1)
  rw [hsinv']
  field_simp [show s ^ ((m:ℝ) + 1) ≠ 0 from ne_of_gt (Real.rpow_pos_of_pos hs ((m:ℝ) + 1))]

/-- Reciprocal-power moment: `int_0^oo x^(-(n+1)) e^{-a/(4x)} dx = 4^n (n-1)! / a^n` for `n >= 1`. -/
theorem recip_pow_lintegral (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ (-(n + 1 : ℝ)) * rexp (-(a / (4 * x)))) ∂volume
      = ENNReal.ofReal (4 ^ n * ((n - 1).factorial : ℝ) / a ^ n) := by
  have e2 : ∀ x : ℝ, 0 < x → x ^ (n + 1) = x ^ ((n - 1 : ℕ) : ℝ) * x ^ 2 := by
    intro x hx0
    have hw : (n - 1 : ℕ) + 2 = n + 1 := by omega
    rw [← hw, pow_add, ← Real.rpow_natCast]
  have hstep : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ (-(n + 1 : ℝ)) * rexp (-(a / (4 * x)))) ∂volume
      = ENNReal.ofReal (4 ^ n / a ^ n)
        * ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ ((n - 1 : ℕ) : ℝ) * rexp (-y)) ∂volume := by
    have h1 := cov_inversion_scaled (b := a / 4) (div_pos ha (by norm_num : (0:ℝ) < 4))
      (g := fun y : ℝ => ENNReal.ofReal (y ^ (-(n + 1 : ℝ)) * rexp (-(a / (4 * y)))))
    rw [h1]
    rw [← lintegral_const_mul_set (ENNReal.ofReal (4 ^ n / a ^ n)) ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hexp2 : a / (4 * ((a / 4) / x)) = x := by field_simp
    have hexp4 : ((a / 4) / x) ^ (-(n + 1 : ℝ)) = 4 ^ (n + 1) * x ^ (n + 1) / a ^ (n + 1) := by
      have hn1 : ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ)) := by norm_cast
      rw [hn1, Real.rpow_neg (div_nonneg (div_nonneg ha.le (by norm_num)) hx0.le),
        Real.div_rpow (div_nonneg ha.le (by norm_num)) hx0.le,
        Real.div_rpow ha.le (by norm_num : (0:ℝ) ≤ 4)]
      simp only [Real.rpow_natCast]
      field_simp
    rw [hexp2, hexp4,
      ← ENNReal.ofReal_mul (div_nonneg (div_nonneg ha.le (by norm_num)) (sq_nonneg x)),
      show (a / 4 / x ^ 2) * ((4 ^ (n + 1) * x ^ (n + 1) / a ^ (n + 1)) * rexp (-x))
        = (4 ^ n / a ^ n) * (x ^ ((n - 1 : ℕ) : ℝ) * rexp (-x)) from by
        rw [pow_succ (4:ℝ) n, e2 x hx0, pow_succ (a:ℝ) n]
        field_simp,
      ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) (pow_nonneg ha.le n))]
  rw [hstep, pow_exp_rpow_lintegral (n - 1),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n) (pow_nonneg ha.le n))]
  congr 1
  field_simp [show (a:ℝ) ^ n ≠ 0 from ne_of_gt (pow_pos ha n)]

/-! ### Gaussian and Cauchy-Schloemilch -/

/-- ENNReal Gaussian integral over the whole line. -/
private theorem lintegral_exp_neg_sq (a : ℝ) (ha : 0 < a) :
    ∫⁻ w, ENNReal.ofReal (rexp (-(a * w ^ (2:ℝ)))) ∂volume = ENNReal.ofReal (sqrt (π / a)) := by
  have h1 : (fun x : ℝ => rexp (-(a * x ^ (2:ℝ)))) = (fun x : ℝ => rexp (-a * x ^ 2)) := by
    funext x
    rw [Real.rpow_two, ← neg_mul]
  have hfi : Integrable (fun x : ℝ => rexp (-(a * x ^ (2:ℝ)))) volume := by
    rw [h1]
    exact integrable_exp_neg_mul_sq ha
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi
    (Filter.Eventually.of_forall fun x => Real.exp_nonneg (-(a * x ^ (2:ℝ)))), h1,
    integral_gaussian a]

/-- Cauchy-Schloemilch core (ENNReal form):
`int_0^oo e^{-a (x^2 + x^-2)} dx = e^{-2a} sqrt(pi/a) / 2`. -/
theorem cs_core_lintegral (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))) ∂volume
      = ENNReal.ofReal (rexp (-(2 * a)) * sqrt (π / a) / 2) := by
  set F := ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))) ∂volume with hF
  set F' := ∫⁻ x in Ioi (0:ℝ),
    ENNReal.ofReal (x ^ (-(2:ℝ)) * rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))) ∂volume with hF'
  have hFA : F' = F := by
    have h1 := cov_inversion_scaled (b := 1) one_pos
      (g := fun y : ℝ => ENNReal.ofReal (y ^ (-(2:ℝ)) * rexp (-(a * (y ^ 2 + y ^ (-(2:ℝ)))))))
    rw [hF', hF, h1]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hr1 : (1 / x) ^ 2 = x ^ (-(2:ℝ)) := by
      rw [(inv_eq_one_div x).symm, inv_pow, Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
    have hr2 : (1 / x) ^ (-(2:ℝ)) = x ^ 2 := by
      rw [Real.rpow_neg (div_nonneg zero_le_one hx0.le) (2:ℝ), Real.rpow_two, hr1,
        Real.rpow_neg hx0.le (2:ℝ), inv_inv, Real.rpow_two]
    rw [hr1, hr2,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one (sq_nonneg x)),
      ← mul_assoc ((1:ℝ) / x ^ 2) (x ^ 2) (rexp (-(a * (x ^ (-(2:ℝ)) + x ^ 2)))),
      show (1:ℝ) / x ^ 2 * x ^ 2 = 1 from by field_simp,
      one_mul,
      show a * (x ^ (-(2:ℝ)) + x ^ 2) = a * (x ^ 2 + x ^ (-(2:ℝ))) from by ring]
  have hhalf : ENNReal.ofReal ((1 / 2:ℝ)) * F + ENNReal.ofReal ((1 / 2:ℝ)) * F = F := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show ENNReal.ofReal ((1 / 2:ℝ) + (1 / 2:ℝ)) = 1 from by
        rw [show ((1 / 2:ℝ) + (1 / 2:ℝ)) = 1 from by norm_num, ENNReal.ofReal_one],
      one_mul]
  have hF2 : F = ENNReal.ofReal ((1 / 2:ℝ)) * (F + F') := by
    rw [hFA, mul_add, hhalf]
  have hsplit : F + F'
      = ∫⁻ x in Ioi (0:ℝ),
        ENNReal.ofReal ((1 + x ^ (-(2:ℝ))) * rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))) ∂volume := by
    have hb : Measurable fun x : ℝ =>
        ENNReal.ofReal ((x ^ 2)⁻¹ * rexp (-(a * (x ^ 2 + (x ^ 2)⁻¹)))) :=
      Measurable.ennreal_ofReal
        (Measurable.mul (Measurable.inv (Measurable.pow_const measurable_id 2))
          (Measurable.exp (Measurable.neg (Measurable.const_mul
            (Measurable.add (Measurable.pow_const measurable_id 2)
              (Measurable.inv (Measurable.pow_const measurable_id 2))) a))))
    have h2m : AEMeasurable
        (fun x : ℝ => ENNReal.ofReal (x ^ (-(2:ℝ)) * rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))))
        (volume.restrict (Ioi (0:ℝ))) :=
      (aemeasurable_congr ((ae_restrict_mem
        (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))).mono fun x hx => by
          have hx0 : (0:ℝ) < x := mem_Ioi.mp hx
          have hpow : x ^ (-(2:ℝ)) = (x ^ 2)⁻¹ := by
            rw [Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
          simp only [hpow])).mpr hb.aemeasurable
    rw [hF', hF, ← lintegral_add_set h2m]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hpow : x ^ (-(2:ℝ)) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
    rw [← ENNReal.ofReal_add (le_of_lt (exp_pos _))
      (by rw [hpow]; exact mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (le_of_lt (exp_pos _)))]
    congr 1
    ring
  have hstep3 : F + F'
      = ENNReal.ofReal (rexp (-(2 * a))) * ∫⁻ x in Ioi (0:ℝ),
        ENNReal.ofReal ((1 + x ^ (-(2:ℝ))) * rexp (-(a * (x - x⁻¹) ^ (2:ℝ)))) ∂volume := by
    rw [hsplit, ← lintegral_const_mul_set (ENNReal.ofReal (rexp (-(2 * a)))) ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hcs : x ^ 2 + x ^ (-(2:ℝ)) = (x - x⁻¹) ^ (2:ℝ) + 2 := by
      have hpow : x ^ (-(2:ℝ)) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
      rw [Real.rpow_two, hpow]
      have h2 : (x - x⁻¹) ^ 2 = x ^ 2 - 2 + (x ^ 2)⁻¹ := by
        have hxa : x ≠ 0 := ne_of_gt hx0
        rw [pow_two, sub_mul, mul_sub, mul_sub, mul_inv_cancel₀ hxa, inv_mul_cancel₀ hxa,
          ← mul_inv, ← pow_two]
        ring
      rw [h2]
      ring
    have hB : (0:ℝ) ≤ 1 + x ^ (-(2:ℝ)) := by linarith [Real.rpow_nonneg hx0.le (-(2:ℝ))]
    have hCeq : rexp (-(a * (x ^ 2 + x ^ (-(2:ℝ)))))
        = rexp (-(2 * a)) * rexp (-(a * ((x - x⁻¹) ^ (2:ℝ)))) := by
      rw [← exp_add, ← neg_add,
        show a * (x ^ 2 + x ^ (-(2:ℝ))) = 2 * a + a * ((x - x⁻¹) ^ (2:ℝ)) from by
          rw [hcs]; ring]
    rw [hCeq, ← ENNReal.ofReal_mul (le_of_lt (exp_pos _)),
      ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hB (mul_nonneg (le_of_lt (exp_pos _))
        (le_of_lt (exp_pos _))))
        (mul_nonneg (le_of_lt (exp_pos _)) (mul_nonneg hB (le_of_lt (exp_pos _))))]
    ring
  have hstep5 : ∫⁻ x in Ioi (0:ℝ),
      ENNReal.ofReal ((1 + x ^ (-(2:ℝ))) * rexp (-(a * (x - x⁻¹) ^ (2:ℝ)))) ∂volume
      = ∫⁻ w, ENNReal.ofReal (rexp (-(a * w ^ (2:ℝ)))) ∂volume := by
    rw [cov_diff_inv (g := fun w => ENNReal.ofReal (rexp (-(a * w ^ (2:ℝ)))))]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have h1 : x ^ (-(2:ℝ)) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
    have hpos : (0:ℝ) ≤ (x ^ 2)⁻¹ := by rw [← h1]; exact Real.rpow_nonneg hx0.le (-(2:ℝ))
    rw [h1, ← ENNReal.ofReal_mul (add_nonneg zero_le_one hpos)]
  have hkey : F + F' = ENNReal.ofReal (rexp (-(2 * a))) * ENNReal.ofReal (sqrt (π / a)) := by
    rw [hstep3, hstep5, lintegral_exp_neg_sq a ha]
  rw [hF2, hkey]
  have hv : ENNReal.ofReal ((1 / 2:ℝ)) * (ENNReal.ofReal (rexp (-(2 * a))) * ENNReal.ofReal (sqrt (π / a)))
      = ENNReal.ofReal (rexp (-(2 * a)) * sqrt (π / a) / 2) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (exp_pos _)),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2),
      show (1 / 2:ℝ) * (rexp (-(2 * a)) * sqrt (π / a))
        = rexp (-(2 * a)) * sqrt (π / a) / 2 from by ring]
  rw [hv]

/-- Cauchy-Schloemilch with shift (ENNReal form):
`int_0^oo e^{-a (x^2 + b^2 x^-2)} dx = e^{-2ab} sqrt(pi/a) / 2`. -/
theorem cs_lintegral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (rexp (-(a * (x ^ 2 + b ^ 2 * x ^ (-(2:ℝ)))))) ∂volume
      = ENNReal.ofReal (rexp (-(2 * a * b)) * sqrt (π / a) / 2) := by
  have hpoint : ∀ t : ℝ, 0 < t → ENNReal.ofReal (sqrt b) * ENNReal.ofReal
      (rexp (-(a * ((sqrt b * t) ^ 2 + b ^ 2 * (sqrt b * t) ^ (-(2:ℝ))))))
      = ENNReal.ofReal (sqrt b) * ENNReal.ofReal (rexp (-(a * b * (t ^ 2 + t ^ (-(2:ℝ)))))) := by
    intro t ht0
    have hsq : (sqrt b * t) ^ 2 = b * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb.le]
    have htp : (sqrt b * t) ^ (-(2:ℝ)) = t ^ (-(2:ℝ)) / b := by
      rw [Real.rpow_neg (mul_nonneg (Real.sqrt_nonneg b) ht0.le) (2:ℝ), Real.rpow_two, mul_pow,
        Real.sq_sqrt hb.le, mul_inv, Real.rpow_neg ht0.le (2:ℝ), Real.rpow_two,
        div_eq_mul_inv, mul_comm]
    have hexp : a * (b * t ^ 2 + b ^ 2 * (t ^ (-(2:ℝ)) / b))
        = a * b * (t ^ 2 + t ^ (-(2:ℝ))) := by
      have hb0 : b ≠ 0 := ne_of_gt hb
      field_simp
    rw [hsq, htp, hexp]
  have h1 := cov_lin (sqrt_pos.mpr hb)
    (g := fun y : ℝ => ENNReal.ofReal (rexp (-(a * (y ^ 2 + b ^ 2 * y ^ (-(2:ℝ)))))))
  rw [h1]
  rw [setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hpoint,
    lintegral_const_mul_set (ENNReal.ofReal (sqrt b)) ENNReal.ofReal_ne_top,
    cs_core_lintegral (a * b) (mul_pos ha hb)]
  have hrw : rexp (-(2 * (a * b))) = rexp (-(2 * a * b)) := by
    congr 1
    ring
  rw [hrw]
  have h1' : sqrt b * sqrt (π / (a * b)) = sqrt (π / a) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg b)]
  congr 1
  calc sqrt b * (rexp (-(2 * a * b)) * sqrt (π / (a * b)) / 2)
      = rexp (-(2 * a * b)) * (sqrt b * sqrt (π / (a * b)) / 2) := by ring
    _ = rexp (-(2 * a * b)) * (sqrt (π / a) / 2) := by rw [h1']
    _ = rexp (-(2 * a * b)) * sqrt (π / a) / 2 := by ring

/-! ### Heat subordination -/

/-- Heat-kernel subordination:
`int_0^oo (4 pi s)^{-1/2} e^{-tau^2/(4s)} e^{-s w^2} ds = e^{-w tau} / (2w)`. -/
theorem heat_subordination_lintegral (ω τ : ℝ) (hω : 0 < ω) (hτ : 0 < τ) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
        ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume
      = ENNReal.ofReal (rexp (-(ω * τ)) / (2 * ω)) := by
  have hsplit : ∀ s : ℝ, 0 < s → (4 * π * s) ^ (-(1:ℝ)/2) = (1 / (2 * sqrt π)) * s ^ (-(1:ℝ)/2) := by
    intro s hs0
    have h1 : (4 * π * s) ^ (-(1:ℝ)/2) = (4 * π) ^ (-(1:ℝ)/2) * s ^ (-(1:ℝ)/2) :=
      Real.mul_rpow (by positivity) hs0.le
    have h2 : (4 * π) ^ (-(1:ℝ)/2) = 1 / (2 * sqrt π) := by
      have h4 : (4:ℝ) ^ ((1:ℝ)/2) = 2 := by
        rw [← Real.sqrt_eq_rpow (4:ℝ)]
        norm_num
      have hp : π ^ ((1:ℝ)/2) = sqrt π := (Real.sqrt_eq_rpow π).symm
      have hn : (-(1:ℝ)/2) = -((1:ℝ)/2) := by ring
      rw [show (4 * π) ^ (-(1:ℝ)/2) = (4 * π) ^ (-((1:ℝ)/2)) from by rw [hn],
        Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
        h4, hp, (inv_eq_one_div (2 * sqrt π))]
    rw [h1, h2]
  have hstep1 : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
        ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume
      = ENNReal.ofReal (1 / (2 * sqrt π)) * ∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal (s ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume := by
    rw [← lintegral_const_mul_set (ENNReal.ofReal (1 / (2 * sqrt π))) ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun s hs => ?_
    rw [hsplit s (mem_Ioi.mp hs), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hstep2 : ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
        (s ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume
      = ENNReal.ofReal 2 * ∫⁻ u in Ioi (0:ℝ),
        ENNReal.ofReal (rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2))) ∂volume := by
    have h1 := cov_square (s := 1) one_pos
      (g := fun y : ℝ => ENNReal.ofReal (y ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * y))) * rexp (-(y * ω ^ 2))))
    rw [h1, ← lintegral_const_mul_set (ENNReal.ofReal 2) ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun u hu => ?_
    have hu0 : (0:ℝ) < u := hu
    have hpow : (u ^ 2) ^ (-(1:ℝ)/2) = u ^ (-(1:ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hu0.le 2 (-(1:ℝ)/2)]
      congr 1
      ring
    have hu1 : u * u ^ (-(1:ℝ)) = 1 := by
      rw [Real.rpow_neg hu0.le (1:ℝ), Real.rpow_one, mul_inv_cancel₀ (ne_of_gt hu0)]
    have hcoef : ENNReal.ofReal (2 * 1 * u) * ENNReal.ofReal
        ((1 * u ^ 2) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * (1 * u ^ 2))))
          * rexp (-((1 * u ^ 2) * ω ^ 2)))
      = ENNReal.ofReal 2 * ENNReal.ofReal
        (rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2))) := by
      rw [mul_one, one_mul, hpow,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu0.le),
        show (2 * u) * (u ^ (-(1:ℝ)) * rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2)))
          = 2 * (u * u ^ (-(1:ℝ))) * (rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2))) from by
          ring, hu1, mul_one,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [hcoef]
  have hstep3 : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal
        (rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2))) ∂volume
      = ENNReal.ofReal (rexp (-(2 * ω ^ 2 * (τ / (2 * ω)))) * sqrt (π / ω ^ 2) / 2) := by
    rw [← cs_lintegral (ω ^ 2) (τ / (2 * ω)) (pow_pos hω 2) (div_pos hτ (by linarith))]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun u hu => ?_
    have hu0 : (0:ℝ) < u := hu
    have hexp : ω ^ 2 * (u ^ 2 + (τ / (2 * ω)) ^ 2 * u ^ (-(2:ℝ)))
        = τ ^ 2 / (4 * u ^ 2) + u ^ 2 * ω ^ 2 := by
      have h1 : (τ / (2 * ω)) ^ 2 * u ^ (-(2:ℝ)) = τ ^ 2 / (4 * u ^ 2 * ω ^ 2) := by
        have h2 : u ^ (-(2:ℝ)) = (u ^ 2)⁻¹ := by rw [Real.rpow_neg hu0.le (2:ℝ), Real.rpow_two]
        have h3 : (τ / (2 * ω)) ^ 2 = τ ^ 2 / (4 * ω ^ 2) := by
          rw [div_pow, show (2 * ω) ^ 2 = 4 * ω ^ 2 from by ring]
        rw [h3, h2]
        field_simp
      rw [h1]
      field_simp
      ring
    congr 1
    rw [hexp, ← exp_add, ← neg_add]
  calc ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
        ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume
      = ENNReal.ofReal (1 / (2 * sqrt π)) * ∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal (s ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))) ∂volume :=
        hstep1
    _ = ENNReal.ofReal (1 / (2 * sqrt π)) * (ENNReal.ofReal 2 * ∫⁻ u in Ioi (0:ℝ),
          ENNReal.ofReal (rexp (-(τ ^ 2 / (4 * u ^ 2))) * rexp (-(u ^ 2 * ω ^ 2))) ∂volume) := by
        rw [hstep2]
    _ = ENNReal.ofReal (1 / (2 * sqrt π)) * (ENNReal.ofReal 2 *
          ENNReal.ofReal (rexp (-(2 * ω ^ 2 * (τ / (2 * ω)))) * sqrt (π / ω ^ 2) / 2)) := by
        rw [hstep3]
    _ = ENNReal.ofReal (rexp (-(ω * τ)) / (2 * ω)) := by
        have he1 : 2 * ω ^ 2 * (τ / (2 * ω)) = ω * τ := by field_simp
        have he2 : sqrt (π / ω ^ 2) = sqrt π / ω := by
          rw [div_eq_mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv,
            Real.sqrt_sq hω.le, div_eq_mul_inv]
        rw [he1, he2,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_mul
            (div_nonneg (by norm_num : (0:ℝ) ≤ 1)
              (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg π)))]
        congr 1
        field_simp [show sqrt π ≠ 0 from ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)]


/-! ### fd12: Kallen-Lehmann spectral identity -/
-- Math: int_0^oo s^-(d+1) e^{-t/(4s)} ds, sub s = (t/4)/x (cov_inversion_scaled, b = t/4):
-- (t/4)x^-2 ((t/4)/x)^-(d+1) e^-x = (t/4)^-d x^(d-1) e^-x, and (t/4)^-d = 4^d t^-d,
-- so the value is 4^d (d-1)! t^-d = 4^d Gamma(d) t^-d.

/-- KL core: `int_0^oo s^-(d+1) e^{-t/(4s)} ds = 4^d Gamma(d) t^-d` for `t > 0`, `d >= 1`. -/
theorem kl_lintegral (d : ℕ) (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ (-(d:ℝ) - 1) * rexp (-(t / (4 * s)))) ∂volume
      = ENNReal.ofReal (4 ^ d * ((d - 1).factorial : ℝ) * t ^ (-(d:ℝ))) := by
  have hb : (0:ℝ) < t / 4 := by positivity
  have h1 := cov_inversion_scaled (b := t / 4) hb
    (g := fun y : ℝ => ENNReal.ofReal (y ^ (-(d:ℝ) - 1) * rexp (-(t / (4 * y)))))
  have hstep : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (t / 4 / x ^ 2)
        * ENNReal.ofReal ((t / 4 / x) ^ (-(d:ℝ) - 1) * rexp (-(t / (4 * (t / 4 / x))))) ∂volume
      = ENNReal.ofReal ((t / 4) ^ (-(d:ℝ)))
        * ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ ((d - 1 : ℕ) : ℝ) * rexp (-x)) ∂volume := by
    rw [← lintegral_const_mul_set (ENNReal.ofReal ((t / 4) ^ (-(d:ℝ))))
      ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    have hexp2 : t / (4 * (t / 4 / x)) = x := by field_simp
    have hkey : (t / 4) / x ^ 2 * ((t / 4) / x) ^ (-(d:ℝ) - 1)
        = (t / 4) ^ (-(d:ℝ)) * x ^ ((d - 1 : ℕ) : ℝ) := by
      have hneg : (-(d:ℝ) - 1) = -((d:ℝ) + 1) := by ring
      have hcast : ((d:ℝ) - 1) = (((d - 1 : ℕ) : ℝ)) := by
        have hd1 : (d:ℕ) = (d - 1 : ℕ) + 1 := by omega
        nth_rewrite 1 [hd1]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have hxp : x ^ ((d:ℝ)) = x ^ ((d:ℝ) - 1) * x := by
        have h1' : x ^ (((d:ℝ) - 1) + 1) = x ^ ((d:ℝ) - 1) * x :=
          Real.rpow_add_one hx0.ne' ((d:ℝ) - 1)
        rw [show (((d:ℝ) - 1) + 1) = ((d:ℝ):ℝ) from by ring] at h1'
        exact h1'
      rw [hneg, Real.rpow_neg (div_nonneg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4)) hx0.le) ((d:ℝ) + 1),
        Real.div_rpow (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4)) hx0.le ((d:ℝ) + 1),
        inv_eq_one_div,
        Real.rpow_add_one (ne_of_gt hb) (d:ℝ),
        Real.rpow_add_one hx0.ne' (d:ℝ),
        hxp,
        ← hcast,
        Real.rpow_neg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4)) (d:ℝ)]
      field_simp [show (t / 4) ^ (d:ℝ) ≠ 0 from ne_of_gt (Real.rpow_pos_of_pos hb (d:ℝ)),
        show x ^ ((d:ℝ) - 1) ≠ 0 from ne_of_gt (Real.rpow_pos_of_pos hx0 ((d:ℝ) - 1))]
    have hkey2 : t / 4 / x ^ 2 * ((t / 4 / x) ^ (-(d:ℝ) - 1) * rexp (-x))
        = ((t / 4) ^ (-(d:ℝ)) * x ^ ((d - 1 : ℕ) : ℝ)) * rexp (-x) := by
      rw [← mul_assoc, hkey]
    rw [← ENNReal.ofReal_mul (div_nonneg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg x)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le (-(d:ℝ))), hexp2, hkey2]
    congr 1
    ring
  rw [h1, hstep, pow_exp_rpow_lintegral (d - 1)]
  have ht4 : (t / 4) ^ (-(d:ℝ)) = 4 ^ (d:ℝ) * t ^ (-(d:ℝ)) := by
    rw [Real.rpow_neg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4)) (d:ℝ),
      Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 4) (d:ℝ),
      inv_eq_one_div, one_div_div, Real.rpow_neg ht.le (d:ℝ)]
    ring
  rw [ht4, Real.rpow_natCast]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le (-(d:ℝ))))]
  congr 1
  ring

/-- Joint integrand exponent match: `2 * (d - 2) + 1 = 2 * d - 3` for `d >= 2`. -/
private theorem kl_quad_exp (d : ℕ) (hd : 2 ≤ d) : (2 * d - 3 : ℕ) = 2 * (d - 2) + 1 := by omega

/-- Power bookkeeping: `(s^2)^{-1} * (s^(d-1))^{-1} = s^{-(d+1)}` for `s > 0`. -/
private theorem kl_spow (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    (s ^ 2 : ℝ)⁻¹ * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹ = s ^ (-(d:ℝ) - 1) := by
  have hde : ((d - 1 : ℕ) : ℝ) = (d:ℝ) - 1 := by
    rw [Nat.cast_sub (show (1:ℕ) ≤ d by omega), Nat.cast_one]
  have h2 : (s ^ 2 : ℝ) = s ^ ((2:ℕ):ℝ) := by rw [Real.rpow_natCast]
  rw [h2, hde, ← Real.rpow_neg hs.le ((2:ℕ):ℝ), ← Real.rpow_neg hs.le ((d:ℝ) - 1),
    ← Real.rpow_add hs (-((2:ℕ):ℝ)) (-((d:ℝ) - 1)),
    show (-((2:ℕ):ℝ)) + (-((d:ℝ) - 1)) = -(d:ℝ) - 1 by ring]

/-- Tonelli core of the KL spectral chain: for `d >= 2`, `U > 0`,
`int_0^oo mu^(2d-3) (int_0^oo s^-2 e^{-U/(4s)} e^{-s mu^2} ds) d mu
= (1/2) (d-2)! 4^d (d-1)! U^{-d}`. -/
theorem kl_spectral_iter (d : ℕ) (hd : 2 ≤ d) {U : ℝ} (hU : 0 < U) :
    ∫⁻ μ in Ioi (0:ℝ), ∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2)))) ∂volume ∂volume
      = ENNReal.ofReal ((1 / 2) * ((d - 2).factorial : ℝ) * 4 ^ d
          * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ))) := by
  have hswap : ∫⁻ μ in Ioi (0:ℝ), ∫⁻ s in Ioi (0:ℝ),
      (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * q.2)))
        * ((q.1 ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) * rexp (-(q.2 * q.1 ^ 2))))) (μ, s) ∂volume ∂volume
      = ∫⁻ s in Ioi (0:ℝ), ∫⁻ μ in Ioi (0:ℝ),
      (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * q.2)))
        * ((q.1 ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) * rexp (-(q.2 * q.1 ^ 2))))) (μ, s) ∂volume ∂volume := by
    rw [← setLIntegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 ^ 2 : ℝ)⁻¹
        * rexp (-(U / (4 * q.2)))
        * ((q.1 ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) * rexp (-(q.2 * q.1 ^ 2))))) (by measurability),
      setLIntegral_prod_symm (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 ^ 2 : ℝ)⁻¹
        * rexp (-(U / (4 * q.2)))
        * ((q.1 ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) * rexp (-(q.2 * q.1 ^ 2))))) (by measurability)]
  rw [hswap]
  show ∫⁻ s in Ioi (0:ℝ), ∫⁻ μ in Ioi (0:ℝ),
      ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2)))) ∂volume ∂volume
    = ENNReal.ofReal ((1 / 2) * ((d - 2).factorial : ℝ) * 4 ^ d
        * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ)))
  have hcast : ((d - 2 : ℕ) : ℝ) + 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show (2:ℕ) ≤ d by omega), Nat.cast_sub (show (1:ℕ) ≤ d by omega)]
    push_cast
    ring
  have hinner : ∀ s : ℝ, 0 < s → ∫⁻ μ in Ioi (0:ℝ),
      ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2)))) ∂volume
      = ENNReal.ofReal ((((d - 2).factorial : ℝ) / 2)
        * (((s ^ 2 : ℝ)⁻¹ * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹) * rexp (-(U / (4 * s))))) := by
    intro s hs
    have hkey' : ∫⁻ x in Ioi (0:ℝ),
        ENNReal.ofReal ((x ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * x ^ 2))) ∂volume
      = ENNReal.ofReal (((d - 2).factorial : ℝ) / (2 * s ^ ((d - 1 : ℕ) : ℝ))) := by
      have hq := quad_moment_lintegral (d - 2) hs
      rw [kl_quad_exp d hd, hq, hcast]
    have hconst : (0:ℝ) ≤ (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) := by positivity
    have hsplit : ∀ μ : ℝ, ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2))))
        = ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))))
          * ENNReal.ofReal ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2))) := by
      intro μ
      rw [← ENNReal.ofReal_mul hconst]
    rw [lintegral_congr (fun μ => hsplit μ), lintegral_const_mul
      (ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))))
      (by measurability), hkey']
    have hdiv : (↑(d - 2).factorial : ℝ) / (2 * s ^ ((d - 1 : ℕ) : ℝ))
        = (↑(d - 2).factorial : ℝ) / 2 * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [show (s ^ ((d - 1 : ℕ) : ℝ)) ≠ 0 from
        ne_of_gt (Real.rpow_pos_of_pos hs ((d - 1 : ℕ) : ℝ))]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hdiv]
    ring
  have houter := setLIntegral_congr_fun (μ := volume)
    (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (fun s hs => hinner s hs)
  rw [houter]
  have hc2 : (0:ℝ) ≤ ((d - 2).factorial : ℝ) / 2 := by positivity
  have hsplit2 : ∀ s : ℝ, ENNReal.ofReal ((((d - 2).factorial : ℝ) / 2)
      * (((s ^ 2 : ℝ)⁻¹ * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹) * rexp (-(U / (4 * s)))))
      = ENNReal.ofReal (((d - 2).factorial : ℝ) / 2)
        * ENNReal.ofReal (((s ^ 2 : ℝ)⁻¹ * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹)
          * rexp (-(U / (4 * s)))) := by
    intro s
    rw [ENNReal.ofReal_mul hc2]
  rw [lintegral_congr (fun s => hsplit2 s), lintegral_const_mul
    (ENNReal.ofReal (((d - 2).factorial : ℝ) / 2)) (by measurability)]
  have hsr : ∫⁻ s in Ioi (0:ℝ),
      ENNReal.ofReal (((s ^ 2 : ℝ)⁻¹ * (s ^ ((d - 1 : ℕ) : ℝ))⁻¹) * rexp (-(U / (4 * s)))) ∂volume
      = ∫⁻ s in Ioi (0:ℝ),
      ENNReal.ofReal (s ^ (-(d:ℝ) - 1) * rexp (-(U / (4 * s)))) ∂volume := by
    refine setLIntegral_congr_fun (μ := volume)
      (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun s hs => ?_
    rw [kl_spow d (by omega) hs]
  rw [hsr, kl_lintegral d (by omega) hU]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Product form of the KL spectral chain (constant factored out of the `mu`-integral):
`int_0^oo mu^(2d-3) (int_0^oo s^-2 e^{-U/(4s)} e^{-s mu^2} ds) d mu
= (1/2) (d-2)! 4^d (d-1)! U^{-d}`. -/
theorem kl_spectral (d : ℕ) (hd : 2 ≤ d) {U : ℝ} (hU : 0 < U) :
    ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal ((μ ^ ((2 * d - 3 : ℕ) : ℝ)))
        * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2))) ∂volume
      = ENNReal.ofReal ((1 / 2) * ((d - 2).factorial : ℝ) * 4 ^ d
          * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ))) := by
  rw [← kl_spectral_iter d hd hU]
  refine setLIntegral_congr_fun (μ := volume)
    (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) fun μ hμ => ?_
  have hμ0 : (0:ℝ) < μ := hμ
  have hμk : (0:ℝ) ≤ μ ^ ((2 * d - 3 : ℕ) : ℝ) :=
    Real.rpow_nonneg (le_of_lt hμ0) ((2 * d - 3 : ℕ) : ℝ)
  have hre : ∀ s : ℝ, ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
      * ((μ ^ ((2 * d - 3 : ℕ) : ℝ)) * rexp (-(s * μ ^ 2))))
      = ENNReal.ofReal ((μ ^ ((2 * d - 3 : ℕ) : ℝ))
        * ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)))) := by
    intro s
    congr 1
    ring
  rw [lintegral_congr (fun s => hre s),
    lintegral_congr (fun s => ENNReal.ofReal_mul hμk),
    lintegral_const_mul (ENNReal.ofReal (μ ^ ((2 * d - 3 : ℕ) : ℝ))) (by measurability)]

/-- fd12d-2: the μ-integral of the momentum-side spectral density.
`∫_μ μ^{2d-3} · (π/2) ∫_s (s^2)^{-1} e^{-U/(4s)} e^{-sμ^2} = (π/4)(d-2)! 4^d (d-1)! U^{-d}`,
stated ENNReal-side. -/
theorem kl_spectral_momentum (d : ℕ) (hd : 2 ≤ d) {U : ℝ} (hU : 0 < U) :
    ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
        * ENNReal.ofReal ((π / 2) * ∫ s in Ioi (0:ℝ),
          (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)) ∂volume)
      = ENNReal.ofReal ((π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d
          * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ))) := by
  have hsint : ∀ μ : ℝ, 0 < μ →
      ENNReal.ofReal ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
        * ENNReal.ofReal ((π / 2) * ∫ s in Ioi (0:ℝ),
          (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)) ∂volume)
      = ENNReal.ofReal ((π:ℝ) / 2) * (ENNReal.ofReal ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
        * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2))) ∂volume) := by
    intro μ hμ
    have hrecip := recip_pow_lintegral 1 (by norm_num) hU
    have hsq : ∀ s : ℝ, 0 < s → (s ^ 2 : ℝ)⁻¹ = s ^ (-((1:ℕ) + 1 : ℝ)) := by
      intro s hs
      have h2 : s ^ (-((1:ℕ) + 1 : ℝ)) = (s ^ (2:ℝ))⁻¹ := by
        rw [show -((1:ℕ) + 1 : ℝ) = -(2:ℝ) from by norm_num]
        exact Real.rpow_neg hs.le (2:ℝ)
      have h3 : s ^ (2:ℝ) = s ^ 2 := by
        rw [← Real.rpow_natCast s 2, Nat.cast_ofNat]
      rw [h2, h3]
    have hgmeas : Measurable (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
        * rexp (-(U / (4 * s))))) := by measurability
    have hXle : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2))) ∂volume)
        ≤ (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))) ∂volume) := by
      refine MeasureTheory.setLIntegral_mono hgmeas fun s hs => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hB1 : rexp (-(s * μ ^ 2)) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp, neg_nonpos]
        exact mul_nonneg (Set.mem_Ioi.mp hs).le (sq_nonneg μ)
      simpa using mul_le_mul_of_nonneg_left hB1
        (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg (-(U / (4 * s)))))
    have hform : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))) ∂volume)
        = (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ (-((1:ℕ) + 1 : ℝ)) * rexp (-(U / (4 * s)))) ∂volume) :=
      MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
        (fun s hs => congrArg (fun w => ENNReal.ofReal (w * rexp (-(U / (4 * s)))))
          (hsq s (Set.mem_Ioi.mp hs)))
    have hbound : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2))) ∂volume)
        ≤ ENNReal.ofReal (4 ^ 1 * ((1 - 1).factorial : ℝ) / U ^ 1) := by
      rw [← hrecip, ← hform]
      exact hXle
    have hbridge : (∫ s in Ioi (0:ℝ),
        (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)) ∂volume)
      = (∫⁻ s in Ioi (0:ℝ),
          ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2))) ∂volume).toReal := by
      have hnn : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), (0:ℝ) ≤
          ((s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2))) :=
        MeasureTheory.ae_of_all _ (fun s => mul_nonneg
          (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg _)) (Real.exp_nonneg _))
      have hm : AEStronglyMeasurable (fun s : ℝ =>
          (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)))
          (volume.restrict (Ioi (0:ℝ))) := by measurability
      exact integral_eq_lintegral_of_nonneg_ae hnn hm
    rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ (π:ℝ) / 2 from by positivity), hbridge,
      ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)),
      mul_left_comm]
  rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
    (fun μ hμ => hsint μ hμ),
    lintegral_const_mul_set (ENNReal.ofReal ((π:ℝ) / 2)) ENNReal.ofReal_ne_top,
    kl_spectral d hd hU, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ (π:ℝ) / 2 from by positivity)]
  congr 1
  ring

open Complex in
/-- 3D oscillatory Gaussian Fourier integral:
`int_{R^3} e^{-s|p|^2 + i <r,p>} dp = (pi/s)^{3/2} e^{-|r|^2/(4s)}` for `s > 0`. -/
theorem gauss3 {s : ℝ} (hs : 0 < s) (r : EuclideanSpace ℝ (Fin 3)) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
        cexp ((-(s : ℂ)) * ((‖p‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((⟪r, p⟫_ℝ : ℂ)))
      = ((π : ℂ) / (s : ℂ)) ^ (((3 : ℕ) : ℂ) / 2)
        * cexp (Complex.I ^ 2 * ((‖r‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ))) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 3)) (b := (s : ℂ))
    (show 0 < (s : ℂ).re from by simpa using hs) Complex.I r
  rw [Complex.I_sq] at h
  simpa [finrank_euclideanSpace_fin] using h

/-- Real-integral form of the heat-kernel subordination
`e^{-w tau}/(2w) = int_0^oo (4 pi s)^{-1/2} e^{-tau^2/(4s)} e^{-s w^2} ds`. -/
theorem heat_subordination_real (ω τ : ℝ) (hω : 0 < ω) (hτ : 0 < τ) :
    rexp (-(ω * τ)) / (2 * ω) = ∫ s in Ioi (0:ℝ),
      (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2)) := by
  have hlin := heat_subordination_lintegral ω τ hω hτ
  have hbridge : ∫ s in Ioi (0:ℝ),
      (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2))
      = ENNReal.toReal (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
          ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2)))) := by
    set f : ℝ → ℝ := fun s => (4 * π * s) ^ (-(1:ℝ)/2)
          * rexp (-(τ ^ 2 / (4 * s))) * rexp (-(s * ω ^ 2)) with hf
    have hnn : ∀ s ∈ (Ioi (0:ℝ) : Set ℝ), (0:ℝ) ≤ f s := fun s hs => by
      have hs' : (0:ℝ) < s := hs
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg
        (le_of_lt (mul_pos (show (0:ℝ) < 4 * π from by positivity) hs')) (-(1:ℝ)/2))
        (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have hkey : ∀ᵐ s ∂volume, s ∈ (Ioi (0:ℝ)) → (0:ℝ) ≤ f s :=
      Filter.Eventually.of_forall hnn
    have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), (0:ℝ) ≤ f s := by
      have hinf := Filter.eventually_inf_principal.mpr hkey
      rwa [← MeasureTheory.ae_restrict_eq (measurableSet_Ioi)] at hinf
    have hm : AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))) := by measurability
    exact integral_eq_lintegral_of_nonneg_ae hae hm
  rw [hbridge, hlin, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ rexp (-(ω * τ)) / (2 * ω))]

/-- Cast bridge between the Gaussian Fourier output form and the real `3/2` power. -/
private theorem gauss3_const_cast {s : ℝ} (hs : 0 < s) :
    ((π:ℂ)/(s:ℂ)) ^ (((3 : ℕ) : ℂ) / 2) = (((π / s) ^ ((3:ℝ)/2) : ℝ) : ℂ) := by
  have he : (((3 : ℕ) : ℂ) / 2 : ℂ) = ((3:ℝ) : ℂ) / ((2:ℝ) : ℂ) := by
    push_cast; ring
  rw [he, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_cpow
    (le_of_lt (div_pos (show (0:ℝ) < π from by positivity) hs))]

/-- 3D Gaussian lintegral: `∫⁻ e^{-s|p|^2} = (π/s)^{3/2}`. -/
theorem gauss3_lintegral {s : ℝ} (hs : 0 < s) :
    ∫⁻ p : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2))) ∂volume
      = ENNReal.ofReal ((π / s) ^ ((3:ℝ)/2)) := by
  have hz : Complex.exp ((-1:ℂ) * ↑(‖(0:EuclideanSpace ℝ (Fin 3))‖ ^ 2) / (4 * (s:ℂ))) = 1 := by
    rw [norm_zero]
    norm_num
  have hcm : ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp ((-(s:ℂ)) * ↑(‖p‖ ^ 2))
      = ((π:ℂ)/(s:ℂ)) ^ (((3 : ℕ) : ℂ) / 2) := by
    have hg := gauss3 hs (0 : EuclideanSpace ℝ (Fin 3))
    simp only [inner_zero_left, Complex.I_sq, Complex.ofReal_zero, mul_zero, add_zero] at hg
    rw [hg, hz, mul_one]
  have hreal : ∫ p : EuclideanSpace ℝ (Fin 3), rexp (-(s * ‖p‖ ^ 2))
      = (π / s) ^ ((3:ℝ)/2) := by
    have hpw : ∀ p : EuclideanSpace ℝ (Fin 3), ((rexp (-(s * ‖p‖ ^ 2)) : ℝ) : ℂ)
        = Complex.exp ((-(s:ℂ)) * ↑(‖p‖ ^ 2)) := by
      intro p
      have h1 : (-(s:ℂ)) * ↑(‖p‖ ^ 2) = ((-(s * ‖p‖ ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, ← Complex.ofReal_exp]
    have h2 : ∫ p : EuclideanSpace ℝ (Fin 3), (rexp (-(s * ‖p‖ ^ 2)) : ℂ)
        = ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp ((-(s:ℂ)) * ↑(‖p‖ ^ 2)) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => hpw p)
    have h1 : ∫ p : EuclideanSpace ℝ (Fin 3), (rexp (-(s * ‖p‖ ^ 2)) : ℂ)
        = (((π / s) ^ ((3:ℝ)/2) : ℝ) : ℂ) := by rw [h2, hcm, gauss3_const_cast hs]
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_inj.mp h1
  have hnn : ∀ p : EuclideanSpace ℝ (Fin 3), (0:ℝ) ≤ rexp (-(s * ‖p‖ ^ 2)) :=
    fun _ => Real.exp_nonneg _
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) => rexp (-(s * ‖p‖ ^ 2))) volume := by
    measurability
  have hbrid : ∫ p : EuclideanSpace ℝ (Fin 3), rexp (-(s * ‖p‖ ^ 2))
      = ENNReal.toReal (∫⁻ p : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2)))) :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hmeas
  have h2 : ENNReal.toReal (∫⁻ p : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2)))) = (π / s) ^ ((3:ℝ)/2) := by
    rw [← hbrid, hreal]
  have hV : (0:ℝ) < (π / s) ^ ((3:ℝ)/2) :=
    Real.rpow_pos_of_pos (div_pos (show (0:ℝ) < π from by positivity) hs) ((3:ℝ)/2)
  have htop : (∫⁻ p : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2)))) ≠ ⊤ := by
    intro hcon
    rw [hcon] at h2
    simp at h2
    exact absurd h2.symm hV.ne'
  have hround : (∫⁻ p : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2))))
      = ENNReal.ofReal ((π / s) ^ ((3:ℝ)/2)) := by
    have := (ENNReal.ofReal_toReal htop).symm
    rw [this, h2]
  exact hround

/-- Constant algebra: `(4πs)^{-1/2} (π/s)^{3/2} = (π/2) s^{-2}`. -/
theorem hpowalg (s : ℝ) (hs : 0 < s) :
    (4 * π * s) ^ (-(1:ℝ)/2) * (π / s) ^ ((3:ℝ)/2) = (π / 2) * s ^ (-(1:ℝ) - 1) := by
  have hπpos : (0:ℝ) < π := by positivity
  have h4π : (0:ℝ) ≤ 4 * π := by nlinarith [hπpos]
  have h4 : (4:ℝ) ^ (-(1:ℝ)/2) = 1 / 2 := by
    have h2q : (4:ℝ) = (2:ℝ) ^ ((2:ℝ)) := by rw [Real.rpow_two]; norm_num
    rw [h2q, show ((2:ℝ) ^ ((2:ℝ))) ^ (-(1:ℝ)/2) = (2:ℝ) ^ ((2:ℝ) * (-(1:ℝ)/2)) from
      (Real.rpow_mul (show (0:ℝ) ≤ 2 by norm_num) 2 (-(1:ℝ)/2)).symm,
      show ((2:ℝ) * (-(1:ℝ)/2)) = (-1:ℝ) from by norm_num]
    rw [Real.rpow_neg_one]
    norm_num
  have h1 : (4 * π * s) ^ (-(1:ℝ)/2)
      = (1:ℝ)/2 * π ^ (-(1:ℝ)/2) * s ^ (-(1:ℝ)/2) := by
    rw [Real.mul_rpow h4π hs.le,
      Real.mul_rpow (show (0:ℝ) ≤ 4 from by norm_num) hπpos.le, h4]
  have h2 : (π / s) ^ ((3:ℝ)/2) = π ^ ((3:ℝ)/2) * s ^ (-(3:ℝ)/2) := by
    have hπs : π / s = π * s ^ (-1:ℝ) := by
      rw [Real.rpow_neg_one]
      field_simp
    rw [hπs, Real.mul_rpow hπpos.le (Real.rpow_pos_of_pos hs (-1:ℝ)).le,
      ← Real.rpow_mul hs.le (-1:ℝ) ((3:ℝ)/2),
      show ((-1:ℝ) * ((3:ℝ)/2)) = (-(3:ℝ)/2) from by norm_num]
  have hπ : π ^ (-(1:ℝ)/2) * π ^ ((3:ℝ)/2) = π := by
    rw [← Real.rpow_add hπpos (-(1:ℝ)/2) ((3:ℝ)/2),
      show ((-(1:ℝ)/2) + ((3:ℝ)/2)) = (1:ℝ) from by norm_num, Real.rpow_one]
  have hsq : s ^ (-(1:ℝ)/2) * s ^ (-(3:ℝ)/2) = s ^ (-(1:ℝ) - 1) := by
    rw [← Real.rpow_add hs (-(1:ℝ)/2) (-(3:ℝ)/2),
      show ((-(1:ℝ)/2) + (-(3:ℝ)/2)) = (-(1:ℝ) - 1) from by norm_num]
  rw [h1, h2]
  linear_combination ((1:ℝ)/2) * (s ^ (-(1:ℝ)/2) * s ^ (-(3:ℝ)/2)) * hπ + (π / 2) * hsq

/-- Coercion join: dividing by 2 * the coercion in C is the coercion of the real division. -/
private theorem coe_div_join (a b : ℝ) : (↑a / (2 * ↑b) : ℂ) = ((a / (2 * b) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div]
  norm_num

/-- Integrand of the momentum bridge. -/
private def kmF (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (μ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ⟪r, p⟫_ℝ) *
    (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ)

/-- Pointwise norm of the momentum integrand. -/
private theorem km_norm {t : ℝ} (r : EuclideanSpace ℝ (Fin 3)) {μ : ℝ} (s : ℝ) (hs : 0 < s)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖kmF t r μ p s‖
      = (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) := by
  have hK0 : (0:ℝ) ≤ (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
      * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (show (0:ℝ) ≤ 4 * π * s from
      mul_nonneg (show (0:ℝ) ≤ 4 * π from by positivity) hs.le) (-(1:ℝ)/2)) (Real.exp_nonneg _))
      (Real.exp_nonneg _)
  simp only [kmF]
  rw [norm_mul, mul_comm (Complex.I : ℂ) ((⟪r, p⟫_ℝ : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0, one_mul]

/-- Lintegral of the norm of the momentum integrand. -/
private theorem km_inner {t : ℝ} (_r : EuclideanSpace ℝ (Fin 3)) {μ : ℝ} (s : ℝ) (hs : 0 < s) :
    ∫⁻ p : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
          * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2)))) ∂volume
      = ENNReal.ofReal ((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-(t ^ 2 / (4 * s)))
          * rexp (-(s * μ ^ 2)))) := by
  have hC0 : (0:ℝ) ≤ (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (show (0:ℝ) ≤ 4 * π * s from
      mul_nonneg (show (0:ℝ) ≤ 4 * π from by positivity) hs.le) (-(1:ℝ)/2)) (Real.exp_nonneg _))
      (Real.exp_nonneg _)
  have hfmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2)))) := by measurability
  have hsplit : ∫⁻ p : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
        * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2)))) ∂volume
    = ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
        * ∫⁻ p : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (rexp (-(s * ‖p‖ ^ 2))) ∂volume := by
    rw [lintegral_congr (fun p => by
      rw [show (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2)))
          = ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
            * rexp (-(s * ‖p‖ ^ 2)) from by
          rw [show (-(s * (‖p‖ ^ 2 + μ ^ 2))) = (-(s * ‖p‖ ^ 2)) + (-(s * μ ^ 2)) from by ring,
            Real.exp_add]
          ring,
        ENNReal.ofReal_mul hC0]),
      MeasureTheory.lintegral_const_mul (ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2)
        * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))) hfmeas]
  have hjoin : ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
      * ENNReal.ofReal ((π / s) ^ ((3:ℝ)/2))
    = ENNReal.ofReal (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
        * (π / s) ^ ((3:ℝ)/2)) :=
    (ENNReal.ofReal_mul hC0).symm
  rw [hsplit, gauss3_lintegral hs, hjoin,
    show ENNReal.ofReal (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
        * (π / s) ^ ((3:ℝ)/2))
      = ENNReal.ofReal (((4 * π * s) ^ (-(1:ℝ)/2) * (π / s) ^ ((3:ℝ)/2))
          * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))) from by
      rw [show ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
          * (π / s) ^ ((3:ℝ)/2)
        = ((4 * π * s) ^ (-(1:ℝ)/2) * (π / s) ^ ((3:ℝ)/2))
          * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2))) from by ring],
    hpowalg s hs,
    show ENNReal.ofReal (((π / 2) * s ^ (-(1:ℝ) - 1)) * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2))))
      = ENNReal.ofReal ((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))) from by
      ring]

/-- Momentum-space bridge: the Euclidean propagator integral equals the spectral
`s`-integral with the exact constant `π / 2`. -/
theorem kl_momentum {t : ℝ} (ht : 0 < t) (r : EuclideanSpace ℝ (Fin 3)) {μ : ℝ} (hμ : 0 < μ) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
      Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))
    = ↑((π / 2) * ∫ s in Ioi (0:ℝ),
      (s ^ 2)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) := by
    have hμ2 : (0:ℝ) < μ ^ 2 := pow_pos hμ 2
    have hωp : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < sqrt (‖p‖ ^ 2 + μ ^ 2) := fun p =>
      sqrt_pos.2 (by nlinarith [hμ2, sq_nonneg ‖p‖])
    have hsub : ∀ p : EuclideanSpace ℝ (Fin 3),
        rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t)) / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))
          = ∫ s in Ioi (0:ℝ), (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
              * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) := by
      intro p
      have hsq2 : (0:ℝ) ≤ ‖p‖ ^ 2 + μ ^ 2 := add_nonneg (sq_nonneg ‖p‖) hμ2.le
      have h := heat_subordination_real (sqrt (‖p‖ ^ 2 + μ ^ 2)) t (hωp p) ht
      rwa [Real.sq_sqrt hsq2] at h
    have hinteg1 : ∀ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t))
          / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))
        = Complex.exp (Complex.I * ⟪r, p⟫_ℝ) *
          (((∫ s in Ioi (0:ℝ), (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
              * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ)) := by
      intro p
      rw [mul_div_assoc, coe_div_join, hsub p]
    have step1 : (∫ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t))
          / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
        = ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * ⟪r, p⟫_ℝ) *
            (((∫ s in Ioi (0:ℝ), (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
                * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall hinteg1)
    rw [step1]
    have hfp : ∀ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * ⟪r, p⟫_ℝ) *
          (((∫ s in Ioi (0:ℝ), (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
                * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ))
        = ∫ s in Ioi (0:ℝ), kmF t r μ p s := by
      intro p
      simp only [kmF]
      rw [MeasureTheory.integral_const_mul (Complex.exp (Complex.I * ⟪r, p⟫_ℝ)),
        integral_complex_ofReal]
    rw [integral_congr_ae (Filter.Eventually.of_forall hfp)]
    have hint : MeasureTheory.Integrable (Function.uncurry (kmF t r μ))
        (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
      have hbeta : ∀ (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
          (Function.uncurry (kmF t r μ)) (p, s) = kmF t r μ p s := fun p s => rfl
      have hmu1 : AEMeasurable (Function.uncurry (kmF t r μ))
          (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
        have h2 : AEMeasurable (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
            Complex.exp (Complex.I * ⟪r, q.1⟫_ℝ) *
              (((4 * π * q.2) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * q.2)))
                * rexp (-(q.2 * (‖q.1‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ))
            (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by measurability
        exact h2
      have hmu : AEMeasurable
          (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
            ENNReal.ofReal (‖((Function.uncurry (kmF t r μ)) q : ℂ)‖))
          (volume.prod (volume.restrict (Ioi (0:ℝ)))) :=
        hmu1.norm.ennreal_ofReal
      refine ⟨hmu1.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_norm, MeasureTheory.lintegral_prod_symm
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
          ENNReal.ofReal (‖((Function.uncurry (kmF t r μ)) q : ℂ)‖)) hmu]
      show (∫⁻ s in Ioi (0:ℝ),
        (∫⁻ p : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (‖((Function.uncurry (kmF t r μ)) (p, s) : ℂ)‖) ∂volume) ∂volume) < ⊤
      have hinner_eq : ∀ s : ℝ, 0 < s →
          (∫⁻ p : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (‖((Function.uncurry (kmF t r μ)) (p, s) : ℂ)‖) ∂volume)
        = ENNReal.ofReal ((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-(t ^ 2 / (4 * s)))
            * rexp (-(s * μ ^ 2)))) := by
        intro s hsm
        have hpoint : ∀ p : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (‖((Function.uncurry (kmF t r μ)) (p, s) : ℂ)‖)
          = ENNReal.ofReal ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s)))
              * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2)))) := fun p => by
          rw [hbeta p s, km_norm r s (Set.mem_Ioi.mp hsm) p]
        rw [lintegral_congr hpoint, km_inner r s (Set.mem_Ioi.mp hsm)]
      rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
        (fun s hsm => hinner_eq s (Set.mem_Ioi.mp hsm))]
      have hofmul : ∀ x : ℝ, ENNReal.ofReal ((π / 2) * (x ^ (-(1:ℝ) - 1)
            * rexp (-(t ^ 2 / (4 * x))) * rexp (-(x * μ ^ 2))))
          = ENNReal.ofReal ((π:ℝ) / 2)
            * ENNReal.ofReal (x ^ (-(1:ℝ) - 1) * rexp (-(t ^ 2 / (4 * x)))
              * rexp (-(x * μ ^ 2))) :=
        fun x => ENNReal.ofReal_mul (show (0:ℝ) ≤ (π:ℝ)/2 from by positivity)
      have hgmeas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(1:ℝ) - 1)
          * rexp (-(t ^ 2 / (4 * x))))) := by
        measurability
      rw [lintegral_congr hofmul, lintegral_const_mul_set (ENNReal.ofReal ((π:ℝ)/2))
        ENNReal.ofReal_ne_top]
      refine lt_of_le_of_lt (mul_le_mul_right
        (MeasureTheory.setLIntegral_mono hgmeas (fun s hsm => ENNReal.ofReal_le_ofReal (by
          have hD1 : rexp (-(s * μ ^ 2)) ≤ 1 := by
            rw [← Real.exp_zero, Real.exp_le_exp, neg_nonpos]
            exact mul_nonneg (Set.mem_Ioi.mp hsm).le (sq_nonneg μ)
          have hD0 : (0:ℝ) ≤ s ^ (-(1:ℝ) - 1) * rexp (-(t ^ 2 / (4 * s))) :=
            mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hsm).le _) (Real.exp_nonneg _)
          exact (mul_le_mul_of_nonneg_left hD1 hD0).trans (le_of_eq (mul_one _)))))
        (ENNReal.ofReal ((π:ℝ)/2))) ?_
      have hkl := kl_lintegral 1 (by norm_num) (t := t ^ 2) (pow_pos ht 2)
      rw [Nat.cast_one] at hkl
      rw [hkl]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [MeasureTheory.integral_integral_swap hint]
    have hinnerint : ∀ s : ℝ, 0 < s → (∫ p : EuclideanSpace ℝ (Fin 3), kmF t r μ p s)
        = (((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2))) : ℝ) : ℂ) := by
      intro s hs
      simp only [kmF]
      have hsp : ∀ p : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * ⟪r, p⟫_ℝ) *
            (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2))) : ℝ) : ℂ)
          = (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)
              * (Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * (rexp (-(s * ‖p‖ ^ 2)) : ℂ)) := by
        intro p
        rw [show (4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * (‖p‖ ^ 2 + μ ^ 2)))
            = ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
              * rexp (-(s * ‖p‖ ^ 2)) from by
            rw [show (-(s * (‖p‖ ^ 2 + μ ^ 2))) = (-(s * ‖p‖ ^ 2)) + (-(s * μ ^ 2)) from by ring,
              Real.exp_add]
            ring,
          Complex.ofReal_mul, mul_left_comm]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun p => hsp p),
        MeasureTheory.integral_const_mul
          (((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)]
      have hcast : ∀ p : EuclideanSpace ℝ (Fin 3), (rexp (-(s * ‖p‖ ^ 2)) : ℂ)
          = Complex.exp ((-(s:ℂ)) * ((‖p‖ ^ 2 : ℝ) : ℂ)) := fun p => by
        rw [show ((-(s:ℂ)) * ((‖p‖ ^ 2 : ℝ) : ℂ)) = (((-(s * ‖p‖ ^ 2) : ℝ) : ℂ)) from by push_cast; ring,
          ← Complex.ofReal_exp]
      have hinteg3 : ∀ p : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * (rexp (-(s * ‖p‖ ^ 2)) : ℂ)
          = Complex.exp ((-(s:ℂ)) * ((‖p‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((⟪r, p⟫_ℝ : ℂ))) := by
        intro p
        rw [hcast p, ← Complex.exp_add,
          add_comm (Complex.I * ⟪r, p⟫_ℝ) ((-(s:ℂ)) * ((‖p‖ ^ 2 : ℝ) : ℂ))]
      rw [integral_congr_ae (Filter.Eventually.of_forall hinteg3), gauss3 hs r, gauss3_const_cast hs]
      have hcexp : Complex.exp (Complex.I ^ 2 * ((‖r‖ ^ 2 : ℝ) : ℂ) / (4 * (s:ℂ)))
          = (((rexp (-(‖r‖ ^ 2 / (4 * s))) : ℝ) : ℂ)) := by
        rw [Complex.I_sq]
        have h1 : ((-1:ℂ) * ((‖r‖ ^ 2 : ℝ) : ℂ) / (4 * (s:ℂ))) = (((-(‖r‖ ^ 2 / (4 * s)) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h1, ← Complex.ofReal_exp]
      rw [hcexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show ((4 * π * s) ^ (-(1:ℝ)/2) * rexp (-(t ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
              * ((π / s) ^ ((3:ℝ)/2) * rexp (-(‖r‖ ^ 2 / (4 * s))))
            = ((4 * π * s) ^ (-(1:ℝ)/2) * (π / s) ^ ((3:ℝ)/2))
              * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(‖r‖ ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2))) from by ring,
        hpowalg s hs,
        show ((π / 2) * s ^ (-(1:ℝ) - 1))
              * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(‖r‖ ^ 2 / (4 * s))) * rexp (-(s * μ ^ 2)))
            = (π / 2) * (s ^ (-(1:ℝ) - 1) * (rexp (-(t ^ 2 / (4 * s))) * rexp (-(‖r‖ ^ 2 / (4 * s))))
              * rexp (-(s * μ ^ 2))) from by ring,
        show rexp (-(t ^ 2 / (4 * s))) * rexp (-(‖r‖ ^ 2 / (4 * s)))
            = rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) from by
          rw [← Real.exp_add, show (-(t ^ 2 / (4 * s)) + -(‖r‖ ^ 2 / (4 * s)))
              = -((t ^ 2 + ‖r‖ ^ 2) / (4 * s)) from by ring]]
    have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        (∫ p : EuclideanSpace ℝ (Fin 3), kmF t r μ p s)
          = (((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
              * rexp (-(s * μ ^ 2))) : ℝ) : ℂ) := by
      have hall : ∀ᵐ s ∂volume, s ∈ (Ioi (0:ℝ)) → (∫ p : EuclideanSpace ℝ (Fin 3), kmF t r μ p s)
          = (((π / 2) * (s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
              * rexp (-(s * μ ^ 2))) : ℝ) : ℂ) :=
        Filter.Eventually.of_forall hinnerint
      have hinf := Filter.eventually_inf_principal.mpr hall
      rwa [← MeasureTheory.ae_restrict_eq (measurableSet_Ioi)] at hinf
    rw [MeasureTheory.integral_congr_ae hae]
    rw [integral_complex_ofReal, MeasureTheory.integral_const_mul ((π:ℝ)/2), Complex.ofReal_inj]
    have hae2 : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))
        = (s ^ 2)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) := by
      have hinteg2 : ∀ s : ℝ, 0 < s →
          s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))
          = (s ^ 2)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) := fun s hs => by
        rw [show ((-(1:ℝ) - 1 : ℝ)) = (-(2:ℝ)) from by norm_num, Real.rpow_neg hs.le (2:ℝ),
          Real.rpow_two]
      have hall : ∀ᵐ s ∂volume, s ∈ (Ioi (0:ℝ)) →
          s ^ (-(1:ℝ) - 1) * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))
          = (s ^ 2)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) :=
        Filter.Eventually.of_forall hinteg2
      have hinf := Filter.eventually_inf_principal.mpr hall
      rwa [← MeasureTheory.ae_restrict_eq (measurableSet_Ioi)] at hinf
    rw [MeasureTheory.integral_congr_ae hae2]

/-! ### fd12d-3: momentum-space Schwinger kernel, real transport, kernel identity -/

private theorem km_integrable {t : ℝ} (ht : 0 < t) (r : EuclideanSpace ℝ (Fin 3)) {μ : ℝ}
    (hμ : 0 < μ) :
    MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (Complex.I * ⟪r, p⟫_ℝ) * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) volume := by
  have hU : (0:ℝ) < t ^ 2 + ‖r‖ ^ 2 := by
    nlinarith [ht, sq_nonneg ‖r‖]
  have hgpos : ∀ s : ℝ, s ≠ 0 → (0:ℝ) < (s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
      * rexp (-(s * μ ^ 2)) := fun s hs =>
    mul_pos (mul_pos (inv_pos.2 (by rw [← sq_abs]; exact pow_pos (abs_pos.2 hs) 2))
      (Real.exp_pos _)) (Real.exp_pos _)
  have hmeas : AEStronglyMeasurable (fun s : ℝ => (s ^ 2 : ℝ)⁻¹
      * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)))
      (volume.restrict (Ioi (0:ℝ))) := by
    measurability
  have hbridge : (∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
      * rexp (-(s * μ ^ 2)) ∂volume)
    = (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
        * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) ∂volume).toReal := by
    have hnn : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), (0:ℝ) ≤
        ((s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) :=
      MeasureTheory.ae_of_all _ (fun s => mul_nonneg
        (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    exact integral_eq_lintegral_of_nonneg_ae hnn hmeas
  have hXlt : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
      * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) ∂volume) < ⊤ := by
    have hrecip := recip_pow_lintegral 1 (by norm_num) hU
    have hsq : ∀ s : ℝ, 0 < s → (s ^ 2 : ℝ)⁻¹ = s ^ (-((1:ℕ) + 1 : ℝ)) := by
      intro s hs
      have h2 : s ^ (-((1:ℕ) + 1 : ℝ)) = (s ^ (2:ℝ))⁻¹ := by
        rw [show -((1:ℕ) + 1 : ℝ) = -(2:ℝ) from by norm_num]
        exact Real.rpow_neg hs.le (2:ℝ)
      have h3 : s ^ (2:ℝ) = s ^ 2 := by
        rw [← Real.rpow_natCast s 2, Nat.cast_ofNat]
      rw [h2, h3]
    have hgmeas : Measurable (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
        * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))))) := by
      measurability
    have hXle : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) ∂volume)
        ≤ (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))) ∂volume) := by
      refine MeasureTheory.setLIntegral_mono hgmeas fun s hs => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hB1 : rexp (-(s * μ ^ 2)) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp, neg_nonpos]
        exact mul_nonneg (Set.mem_Ioi.mp hs).le (sq_nonneg μ)
      simpa using mul_le_mul_of_nonneg_left hB1
        (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg _))
    have hform : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))) ∂volume)
        = (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ (-((1:ℕ) + 1 : ℝ))
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))) ∂volume) :=
      MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
        (fun s hs => congrArg (fun w => ENNReal.ofReal (w * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))))
          (hsq s (Set.mem_Ioi.mp hs)))
    refine lt_of_le_of_lt hXle ?_
    rw [hform, hrecip]
    exact ENNReal.ofReal_lt_top
  have hwpos : (0:ℝ) < (π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
      * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) := by
    refine mul_pos (by positivity) ?_
    have hfmeas : Measurable (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
        * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)))) := by
      measurability
    have hXpos : (0:ℝ≥0∞) < ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
        * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))) ∂volume := by
      have hsupmeas : MeasurableSet (Function.support (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2))))) := by
        measurability
      rw [MeasureTheory.lintegral_pos_iff_support hfmeas, MeasureTheory.Measure.restrict_apply
        hsupmeas]
      have hsub : (Ioi (0:ℝ)) ⊆ Function.support (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
          * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)))) ∩ (Ioi (0:ℝ)) := by
        intro s hs
        refine ⟨Function.mem_support.2 ?_, hs⟩
        have hsne : s ≠ 0 := fun hcon2 => by rw [hcon2] at hs; norm_num at hs
        have hgt := hgpos s hsne
        intro hcon
        rw [ENNReal.ofReal_eq_zero] at hcon
        exact absurd hgt (not_lt.2 hcon)
      have hmono : (volume : Measure ℝ) (Ioi (0:ℝ))
          ≤ volume (Function.support (fun s : ℝ => ENNReal.ofReal ((s ^ 2 : ℝ)⁻¹
            * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)))) ∩ (Ioi (0:ℝ))) :=
        measure_mono hsub
      rw [Real.volume_Ioi] at hmono
      exact lt_of_lt_of_le ENNReal.zero_lt_top hmono
    rw [hbridge]
    exact ENNReal.toReal_pos hXpos.ne' hXlt.ne
  by_contra hcon
  have hint := kl_momentum ht r hμ
  rw [MeasureTheory.integral_undef hcon] at hint
  have hw0 : ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
      * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) = 0 := by
    have h2 : (((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
        * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ) = 0 :=
      hint.symm
    rwa [Complex.ofReal_eq_zero] at h2
  exact hwpos.ne' hw0

/-- Measurability of the spectral weight `mu -> int_s (s^2)^{-1} e^{-U/(4s)} e^{-s mu^2}`. -/
private theorem wmeas {U : ℝ} :
    Measurable (fun μ : ℝ => ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
      * rexp (-(U / (4 * s))) * rexp (-(s * μ ^ 2)) ∂volume) :=
  (MeasureTheory.StronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun q : ℝ × ℝ => (q.1 ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * q.1))) * rexp (-(q.1 * q.2 ^ 2)))
    (by measurability : StronglyMeasurable _)).measurable

/-- Merged one-step spectral integral. -/
private theorem kl_merged (d : ℕ) (hd : 2 ≤ d) {U : ℝ} (hU : 0 < U) :
    ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
        * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2)) ∂volume))
      = ENNReal.ofReal ((π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d
          * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ))) := by
  rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
    (fun μ hμ => ENNReal.ofReal_mul (Real.rpow_nonneg (Set.mem_Ioi.mp hμ).le _))]
  exact kl_spectral_momentum d hd hU

/-- Real transport of the spectral integral. -/
theorem kl_real (d : ℕ) (hd : 2 ≤ d) {U : ℝ} (hU : 0 < U) :
    (∫ μ in Ioi (0:ℝ), (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
        * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2)) ∂volume) : ℝ)
      = (π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)
        * U ^ (-(d:ℝ)) := by
  have hpt : ∀ μ : ℝ, μ ∈ (Ioi (0:ℝ)) → (0:ℝ) ≤ (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
      * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * rexp (-(s * μ ^ 2)) ∂volume) := by
    intro μ hμ
    have hintpos : (0:ℝ) ≤ ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * rexp (-(s * μ ^ 2)) ∂volume :=
      integral_nonneg (fun s => mul_nonneg
        (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hμ).le _)
      (mul_nonneg (by positivity) hintpos)
  have hnn : ∀ᵐ μ ∂(volume.restrict (Ioi (0:ℝ))), (0:ℝ) ≤ (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
      * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * rexp (-(s * μ ^ 2)) ∂volume) := by
    have hall : ∀ᵐ μ ∂volume, μ ∈ (Ioi (0:ℝ)) → (0:ℝ) ≤ (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
        * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
          * rexp (-(s * μ ^ 2)) ∂volume) := Filter.Eventually.of_forall hpt
    have hmem := Filter.eventually_inf_principal.mpr hall
    rwa [← MeasureTheory.ae_restrict_eq (measurableSet_Ioi)] at hmem
  have hrpow : Measurable (fun μ : ℝ => (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) := by
    measurability
  have hmeas : AEStronglyMeasurable (fun μ : ℝ => (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
      * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(U / (4 * s)))
        * rexp (-(s * μ ^ 2)) ∂volume)) (volume.restrict (Ioi (0:ℝ))) :=
    (hrpow.mul (Measurable.const_mul wmeas ((π:ℝ) / 2))).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, kl_merged d hd hU,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ (π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d
      * ((d - 1).factorial : ℝ) * U ^ (-(d:ℝ)) from by positivity)]

/-- Kernel identity: the momentum-space spectral integral transports to `U^{-d}`. -/
theorem kernel_momentum (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (r : EuclideanSpace ℝ (Fin 3)) :
    (((t ^ 2 + ‖r‖ ^ 2) ^ (-(d:ℝ)) : ℝ) : ℂ)
      = (((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)) : ℝ) : ℂ)) * ∫ μ in Ioi (0:ℝ),
          ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)) * (((π / 2) * ∫ s in Ioi (0:ℝ),
            (s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ) := by
  have hU : (0:ℝ) < t ^ 2 + ‖r‖ ^ 2 := by
    nlinarith [ht, sq_nonneg ‖r‖]
  have hreal := kl_real d hd hU
  have hpt : ∀ μ : ℝ, ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)) * (((π / 2) * ∫ s in Ioi (0:ℝ),
      (s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)
    = ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
        * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-((t ^ 2 + ‖r‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2))) : ℝ) : ℂ)) := fun μ => (Complex.ofReal_mul _ _).symm
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal,
    ← Complex.ofReal_mul]
  have hKpos : (0:ℝ) < ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ) := by
    have h1 : (0:ℝ) < ((d - 2).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have h2 : (0:ℝ) < (4:ℝ) ^ d := pow_pos (show (0:ℝ) < 4 by norm_num) d
    have h3 : (0:ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have h12 : (0:ℝ) < ((d - 2).factorial : ℝ) * 4 ^ d := by nlinarith
    nlinarith
  have hcancel : (4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
      * ((π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))) = 1 := by
    field_simp [Real.pi_ne_zero, hKpos.ne']
  rw [hreal]
  have hfinal : (((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)) : ℝ)
      * ((π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)
        * (t ^ 2 + ‖r‖ ^ 2) ^ (-(d:ℝ))) : ℝ) : ℂ)
      = (((t ^ 2 + ‖r‖ ^ 2) ^ (-(d:ℝ)) : ℝ) : ℂ) := by
    have hstep : (4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
        * (((π / 4) * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
          * (t ^ 2 + ‖r‖ ^ 2) ^ (-(d:ℝ)))) = (t ^ 2 + ‖r‖ ^ 2) ^ (-(d:ℝ)) := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hstep]
  rw [hfinal]

/-! ### fd12d-4: Gram positivity via the momentum representation -/

private theorem star_mul_self (z : ℂ) : (starRingEnd ℂ) z * z = (((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj, Complex.norm_def,
    sq_sqrt (Complex.normSq_nonneg z)]

/-- Pointwise Gram vector: the coherent sum of the momentum-space test functions. -/
def grF {n : ℕ} (t : Fin n → ℝ) (r : Fin n → EuclideanSpace ℝ (Fin 3))
    (f : Fin n → ℂ) (μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ k : Fin n, f k * Complex.exp (-(Complex.I * ⟪r k, p⟫_ℝ))
    * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t k)) : ℝ) : ℂ)

private theorem gram_pointwise {n : ℕ} (t : Fin n → ℝ) (r : Fin n → EuclideanSpace ℝ (Fin 3))
    (ht : ∀ k, 0 < t k) (f : Fin n → ℂ) {μ : ℝ} (hμ : 0 < μ) :
    (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (f i) * f j * ∫ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * ⟪r i - r j, p⟫_ℝ)
          * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j)))
          / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
      = ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
          * (((‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
  have hint : ∀ i j : Fin n, MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (Complex.I * ⟪r i - r j, p⟫_ℝ)
        * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j)))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) volume :=
    fun i j => km_integrable (add_pos (ht i) (ht j)) (r i - r j) hμ
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [← MeasureTheory.integral_const_mul ((starRingEnd ℂ) (f i) * f j)]]
  rw [← Finset.sum_product (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n)))
    (f := fun q : Fin n × Fin n => ∫ p : EuclideanSpace ℝ (Fin 3),
      (starRingEnd ℂ) (f q.1) * f q.2 * (Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
        * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))),
    ← MeasureTheory.integral_finset_sum ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n))) (fun q _ =>
      (hint q.1 q.2).const_mul ((starRingEnd ℂ) (f q.1) * f q.2))]
  have hpoint : ∀ p : EuclideanSpace ℝ (Fin 3), ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n)), (starRingEnd ℂ) (f q.1) * f q.2
      * (Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
        * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
    = (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) * (((‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
    intro p
    have hst : (starRingEnd ℂ) (grF t r f μ p)
        = ∑ i : Fin n, (starRingEnd ℂ) (f i) * Complex.exp (Complex.I * ⟪r i, p⟫_ℝ)
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ) := by
      simp only [grF, _root_.map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [_root_.map_mul]
      rw [← Complex.exp_conj]
      have hexp : (starRingEnd ℂ) (-(Complex.I * ⟪r k, p⟫_ℝ)) = Complex.I * ⟪r k, p⟫_ℝ := by
        rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hexp, Complex.conj_ofReal]
    have hexp2 : (starRingEnd ℂ) (grF t r f μ p) * grF t r f μ p
        = ∑ i : Fin n, ∑ j : Fin n, ((starRingEnd ℂ) (f i) * Complex.exp (Complex.I * ⟪r i, p⟫_ℝ)
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ))
          * (f j * Complex.exp (-(Complex.I * ⟪r j, p⟫_ℝ))
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j)) : ℝ) : ℂ)) := by
      rw [hst, grF, Finset.sum_mul_sum]
    have hterm : ∀ i j : Fin n, ((starRingEnd ℂ) (f i) * Complex.exp (Complex.I * ⟪r i, p⟫_ℝ)
          * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ))
        * (f j * Complex.exp (-(Complex.I * ⟪r j, p⟫_ℝ))
          * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j)) : ℝ) : ℂ))
      = (starRingEnd ℂ) (f i) * f j * (Complex.exp (Complex.I * ⟪r i - r j, p⟫_ℝ)
          * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j))) : ℝ) : ℂ)) := by
      intro i j
      have hI : (Complex.I * ⟪r i, p⟫_ℝ + -(Complex.I * ⟪r j, p⟫_ℝ))
          = Complex.I * ⟪r i - r j, p⟫_ℝ := by
        have hsub : ((Complex.I * ⟪r i, p⟫_ℝ + -(Complex.I * ⟪r j, p⟫_ℝ) : ℂ)
            = (Complex.I * ↑(⟪r i, p⟫_ℝ - ⟪r j, p⟫_ℝ))) := by
          rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg]
        rw [hsub, ← inner_sub_left]
      have hω : (((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ))
          * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j)) : ℝ) : ℂ)
          = ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add,
          show (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i) + -(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j))
            = -(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j)) from by ring]
      rw [show (((starRingEnd ℂ) (f i) * Complex.exp (Complex.I * ⟪r i, p⟫_ℝ)
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ))
          * (f j * Complex.exp (-(Complex.I * ⟪r j, p⟫_ℝ))
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j)) : ℝ) : ℂ)))
          = (starRingEnd ℂ) (f i) * f j
            * (Complex.exp (Complex.I * ⟪r i, p⟫_ℝ) * Complex.exp (-(Complex.I * ⟪r j, p⟫_ℝ)))
            * (((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t i)) : ℝ) : ℂ)
              * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t j)) : ℝ) : ℂ)) from by ring,
        ← Complex.exp_add, hI, hω]
      rw [mul_assoc]
    have key : (starRingEnd ℂ) (grF t r f μ p) * grF t r f μ p
        = ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (starRingEnd ℂ) (f q.1) * f q.2 * (Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2))) : ℝ) : ℂ)) := by
      rw [hexp2, ← Finset.sum_product (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin n)))
        (f := fun q : Fin n × Fin n => ((starRingEnd ℂ) (f q.1)
            * Complex.exp (Complex.I * ⟪r q.1, p⟫_ℝ)
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t q.1)) : ℝ) : ℂ))
          * (f q.2 * Complex.exp (-(Complex.I * ⟪r q.2, p⟫_ℝ))
            * ((rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * t q.2)) : ℝ) : ℂ)))]
      exact Finset.sum_congr rfl fun q _ => hterm q.1 q.2
    have hstep : ∀ q : Fin n × Fin n, (starRingEnd ℂ) (f q.1) * f q.2
        * (Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
          * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
          / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
      = ((starRingEnd ℂ) (f q.1) * f q.2
          * (Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
            * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))))
        / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)) := fun q => (mul_div_assoc _ _ _).symm
    rw [Finset.sum_congr rfl (fun q _ => hstep q),
      ← Finset.sum_div, ← key, star_mul_self, one_div, inv_mul_eq_div]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]

private theorem gram_mu_integrable (d : ℕ) (hd : 2 ≤ d) {n : ℕ} (t : Fin n → ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin 3)) (ht : ∀ k, 0 < t k) (f : Fin n → ℂ)
    (q : Fin n × Fin n) :
    MeasureTheory.Integrable (fun μ : ℝ => (starRingEnd ℂ) (f q.1) * f q.2
      * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
        * (((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
          * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))) (volume.restrict (Ioi (0:ℝ))) := by
  have hU : (0:ℝ) < (t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2 := by
    have hpos : (0:ℝ) < t q.1 + t q.2 := add_pos (ht q.1) (ht q.2)
    nlinarith [hpos, sq_nonneg ‖r q.1 - r q.2‖]
  refine ⟨?_, ?_⟩
  · have hrpow : Measurable (fun μ : ℝ => (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) := by
      measurability
    have hw : Measurable (fun μ : ℝ => (π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
        * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
        * rexp (-(s * μ ^ 2))) :=
      Measurable.const_mul
        (wmeas (U := (t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2)) ((π:ℝ) / 2)
    have hcoe : Measurable (fun μ : ℝ => ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
        * (((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
          * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))) :=
      ((by measurability : Measurable (fun x : ℝ => (x : ℂ))).comp hrpow).mul
        ((by measurability : Measurable (fun x : ℝ => (x : ℂ))).comp hw)
    exact (hcoe.const_mul ((starRingEnd ℂ) (f q.1) * f q.2)).aestronglyMeasurable
  · rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hwnonneg : ∀ μ : ℝ, (0:ℝ) ≤ (π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
        * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
        * rexp (-(s * μ ^ 2)) := by
      intro μ
      refine mul_nonneg (by positivity) ?_
      exact integral_nonneg fun s => mul_nonneg
        (mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have hnorm : ∀ μ : ℝ, μ ∈ (Ioi (0:ℝ)) →
        ENNReal.ofReal ‖((starRingEnd ℂ) (f q.1) * f q.2
          * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
            * (((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
              * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
              * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)) : ℂ)‖
        = ENNReal.ofReal (‖((starRingEnd ℂ) (f q.1) * f q.2 : ℂ)‖
          * ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2))))) := by
      intro μ hμ
      have hpsi : ‖((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * (((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))‖
        = (μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) * ((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
          * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2))) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hμ).le _),
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwnonneg μ)]
      rw [norm_mul, hpsi]
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
      (fun μ hμ => hnorm μ hμ)]
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
      (fun μ hμ => ENNReal.ofReal_mul (norm_nonneg ((starRingEnd ℂ) (f q.1) * f q.2)))]
    rw [lintegral_const_mul_set (ENNReal.ofReal ‖((starRingEnd ℂ) (f q.1) * f q.2 : ℂ)‖)
      ENNReal.ofReal_ne_top]
    rw [kl_merged d hd hU]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- fd12d-4 core: the time-Gram form of the massless kernel equals the momentum-side
total square. -/
theorem kernel_gram (d : ℕ) (hd : 2 ≤ d) {n : ℕ} (t : Fin n → ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin 3)) (ht : ∀ k, 0 < t k) (f : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
        * ((((t i + t j) ^ 2 + ‖r i - r j‖ ^ 2) ^ (-(d:ℝ)) : ℝ) : ℂ))
      = ((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
          * ∫ μ in Ioi (0:ℝ), ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
            * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
              * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hgram : ∀ μ : ℝ, 0 < μ →
      (∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (starRingEnd ℂ) (f q.1) * f q.2
            * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
              * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
                * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
                * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
        = (((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
            * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
              * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro μ hμ
    have hw : ∀ q : Fin n × Fin n, ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
        * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
        * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))
        = ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
            * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
            / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)) :=
      fun q => (kl_momentum (add_pos (ht q.1) (ht q.2)) (r q.1 - r q.2) hμ).symm
    have hcomb : ∀ q : Fin n × Fin n, (starRingEnd ℂ) (f q.1) * f q.2
        * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)))
      = ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((starRingEnd ℂ) (f q.1) * f q.2 * ∫ p : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
            * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
            / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) := by
      intro q
      rw [mul_left_comm, hw q]
    calc (∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (starRingEnd ℂ) (f q.1) * f q.2
            * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
              * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
                * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
                * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
        = ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) : ℝ) : ℂ) * ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ
            (Finset.univ : Finset (Fin n)), (starRingEnd ℂ) (f q.1) * f q.2
              * ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
                * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
                / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)) := by
          rw [Finset.sum_congr rfl fun q _ => hcomb q,
            ← Finset.mul_sum ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
              (fun q : Fin n × Fin n => (starRingEnd ℂ) (f q.1) * f q.2
                * ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
                  * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
                  / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
              ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) : ℝ) : ℂ)]
      _ = ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)) : ℝ) : ℂ) * (∑ i : Fin n, ∑ j : Fin n,
            (starRingEnd ℂ) (f i) * f j * ∫ p : EuclideanSpace ℝ (Fin 3),
              Complex.exp (Complex.I * ⟪r i - r j, p⟫_ℝ)
                * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t i + t j)))
                / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) := by
          rw [Finset.sum_product (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin n)))
            (f := fun q : Fin n × Fin n => (starRingEnd ℂ) (f q.1) * f q.2
              * ∫ p : EuclideanSpace ℝ (Fin 3), Complex.exp (Complex.I * ⟪r q.1 - r q.2, p⟫_ℝ)
                * rexp (-(sqrt (‖p‖ ^ 2 + μ ^ 2) * (t q.1 + t q.2)))
                / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))]
      _ = (((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
          * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
            * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          have hpbridge : ∀ p : EuclideanSpace ℝ (Fin 3),
              ((1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) * (((‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ)) : ℂ)
              = (((1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
            intro p
            norm_num [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
          have hintbridge : ∫ p : EuclideanSpace ℝ (Fin 3),
              ((1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2))) * (((‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ)) : ℂ)
              = ((∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
                    * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpbridge),
              integral_complex_ofReal]
          rw [gram_pointwise t r ht f hμ, hintbridge, ← Complex.ofReal_mul]
  have hae : ∀ᵐ μ ∂(volume.restrict (Ioi (0:ℝ))), (∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n)), (starRingEnd ℂ) (f q.1) * f q.2
        * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
      = (((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
        * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
          * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hkey : ∀ᵐ μ ∂volume, μ ∈ (Ioi (0:ℝ)) → (∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ
        (Finset.univ : Finset (Fin n)), (starRingEnd ℂ) (f q.1) * f q.2
          * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
            * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
              * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
              * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
        = (((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ)
          * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
            * ‖(grF t r f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
      Filter.Eventually.of_forall hgram
    have hinf := Filter.eventually_inf_principal.mpr hkey
    rwa [← MeasureTheory.ae_restrict_eq (measurableSet_Ioi)] at hinf
  have hstep : ∀ q : Fin n × Fin n, (starRingEnd ℂ) (f q.1) * f q.2 * ∫ μ in Ioi (0:ℝ),
      ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
        * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
          * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)))
    = ∫ μ in Ioi (0:ℝ), (starRingEnd ℂ) (f q.1) * f q.2
      * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
        * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
          * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
          * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))) := by
    intro q
    have key : ∫ μ in Ioi (0:ℝ), (starRingEnd ℂ) (f q.1) * f q.2
        * ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)))
      = (starRingEnd ℂ) (f q.1) * f q.2 * ∫ μ in Ioi (0:ℝ),
        ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))) :=
      MeasureTheory.integral_const_mul _ (fun μ => ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ) * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹ * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s))) * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
    exact key.symm
  have hpair : ∀ i j : Fin n, (starRingEnd ℂ) (f i) * f j
      * ((((t i + t j) ^ 2 + ‖r i - r j‖ ^ 2) ^ (-(d:ℝ)) : ℝ) : ℂ)
      = ((((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)) : ℝ) : ℂ))
        * ((starRingEnd ℂ) (f i) * f j * ∫ μ in Ioi (0:ℝ),
          ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
            * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
              * rexp (-(((t i + t j) ^ 2 + ‖r i - r j‖ ^ 2) / (4 * s)))
              * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))) := by
    intro i j
    rw [kernel_momentum d hd (add_pos (ht i) (ht j)) (r i - r j), mul_left_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j,
    ← Finset.sum_product (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n)))
      (f := fun q : Fin n × Fin n => ((((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d
          * ((d - 1).factorial : ℝ)) : ℝ) : ℂ)) * ((starRingEnd ℂ) (f q.1) * f q.2
        * ∫ μ in Ioi (0:ℝ), ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ)))))),
    ← Finset.mul_sum ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
      (fun q : Fin n × Fin n => (starRingEnd ℂ) (f q.1) * f q.2
        * ∫ μ in Ioi (0:ℝ), ((((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ) : ℝ) : ℂ)
          * ((((π / 2) * ∫ s in Ioi (0:ℝ), (s ^ 2 : ℝ)⁻¹
            * rexp (-(((t q.1 + t q.2) ^ 2 + ‖r q.1 - r q.2‖ ^ 2) / (4 * s)))
            * rexp (-(s * μ ^ 2)) : ℝ) : ℂ))))
      ((((4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)) : ℝ) : ℂ))),
    Finset.sum_congr rfl fun q _ => hstep q,
    ← MeasureTheory.integral_finset_sum ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n)))
      (fun q _ => gram_mu_integrable d hd t r ht f q),
    MeasureTheory.integral_congr_ae hae,
    integral_complex_ofReal,
    ← Complex.ofReal_mul]

/-- fd12d-4 corollary: the momentum-side total square of the massless kernel's Gram
form is nonnegative. -/
theorem kernel_gram_nonneg (d : ℕ) (_hd : 2 ≤ d) {n : ℕ} (t : Fin n → ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin 3)) (_ht : ∀ k, 0 < t k) (f : Fin n → ℂ) :
    (0:ℝ) ≤ (4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
      * ∫ μ in Ioi (0:ℝ), ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
        * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
          * ‖(grF t r f μ p : ℂ)‖ ^ 2) := by
  have h1 : (0:ℝ) < ((d - 2).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h2 : (0:ℝ) < (4:ℝ) ^ d := pow_pos (show (0:ℝ) < 4 by norm_num) d
  have h3 : (0:ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h12 : (0:ℝ) < ((d - 2).factorial : ℝ) * 4 ^ d := by nlinarith
  have h123 : (0:ℝ) < ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ) := by nlinarith
  have hπ : (0:ℝ) < π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ) := by
    nlinarith [Real.pi_pos]
  have hC : (0:ℝ) ≤ 4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ)) :=
    le_of_lt (div_pos (show (0:ℝ) < 4 by norm_num) hπ)
  refine mul_nonneg hC ?_
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi ?_
  intro μ hμ
  refine mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hμ).le _) ?_
  refine MeasureTheory.integral_nonneg ?_
  intro p
  refine mul_nonneg ?_ (sq_nonneg _)
  have hμ2 : (0:ℝ) < μ ^ 2 := pow_pos (Set.mem_Ioi.mp hμ) 2
  have hsq : (0:ℝ) < ‖p‖ ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg ‖p‖, hμ2]
  have hω : (0:ℝ) < 2 * sqrt (‖p‖ ^ 2 + μ ^ 2) :=
    mul_pos (show (0:ℝ) < 2 by norm_num) (sqrt_pos.2 hsq)
  exact le_of_lt (div_pos zero_lt_one hω)

end
end DMYangMills
