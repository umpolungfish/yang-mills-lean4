module

import Judge.DeepMindFockFields

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped ComplexConjugate
open MeasureTheory Measure Real Complex YM YangMills Fin DMYangMills Filter
open Judge.FockCCR
open scoped ENNReal NNReal

namespace Judge.FockStress

/-! ### S1 (raw): the one-dimensional amplitude scaling -/

theorem exp_I_mul_norm (r : ℝ) (z : ℂ) : ‖exp (ofReal r * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The one-dimensional on-shell amplitude with our phase convention. -/
noncomputable def ft1 (g : ℝ → ℂ) (c : ℝ) : ℂ := ∫ t : ℝ, exp (ofReal c * I) * g t ∂volume

theorem ft1_zero (g : ℝ → ℂ) : ft1 g 0 = ∫ t : ℝ, g t ∂volume := by
  unfold ft1
  have h : (fun t : ℝ => exp (ofReal 0 * I) * g t) = g := funext fun t => by simp
  rw [h]

/-- Concentration scaling of the one-dimensional amplitude, `a > 0`. -/
theorem ft1_scale (g : ℝ → ℂ) (hg : Integrable g volume) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ft1 (fun t => a * g (a * t)) c = ft1 g c := by
  unfold ft1
  have hexp : ∀ t : ℝ, exp (ofReal c * I) * (a * g (a * t))
      = a * ((fun s : ℝ => exp (ofReal c * I) * g s) (a • t)) := by
    intro t
    have hsm : (fun s : ℝ => exp (ofReal c * I) * g s) (a • t)
        = exp (ofReal c * I) * g (a * t) := rfl
    rw [hsm, mul_left_comm]
  have hkey := integral_comp_smul (μ := volume)
    (fun s : ℝ => exp (ofReal c * I) * g s) a
  rw [show (Module.finrank ℝ ℝ : ℕ) = 1 from by simp,
    abs_of_pos (by rw [pow_one]; exact inv_pos.mpr ha : (0 : ℝ) < ((a : ℝ) ^ 1)⁻¹),
    pow_one] at hkey
  have hcancel : (a : ℂ) * (Complex.ofReal ((a : ℝ)⁻¹)) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt ha), Complex.ofReal_one]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_const_mul, hkey,
    Complex.real_smul, ← mul_assoc, hcancel, one_mul]

/-! ### S2: the sector multiplier of a one-particle weight -/

/-- The sector-`n` multiplier of a one-particle weight `m`. -/
noncomputable def stressWeight (m : Mom3 → ℂ) (n : ℕ) : (Fin n → Mom3) → ℂ :=
  fun p => ∑ j : Fin n, m (p j)

theorem stressWeight_succ (m : Mom3 → ℂ) (n : ℕ) (p : Fin (n + 1) → Mom3) :
    stressWeight m (n + 1) p = stressWeight m n (fun j => p j.succ) + m (p 0) := by
  show (∑ j : Fin (n + 1), m (p j))
      = (∑ j : Fin n, m (p j.succ)) + m (p 0)
  rw [Fin.sum_univ_succ, add_comm]

theorem measurable_stressWeight (m : Mom3 → ℂ) (hm : Measurable m) (n : ℕ) :
    Measurable (stressWeight m n) := by
  induction n with
  | zero =>
      have h0 : stressWeight m 0 = fun _ : Fin 0 → Mom3 => (0 : ℂ) := by
        funext p
        simp [stressWeight]
      rw [h0]
      exact measurable_const
  | succ n ih =>
      have h : stressWeight m (n + 1)
          = fun p => stressWeight m n (fun j => p j.succ) + m (p 0) :=
        funext (stressWeight_succ m n)
      rw [h]
      exact (ih.comp (measurable_pi_iff.2
          fun j => measurable_pi_apply (Fin.succ j : Fin (n + 1)))).add
        (hm.comp (measurable_pi_apply (0 : Fin (n + 1))))

theorem norm_stressWeight_le (m : Mom3 → ℂ) (C : ℝ) (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q)
    (n : ℕ) (p : Fin n → Mom3) : ‖stressWeight m n p‖ ≤ C * hamWeight n p := by
  show ‖∑ j : Fin n, m (p j)‖ ≤ _
  have hrw : hamWeight n p = ∑ j : Fin n, omega1 (p j) := rfl
  calc ‖∑ j : Fin n, m (p j)‖ ≤ ∑ j : Fin n, ‖m (p j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, (C * omega1 (p j)) := Finset.sum_le_sum fun j _ => hb _
    _ = C * ∑ j : Fin n, omega1 (p j) := (Finset.mul_sum _ _ _).symm
    _ = C * hamWeight n p := by rw [hrw]

/-! ### S2: eLpNorm scaling helpers -/

/-- `eLpNorm` of a constant multiple. -/
theorem eLpNorm_mul_const {α : Type*} [MeasurableSpace α] (f : α → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => ((c : ℝ) : ℂ) * f x) p μ = ENNReal.ofReal c * eLpNorm f p μ := by
  have hfun : (fun x => ((c : ℝ) : ℂ) * f x) = ((c : ℝ) : ℂ) • f := rfl
  rw [hfun, eLpNorm_const_smul]
  have hnorm : ‖((c : ℝ) : ℂ)‖ₑ = ENNReal.ofReal c := by
    rw [← ofReal_norm_eq_enorm, norm_ofReal_eq_abs, abs_of_nonneg hc]
  rw [hnorm]

/-- Scaling of the real weight inside a complex multiplier. -/
theorem eLpNorm_cweight_mul {α : Type*} [MeasurableSpace α] (g : α → ℝ) (f : α → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => ((c * g x : ℝ) : ℂ) * f x) p μ
      = ENNReal.ofReal c * eLpNorm (fun x => ((g x : ℝ) : ℂ) * f x) p μ := by
  have hfun : (fun x => ((c * g x : ℝ) : ℂ) * f x)
      = (fun x => ((c : ℝ) : ℂ) * (((g x : ℝ) : ℂ) * f x)) := by
    funext x
    simp only [Complex.ofReal_mul, mul_assoc]
  rw [hfun, eLpNorm_mul_const _ _ hc]

/-- Squared `eLpNorm` at exponent 2 as a lintegral. -/
theorem eLpNorm_sq {α : Type*} [MeasurableSpace α] (f : α → ℂ) (μ : Measure α) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := μ)
    (f := f) (by simp) (by simp)
  rw [show ((2 : ℝ≥0∞)).toReal = (2 : ℝ) from by simp] at h
  rw [h, ← ENNReal.rpow_mul, show ((1 : ℝ) / 2 * 2) = 1 from by norm_num, ENNReal.rpow_one]

/-! ### S2: the complex-weight second quantization -/

variable {W : ∀ n : ℕ, (Fin n → Mom3) → ℂ}

/-- `MemLp` for the sectorwise weighted function of a generator-domain vector. -/
theorem stressMemLp (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    MemLp (fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) := by
  refine ⟨(hmeas n).aestronglyMeasurable.mul
      (MeasureTheory.Lp.memLp (u n)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (eLpNorm_mono_ae (f := fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p)
    (g := fun p => ((C * hamWeight n p : ℝ) : ℂ) * ((u n : (Fin n → Mom3) → ℂ)) p)
    (Filter.Eventually.of_forall fun p => ?_)) ?_
  · rw [norm_mul, norm_mul, norm_ofReal_eq_abs,
      abs_of_nonneg (mul_nonneg hC0 (hamWeight_nonneg n p))]
    exact mul_le_mul_of_nonneg_right (hdom n p) (norm_nonneg _)
  · rw [eLpNorm_cweight_mul _ _ _ hC0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (genDom_one_nontop u hu n))

/-- The weighted sector of a generator-domain vector. -/
noncomputable def stressSector (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : YMHilb) (hu : genDomProp u) (n : ℕ) : SectorL2 n :=
  MemLp.toLp (fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p)
    (stressMemLp W hmeas C hC0 hdom u hu n)

theorem norm_stressSector_le (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    ‖stressSector W hmeas C hC0 hdom u hu n‖
      ≤ C * (eLpNorm (fun p => ((hamWeight n p : ℂ)) * ((u n : (Fin n → Mom3) → ℂ)) p) 2
        (sectorMeasure n)).toReal := by
  show ‖MemLp.toLp (fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p)
      (stressMemLp W hmeas C hC0 hdom u hu n)‖ ≤ _
  rw [Lp.norm_toLp]
  have hboundall : ∀ p : Fin n → Mom3,
      ‖W n p * ((u n : (Fin n → Mom3) → ℂ)) p‖
        ≤ ‖((C * hamWeight n p : ℝ) : ℂ) * ((u n : (Fin n → Mom3) → ℂ)) p‖ := by
    intro p
    rw [norm_mul, norm_mul, norm_ofReal_eq_abs,
      abs_of_nonneg (mul_nonneg hC0 (hamWeight_nonneg n p))]
    exact mul_le_mul_of_nonneg_right (hdom n p) (norm_nonneg _)
  have hle : eLpNorm (fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)
      ≤ ENNReal.ofReal C * eLpNorm (fun p => ((hamWeight n p : ℝ) : ℂ) *
        ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) := by
    refine le_trans (eLpNorm_mono_ae (f := fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p)
      (g := fun p => ((C * hamWeight n p : ℝ) : ℂ) * ((u n : (Fin n → Mom3) → ℂ)) p)
      (Filter.Eventually.of_forall hboundall)) ?_
    rw [eLpNorm_cweight_mul _ _ _ hC0]
  have hBu := genDom_one_nontop u hu n
  have hA : eLpNorm (fun p => W n p * ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)
      ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt hle
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hBu)))
  have hB : ENNReal.ofReal C * eLpNorm (fun p => ((hamWeight n p : ℝ) : ℂ) *
      ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) ≠ ⊤ :=
    ne_top_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hBu))
  have hC : C = (ENNReal.ofReal C).toReal := (ENNReal.toReal_ofReal hC0).symm
  rw [hC, ← ENNReal.toReal_mul]
  exact (ENNReal.toReal_le_toReal hA hB).mpr hle

theorem stressMemlp (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : YMHilb) (hu : genDomProp u) :
    Memℓp (fun n => stressSector W hmeas C hC0 hdom u hu n) 2 := by
  refine memℓp_gen (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Summable.mul_left (C * C) ((hu 1).2)))
  have h2r : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by simp
  rw [h2r, Real.rpow_natCast]
  have h1 := norm_stressSector_le W hmeas C hC0 hdom u hu n
  rw [eLpNorm_hamWeight_one u hu n] at h1
  have hx : (0 : ℝ) ≤ ‖stressSector W hmeas C hC0 hdom u hu n‖ := norm_nonneg _
  calc ‖stressSector W hmeas C hC0 hdom u hu n‖ ^ 2
      ≤ (C * (eLpNorm (fun p => ((hamWeight n p) ^ 1 : ℂ) *
        ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal) ^ 2 :=
        pow_le_pow_left₀ hx h1 2
    _ = (C * C) * (eLpNorm (fun p => ((hamWeight n p) ^ 1 : ℂ) *
        ((u n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal ^ 2 := by
        rw [mul_pow]; ring

/-- The second quantization of a bounded one-particle weight, on the generator domain. -/
noncomputable def stressVec (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : genDomain) : YMHilb :=
  ⟨fun n => stressSector W hmeas C hC0 hdom u.1 u.2 n,
    stressMemlp W hmeas C hC0 hdom u.1 u.2⟩

theorem stressVec_coeFn (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : genDomain) (n : ℕ) :
    (((stressVec W hmeas C hC0 hdom u : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => W n p * ((u.1 n : (Fin n → Mom3) → ℂ)) p :=
  MemLp.coeFn_toLp (stressMemLp W hmeas C hC0 hdom u.1 u.2 n)

/-- The weight operator preserves the generator domain. -/
theorem stressVec_dom (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u : genDomain) : stressVec W hmeas C hC0 hdom u ∈ genDomain := by
  have hu := u.2
  have hpt : ∀ (k n : ℕ), eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((stressVec W hmeas C hC0 hdom u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2
      (sectorMeasure n)
      ≤ ENNReal.ofReal C * eLpNorm (fun p => ((hamWeight n p) ^ (k + 1) : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) := by
    intro k n
    refine le_trans (b := eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (W n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)) 2 (sectorMeasure n))
      (eLpNorm_congr_ae ?_).le ?_
    · filter_upwards [stressVec_coeFn W hmeas C hC0 hdom u n] with p hp
      exact congrArg (fun z : ℂ => ((hamWeight n p) ^ k : ℂ) * z) hp
    · refine le_trans (eLpNorm_mono_ae (f := fun p =>
        ((hamWeight n p) ^ k : ℂ) * (W n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p))
        (g := fun p => ((C * hamWeight n p : ℝ) : ℂ) * (((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)) ?_) ?_
      · have hpw : ∀ p : Fin n → Mom3,
            ‖((hamWeight n p) ^ k : ℂ) * (W n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)‖
              ≤ ‖((C * hamWeight n p : ℝ) : ℂ) *
                (((hamWeight n p) ^ k : ℂ) * (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)‖ := by
          intro p
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
            norm_ofReal_eq_abs, norm_ofReal_eq_abs,
            abs_of_nonneg (mul_nonneg hC0 (hamWeight_nonneg n p)),
            abs_of_nonneg (hamWeight_nonneg n p)]
          calc hamWeight n p ^ k * (‖W n p‖ * ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖)
              ≤ hamWeight n p ^ k *
                ((C * hamWeight n p) * ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hdom n p) (norm_nonneg _))
                    (pow_nonneg (hamWeight_nonneg n p) k)
            _ = (C * hamWeight n p) *
                  (hamWeight n p ^ k * ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p‖) := by
                  ring
        exact Filter.Eventually.of_forall hpw
      · rw [eLpNorm_cweight_mul (fun p => hamWeight n p)
          (fun p => ((hamWeight n p) ^ k : ℂ) * (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p)
          C hC0 2 (sectorMeasure n)]
        exact mul_le_mul' le_rfl (eLpNorm_congr_ae
          (Filter.Eventually.of_forall fun p => by rw [← mul_assoc, ← pow_succ'])).le
  intro k
  refine ⟨fun n => ne_top_of_lt (lt_of_le_of_lt (hpt k n)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr ((hu (k + 1)).1 n)))), ?_⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Summable.mul_left (C * C) ((hu (k + 1)).2))
  have hA0 : (0 : ℝ) ≤ (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((stressVec W hmeas C hC0 hdom u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2
      (sectorMeasure n)).toReal := ENNReal.toReal_nonneg
  have h1 := (ENNReal.toReal_le_toReal
    (ne_top_of_lt (lt_of_le_of_lt (hpt k n)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr ((hu (k + 1)).1 n)))))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hu (k + 1)).1 n))).mpr (hpt k n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at h1
  calc (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((stressVec W hmeas C hC0 hdom u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2
      (sectorMeasure n)).toReal ^ 2
      ≤ (C * (eLpNorm (fun p => ((hamWeight n p) ^ (k + 1) : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal) ^ 2 :=
        pow_le_pow_left₀ hA0 h1 2
    _ = (C * C) * (eLpNorm (fun p => ((hamWeight n p) ^ (k + 1) : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal ^ 2 := by
        rw [mul_pow]; ring

/-! ### S2: the wrapped one-particle multiplier -/

/-- The second quantization of a one-particle multiplier `m` with `|m q| ≤ C * omega1 q`. -/
noncomputable def opOfMult (m : Mom3 → ℂ) (hm : Measurable m) (C : ℝ) (hC0 : 0 ≤ C)
    (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q) (u : genDomain) : YMHilb :=
  stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
    (fun n p => norm_stressWeight_le m C hb n p) u

theorem opOfMult_coeFn (m : Mom3 → ℂ) (hm : Measurable m) (C : ℝ) (hC0 : 0 ≤ C)
    (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q) (u : genDomain) (n : ℕ) :
    (((opOfMult m hm C hC0 hb u : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => (∑ j : Fin n, m (p j)) * ((u.1 n : (Fin n → Mom3) → ℂ)) p :=
  stressVec_coeFn _ _ C hC0 _ u n

/-! ### S2: identification with the weight operators -/

/-- The weight of `omega1` second-quantizes to the Hamiltonian weight operator. -/
theorem stressVec_hamWeight (u : genDomain) :
    stressVec (fun n p => ((hamWeight n p : ℝ) : ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (measurable_hamWeight n))
      1 (by norm_num)
      (fun n p => by
        rw [norm_ofReal_eq_abs, abs_of_nonneg (hamWeight_nonneg n p), one_mul])
      u = ymWeightOp hamGenWeight u := by
  refine lp.ext (funext fun n => ?_)
  rw [Lp.ext_iff]
  have hR : (((ymWeightOp hamGenWeight u : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => ((hamGenWeight.weight n p : ℂ)) *
        (((u : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ) p :=
    ymWeightVec_coeFn hamGenWeight u n
  filter_upwards [stressVec_coeFn _ _ 1 _ _ u n, hR] with p h1 h2
  rw [h1, h2]
  rfl

/-- The `i`-th momentum coordinate weight second-quantizes to the momentum weight
operator. -/
theorem stressVec_momWeight (i : Fin 3) (u : genDomain) :
    stressVec (fun n p => ((momWeight n i p : ℝ) : ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (measurable_momWeight n i))
      1 (by norm_num)
      (fun n p => by
        rw [norm_ofReal_eq_abs, one_mul]
        exact abs_momWeight_le n i p)
      u = ymWeightOp (momGenWeight i) u := by
  refine lp.ext (funext fun n => ?_)
  rw [Lp.ext_iff]
  have hR : (((ymWeightOp (momGenWeight i) u : YMHilb) n : SectorL2 n) :
      (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => ((momGenWeight i).weight n p : ℂ) *
        (((u : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ) p :=
    ymWeightVec_coeFn (momGenWeight i) u n
  filter_upwards [stressVec_coeFn _ _ 1 _ _ u n, hR] with p h1 h2
  rw [h1, h2]
  rfl

/-! ### S3: the generation core -/

/-- Strong convergence of second quantizations under pointwise multiplier convergence with
a uniform `omega1`-dominated bound. -/
theorem stressVec_tendsto (W : ℕ → ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (Wlim : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ k n, Measurable (W k n)) (hmeaslim : ∀ n, Measurable (Wlim n))
    (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ k n p, ‖W k n p‖ ≤ C * hamWeight n p)
    (hdomlim : ∀ n p, ‖Wlim n p‖ ≤ C * hamWeight n p)
    (hpt : ∀ (n : ℕ) (p : Fin n → Mom3), Tendsto (fun k => W k n p) atTop (nhds (Wlim n p)))
    (u : genDomain) :
    Tendsto (fun k => ‖stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u‖) atTop (nhds 0) := by
  have hu := u.2
  -- the pointwise difference bound
  have hsubG : ∀ (k n : ℕ) (p : Fin n → Mom3),
      ‖W k n p - Wlim n p‖ ≤ 2 * C * hamWeight n p := by
    intro k n p
    calc ‖W k n p - Wlim n p‖ ≤ ‖W k n p‖ + ‖Wlim n p‖ := norm_sub_le _ _
      _ ≤ C * hamWeight n p + C * hamWeight n p := add_le_add (hdom k n p) (hdomlim n p)
      _ = 2 * C * hamWeight n p := by ring
  -- the coeFn of the sectorwise difference
  have hcoe : ∀ (k n : ℕ),
      (⇑(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
        - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n)) :
        (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => (W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p := by
    intro k n
    rw [lp.coeFn_sub, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub
        (((stressVec (W k) (hmeas k) C hC0 (hdom k) u : YMHilb) n : SectorL2 n))
        (((stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n)),
      stressVec_coeFn (W k) (hmeas k) C hC0 (hdom k) u n,
      stressVec_coeFn Wlim hmeaslim C hC0 hdomlim u n] with p hp3 hp1 hp2
    rw [hp3, Pi.sub_apply, hp1, hp2]
    ring
  -- per-sector: the squared norm as an integral, dominated convergence in `k`
  have hsec : ∀ (k n : ℕ),
      ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
        - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2
      = ∫ p : Fin n → Mom3, ‖((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖ ^ 2
        ∂(sectorMeasure n) := by
    intro k n
    rw [norm_sq_sector]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe k n] with p hp
    rw [hp]
  have hsector : ∀ n : ℕ, Tendsto (fun k => ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2) atTop (nhds 0) := by
    intro n
    -- the dominant: squared norm of the `2C·omega1`-weighted vector
    have hmem2C : MemLp (fun x => (2 * C : ℂ) *
        (((hamWeight n x : ℝ) : ℂ) * ((u.1 n : (Fin n → Mom3) → ℂ)) x)) 2
        (sectorMeasure n) :=
      MemLp.const_mul
        (memLp_mulWeight (fun j p => hamWeight j p) (fun j => measurable_hamWeight j)
          (fun j p => by rw [abs_of_nonneg (hamWeight_nonneg j p)]) u.1 hu n)
          ((2 : ℂ) * ((C : ℝ) : ℂ))
    have h2r : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by simp
    have hb : Integrable (fun p : Fin n → Mom3 =>
        ‖(2 * C : ℂ) * (((hamWeight n p : ℝ) : ℂ) * ((u.1 n : (Fin n → Mom3) → ℂ)) p)‖ ^ 2)
        (sectorMeasure n) := by
      refine (MemLp.integrable_norm_rpow hmem2C (by simp) (by simp)).congr
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [h2r, Real.rpow_natCast]
    have hFmeas : ∀ k : ℕ, AEStronglyMeasurable
        (fun p : Fin n → Mom3 => ‖((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖
          ^ 2) (sectorMeasure n) := by
      intro k
      have hd : AEStronglyMeasurable
          (fun p : Fin n → Mom3 => ((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ))
          (sectorMeasure n) :=
        AEStronglyMeasurable.mul (((hmeas k n).sub (hmeaslim n)).aestronglyMeasurable)
          (MeasureTheory.Lp.memLp (u.1 n)).aestronglyMeasurable
      exact (continuous_pow 2).comp_aestronglyMeasurable hd.norm
    have hboundpt : ∀ (k : ℕ) (p : Fin n → Mom3),
        ‖(‖((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖ ^ 2 : ℝ)‖
          ≤ ‖(2 * C : ℂ) * (((hamWeight n p : ℝ) : ℂ) * ((u.1 n : (Fin n → Mom3) → ℂ)) p)‖ ^ 2 := by
      intro k p
      have hle : ‖W k n p - Wlim n p‖ * ‖((u.1 n : (Fin n → Mom3) → ℂ)) p‖
          ≤ (2 * C) * (hamWeight n p * ‖((u.1 n : (Fin n → Mom3) → ℂ)) p‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsubG k n p) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ ‖((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖ ^ 2),
        norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two, norm_ofReal_eq_abs,
        norm_ofReal_eq_abs, abs_of_nonneg hC0, abs_of_nonneg (hamWeight_nonneg n p)]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle 2
    have hlim : ∀ p : Fin n → Mom3,
        Tendsto (fun k => ‖((W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖ ^ 2)
          atTop (nhds (0:ℝ)) := by
      intro p
      have hc : Continuous fun z : ℂ => ‖((z - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p : ℂ)‖
          ^ 2 := by fun_prop
      have ht := (hc.tendsto (Wlim n p)).comp (hpt n p)
      simpa using ht
    have hDCT := tendsto_integral_of_dominated_convergence
      (f := fun _ => (0:ℝ))
      (fun p : Fin n → Mom3 =>
        ‖(2 * C : ℂ) * (((hamWeight n p : ℝ) : ℂ) * ((u.1 n : (Fin n → Mom3) → ℂ)) p)‖ ^ 2)
      hFmeas hb (fun k => Filter.Eventually.of_forall (hboundpt k))
      (Filter.Eventually.of_forall hlim)
    have key := hDCT.congr' (Filter.Eventually.of_forall fun k => (hsec k n).symm)
    simpa using key
  -- uniform sectorwise bound for Tannery
  have hbound : ∀ (k n : ℕ),
      ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
        - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2
      ≤ (2 * C) ^ 2 * (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
        ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal ^ 2 := by
    intro k n
    have h1 : ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
        - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖
        = ENNReal.toReal (eLpNorm (fun p => (W k n p - Wlim n p) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)) := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hcoe k n)]
    rw [h1]
    have h2 : eLpNorm (fun p => (W k n p - Wlim n p) * ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2
        (sectorMeasure n)
        ≤ ENNReal.ofReal (2 * C) * eLpNorm (fun p => ((hamWeight n p : ℂ)) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) := by
      refine le_trans (eLpNorm_mono_ae (f := fun p => (W k n p - Wlim n p) *
        ((u.1 n : (Fin n → Mom3) → ℂ)) p)
        (g := fun p => ((2 * C * hamWeight n p : ℝ) : ℂ) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) (Filter.Eventually.of_forall fun p => ?_)) ?_
      · rw [norm_mul, norm_mul, norm_ofReal_eq_abs,
          abs_of_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * C)
            (hamWeight_nonneg n p))]
        exact mul_le_mul_of_nonneg_right (hsubG k n p) (norm_nonneg _)
      · exact (eLpNorm_cweight_mul (fun p => hamWeight n p)
          (fun p => ((u.1 n : (Fin n → Mom3) → ℂ)) p) (2 * C) (by linarith) 2
          (sectorMeasure n)).le
    have h3 : ENNReal.toReal (eLpNorm (fun p => (W k n p - Wlim n p) *
        ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n))
        ≤ (2 * C) * (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal := by
      have h2t := h2
      have hB' : eLpNorm (fun p => ((hamWeight n p : ℂ)) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n) ≠ ⊤ :=
        genDom_one_nontop u hu n
      refine le_trans ((ENNReal.toReal_le_toReal
        (ne_top_of_lt (lt_of_le_of_lt h2t (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr hB'))))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB')).mpr h2t) ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 2 * C)]
    calc ENNReal.toReal (eLpNorm (fun p => (W k n p - Wlim n p) *
        ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)) ^ 2
        ≤ ((2 * C) * (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
      _ = (2 * C) ^ 2 * (eLpNorm (fun p => ((hamWeight n p : ℂ)) *
          ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2 (sectorMeasure n)).toReal ^ 2 := by
          rw [mul_pow]
  -- Tannery over sectors
  have hsum : Summable (fun n : ℕ => (2 * C) ^ 2 *
      (eLpNorm (fun p => ((hamWeight n p : ℂ)) * ((u.1 n : (Fin n → Mom3) → ℂ)) p) 2
        (sectorMeasure n)).toReal ^ 2) := by
    refine Summable.congr (Summable.mul_left ((2 * C) ^ 2) ((hu 1).2)) (fun n => ?_)
    rw [eLpNorm_hamWeight_one u hu n]
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun k n => ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2)
    (g := fun _ => (0:ℝ)) hsum (fun n => hsector n)
    (Filter.Eventually.of_forall fun k n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound k n)
  have hT' : Tendsto (fun k => ∑' n : ℕ, ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2) atTop (nhds 0) := by
    simpa using hT
  have hnormsq : ∀ k : ℕ, ‖stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u‖ ^ 2
      = ∑' n : ℕ, ‖(((stressVec (W k) (hmeas k) C hC0 (hdom k) u
        - stressVec Wlim hmeaslim C hC0 hdomlim u : YMHilb) n : SectorL2 n))‖ ^ 2 := by
    intro k
    have h2r : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by simp
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp)
      (stressVec (W k) (hmeas k) C hC0 (hdom k) u - stressVec Wlim hmeaslim C hC0 hdomlim u)
    rw [h2r] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have hsqt : Tendsto (fun k => ‖stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u‖ ^ 2) atTop (nhds 0) :=
    hT'.congr' (Filter.Eventually.of_forall fun k => (hnormsq k).symm)
  have hkey := (Real.continuous_sqrt.tendsto 0).comp hsqt
  have hkey' : Tendsto (fun k => √(‖stressVec (W k) (hmeas k) C hC0 (hdom k) u
      - stressVec Wlim hmeaslim C hC0 hdomlim u‖ ^ 2)) atTop (nhds 0) := by
    simpa [Function.comp_def] using hkey
  exact hkey'.congr' (Filter.Eventually.of_forall fun k =>
    Real.sqrt_sq (norm_nonneg _))

/-! ### S4: the on-shell 4-momentum -/

theorem omega1_ne_zero (q : Mom3) : omega1 q ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (one_le_omega1 q))

/-- The on-shell 4-momentum: energy for `μ = 0`, spatial coordinates otherwise. -/
noncomputable def mom4 (μ : Fin 4) : Mom3 → ℝ :=
  Fin.cases omega1 (fun i q => WithLp.ofLp q i) μ

theorem mom4_zero (q : Mom3) : mom4 0 q = omega1 q := rfl

theorem mom4_succ (i : Fin 3) (q : Mom3) : mom4 (i.succ) q = WithLp.ofLp q i := rfl

theorem abs_mom4_le (μ : Fin 4) (q : Mom3) : |mom4 μ q| ≤ omega1 q := by
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
  · exact le_of_eq (abs_of_nonneg (omega1_nonneg q))
  · exact abs_coord_le_omega1 q i

theorem measurable_mom4 (μ : Fin 4) : Measurable (mom4 μ) := by
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
  · exact measurable_omega1
  · exact measurable_coord i

theorem massShell_coord_sum (q : Mom3) :
    ∑ i : Fin 3, (WithLp.ofLp q i) ^ 2 = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin 3) q]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- The mass-shell identity: the Minkowski norm of the on-shell 4-momentum is `1`. -/
theorem massShell (q : Mom3) : ∑ μ : Fin 4, dd μ * (mom4 μ q) ^ 2 = 1 := by
  have hE : (omega1 q) ^ 2 = ‖q‖ ^ 2 + 1 := by
    rw [omega1, Real.sq_sqrt (by positivity)]
  rw [Fin.sum_univ_succ]
  simp only [mom4_zero, mom4_succ, dd_zero, dd_succ, neg_one_mul, Finset.sum_neg_distrib]
  rw [massShell_coord_sum q, hE]
  linarith

/-! ### S5: the smeared stress-tensor multipliers -/

/-- The smeared stress-tensor multiplier `m_{μν,f}(q) = p_μ(q) p_ν(q) / ω(q) · F(q)`. -/
noncomputable def stressMult (μ ν : Fin 4) (F : Mom3 → ℂ) (q : Mom3) : ℂ :=
  Complex.ofReal (mom4 μ q) * Complex.ofReal (mom4 ν q) / Complex.ofReal (omega1 q)
    * F q

theorem stressMult_symm (μ ν : Fin 4) (F : Mom3 → ℂ) :
    stressMult μ ν F = stressMult ν μ F := by
  funext q
  simp only [stressMult]
  ring

theorem measurable_stressMult (μ ν : Fin 4) {F : Mom3 → ℂ} (hF : Measurable F) :
    Measurable (stressMult μ ν F) := by
  unfold stressMult
  exact (((Complex.continuous_ofReal.measurable.comp (measurable_mom4 μ)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_mom4 ν))).div
      (Complex.continuous_ofReal.measurable.comp measurable_omega1)).mul hF

theorem norm_stressMult_le (μ ν : Fin 4) (F : Mom3 → ℂ) (hF : ∀ q : Mom3, ‖F q‖ ≤ 1)
    (q : Mom3) : ‖stressMult μ ν F q‖ ≤ omega1 q := by
  simp only [stressMult]
  have hpos : (0:ℝ) < omega1 q := lt_of_lt_of_le (by norm_num) (one_le_omega1 q)
  have hww : 0 ≤ omega1 q * omega1 q := mul_nonneg (omega1_nonneg q) (omega1_nonneg q)
  rw [norm_mul, norm_div, norm_mul, norm_ofReal_eq_abs, norm_ofReal_eq_abs,
    norm_ofReal_eq_abs, abs_of_nonneg (omega1_nonneg q),
    div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h1 : (omega1 q * omega1 q) * ‖F q‖ ≤ omega1 q * omega1 q := by
    refine le_trans (mul_le_mul_of_nonneg_left (hF q) hww) ?_
    rw [mul_one]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (abs_mom4_le μ q) (abs_mom4_le ν q) (abs_nonneg _) (omega1_nonneg q))
    (norm_nonneg (F q))) h1

theorem stressMult_00 (F : Mom3 → ℂ) (q : Mom3) :
    stressMult 0 0 F q = Complex.ofReal (omega1 q) * F q := by
  have hw : Complex.ofReal (omega1 q) ≠ 0 := by
    intro h
    exact omega1_ne_zero q (Complex.ofReal_eq_zero.mp h)
  unfold stressMult
  rw [mom4_zero, mul_div_cancel_right₀ (Complex.ofReal (omega1 q)) hw]

theorem stressMult_0succ (i : Fin 3) (F : Mom3 → ℂ) (q : Mom3) :
    stressMult 0 (i.succ) F q
      = Complex.ofReal (WithLp.ofLp q i) * F q := by
  have hw : Complex.ofReal (omega1 q) ≠ 0 := by
    intro h
    exact omega1_ne_zero q (Complex.ofReal_eq_zero.mp h)
  unfold stressMult
  rw [mom4_zero, mom4_succ, mul_div_cancel_left₀ (Complex.ofReal (WithLp.ofLp q i)) hw]

theorem opOfMult_congr {m m' : Mom3 → ℂ} (hmeas : Measurable m) (hmeas' : Measurable m')
    (C : ℝ) (hC0 : 0 ≤ C) (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q)
    (hb' : ∀ q : Mom3, ‖m' q‖ ≤ C * omega1 q) (hmm : m = m') (u : genDomain) :
    opOfMult m hmeas C hC0 hb u = opOfMult m' hmeas' C hC0 hb' u := by
  subst hmm
  rfl

/-- The smeared stress tensor is symmetric: `T_{μν} = T_{νμ}` as second quantizations. -/
theorem stressOp_symm (μ ν : Fin 4) (F : Mom3 → ℂ) (hF : Measurable F)
    (hF1 : ∀ q : Mom3, ‖F q‖ ≤ 1) (u : genDomain) :
    opOfMult (stressMult μ ν F) (measurable_stressMult μ ν hF) 1 (by norm_num)
      (fun q => by simpa using norm_stressMult_le μ ν F hF1 q) u
    = opOfMult (stressMult ν μ F) (measurable_stressMult ν μ hF) 1 (by norm_num)
      (fun q => by simpa using norm_stressMult_le ν μ F hF1 q) u := by
  refine opOfMult_congr _ _ 1 _ _ _ ?_ u
  exact stressMult_symm μ ν F

/-- Tendsto commutes with finite sums over a fixed index set. -/
theorem tendsto_finset_sum {N : ℕ} {f : ℕ → Fin N → ℂ} {g : Fin N → ℂ}
    (h : ∀ i : Fin N, Tendsto (fun k => f k i) atTop (nhds (g i))) (s : Finset (Fin N)) :
    Tendsto (fun k => ∑ i ∈ s, f k i) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
      have h1 : Tendsto (fun k => f k a + ∑ i ∈ s, f k i) atTop
          (nhds (g a + ∑ i ∈ s, g i)) := (h a).add ih
      simpa [Finset.sum_insert has] using h1

/-! ### S6: generation of the Hamiltonian and momentum by the smeared `T₀₀`, `T₀ᵢ` -/

/-- The smeared `T₀₀` cutoff sequence: second quantizations of the amplitude-weighted
energy multiplier. -/
noncomputable def T00seq (F : ℕ → Mom3 → ℂ) (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1)
    (hFm : ∀ k, Measurable (F k)) (k : ℕ) (u : genDomain) : YMHilb :=
  opOfMult (stressMult 0 0 (F k)) (measurable_stressMult 0 0 (hFm k)) 1 (by norm_num)
    (fun q => by simpa using norm_stressMult_le 0 0 (F k) (hFb k) q) u

/-- The smeared `T₀₀` with cutoff amplitudes converging pointwise to `1` generates the
Hamiltonian on `genDomain`. -/
theorem T00seq_generates (F : ℕ → Mom3 → ℂ) (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1)
    (hFm : ∀ k, Measurable (F k))
    (hFpt : ∀ q : Mom3, Tendsto (fun k => F k q) atTop (nhds (1 : ℂ)))
    (u : genDomain) :
    Tendsto (fun k => T00seq F hFb hFm k u) atTop (nhds (ymHamiltonian u)) := by
  have hpt : ∀ (n : ℕ) (p : Fin n → Mom3),
      Tendsto (fun k => stressWeight (stressMult 0 0 (F k)) n p)
        atTop (nhds (((hamWeight n p : ℝ) : ℂ))) := by
    intro n p
    have hsm : ∀ (k : ℕ) (q : Mom3),
        stressMult 0 0 (F k) q = Complex.ofReal (omega1 q) * F k q := fun k q => by
      rw [stressMult_00]
    have hhw : hamWeight n p = ∑ j : Fin n, omega1 (p j) := rfl
    show Tendsto (fun k => ∑ j : Fin n, stressMult 0 0 (F k) (p j)) atTop
      (nhds (((hamWeight n p : ℝ) : ℂ)))
    rw [funext fun k => Finset.sum_congr rfl fun j _ => hsm k (p j),
      show (((hamWeight n p : ℝ) : ℂ)) = ∑ j : Fin n, Complex.ofReal (omega1 (p j)) from by
        rw [hhw]
        exact map_sum Complex.ofRealHom _ _]
    have hconv : ∀ j : Fin n, Tendsto (fun k => Complex.ofReal (omega1 (p j)) * F k (p j))
        atTop (nhds (Complex.ofReal (omega1 (p j)))) := fun j => by
      have h0 := (tendsto_const_nhds.mul (hFpt (p j)) : Tendsto (fun k =>
        Complex.ofReal (omega1 (p j)) * F k (p j)) atTop
        (nhds (Complex.ofReal (omega1 (p j)) * 1)))
      rwa [mul_one] at h0
    exact tendsto_finset_sum hconv Finset.univ
  have hcore := stressVec_tendsto
    (W := fun k n => stressWeight (stressMult 0 0 (F k)) n)
    (Wlim := fun n p => ((hamWeight n p : ℝ) : ℂ))
    (hmeas := fun k n => measurable_stressWeight _ (measurable_stressMult 0 0 (hFm k)) n)
    (hmeaslim := fun n => Complex.continuous_ofReal.measurable.comp (measurable_hamWeight n))
    1 (by norm_num)
    (hdom := fun k n p => norm_stressWeight_le _ 1
      (fun q => by simpa using norm_stressMult_le 0 0 (F k) (hFb k) q) n p)
    (hdomlim := fun n p => by
      rw [norm_ofReal_eq_abs, abs_of_nonneg (hamWeight_nonneg n p), one_mul])
    (hpt := hpt) u
  have hlim := stressVec_hamWeight u
  rw [hlim] at hcore
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hcore.congr' (Filter.Eventually.of_forall fun k => rfl)

/-- The smeared `T₀ᵢ` cutoff sequence: second quantizations of the amplitude-weighted
momentum-coordinate multiplier. -/
noncomputable def T0iseq (i : Fin 3) (F : ℕ → Mom3 → ℂ)
    (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1) (hFm : ∀ k, Measurable (F k)) (k : ℕ)
    (u : genDomain) : YMHilb :=
  opOfMult (stressMult 0 (i.succ) (F k)) (measurable_stressMult 0 (i.succ) (hFm k)) 1
    (by norm_num)
    (fun q => by simpa using norm_stressMult_le 0 (i.succ) (F k) (hFb k) q) u

/-- The smeared `T₀ᵢ` with cutoff amplitudes converging pointwise to `1` generates the
`i`-th momentum operator on `genDomain`. -/
theorem T0iseq_generates (i : Fin 3) (F : ℕ → Mom3 → ℂ) (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1)
    (hFm : ∀ k, Measurable (F k))
    (hFpt : ∀ q : Mom3, Tendsto (fun k => F k q) atTop (nhds (1 : ℂ)))
    (u : genDomain) :
    Tendsto (fun k => T0iseq i F hFb hFm k u) atTop (nhds (ymMomentum i u)) := by
  have hpt : ∀ (n : ℕ) (p : Fin n → Mom3),
      Tendsto (fun k => stressWeight (stressMult 0 (i.succ) (F k)) n p)
        atTop (nhds (((momWeight n i p : ℝ) : ℂ))) := by
    intro n p
    have hsm : ∀ (k : ℕ) (q : Mom3),
        stressMult 0 (i.succ) (F k) q
          = Complex.ofReal (WithLp.ofLp q i) * F k q := fun k q => by
      rw [stressMult_0succ]
    have hmw : momWeight n i p = ∑ j : Fin n, WithLp.ofLp (p j) i := rfl
    show Tendsto (fun k => ∑ j : Fin n, stressMult 0 (i.succ) (F k) (p j)) atTop
      (nhds (((momWeight n i p : ℝ) : ℂ)))
    rw [funext fun k => Finset.sum_congr rfl fun j _ => hsm k (p j),
      show (((momWeight n i p : ℝ) : ℂ))
        = ∑ j : Fin n, Complex.ofReal (WithLp.ofLp (p j) i) from by
        rw [hmw]
        exact map_sum Complex.ofRealHom _ _]
    have hconv : ∀ j : Fin n,
        Tendsto (fun k => Complex.ofReal (WithLp.ofLp (p j) i) * F k (p j))
        atTop (nhds (Complex.ofReal (WithLp.ofLp (p j) i))) := fun j => by
      have h0 := (tendsto_const_nhds.mul (hFpt (p j)) : Tendsto (fun k =>
        Complex.ofReal (WithLp.ofLp (p j) i) * F k (p j)) atTop
        (nhds (Complex.ofReal (WithLp.ofLp (p j) i) * 1)))
      rwa [mul_one] at h0
    exact tendsto_finset_sum hconv Finset.univ
  have hcore := stressVec_tendsto
    (W := fun k n => stressWeight (stressMult 0 (i.succ) (F k)) n)
    (Wlim := fun n p => ((momWeight n i p : ℝ) : ℂ))
    (hmeas := fun k n => measurable_stressWeight _
      (measurable_stressMult 0 (i.succ) (hFm k)) n)
    (hmeaslim := fun n => Complex.continuous_ofReal.measurable.comp (measurable_momWeight n i))
    1 (by norm_num)
    (hdom := fun k n p => norm_stressWeight_le _ 1
      (fun q => by simpa using norm_stressMult_le 0 (i.succ) (F k) (hFb k) q) n p)
    (hdomlim := fun n p => by
      rw [norm_ofReal_eq_abs, one_mul]
      exact abs_momWeight_le n i p)
    (hpt := hpt) u
  have hlim := stressVec_momWeight i u
  rw [hlim] at hcore
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hcore.congr' (Filter.Eventually.of_forall fun k => rfl)

/-! ### S7: the conservation identity for the trace-corrected multiplier -/

/-- The improved (trace-corrected) stress multiplier, conserved on the mass shell:
`m^{imp}_{μν,f}(q) = (p_μ(q) p_ν(q) - δ_{μν} η_{μμ}) / ω(q) · F(q)`. -/
noncomputable def stressMultImp (μ ν : Fin 4) (F : Mom3 → ℂ) (q : Mom3) : ℂ :=
  (Complex.ofReal (mom4 μ q) * Complex.ofReal (mom4 ν q)
      - (if μ = ν then Complex.ofReal (dd μ) else 0)) / Complex.ofReal (omega1 q)
    * F q

/-- The smeared stress tensor with the trace correction is conserved: the Minkowski
divergence of the multipliers vanishes identically on the mass shell. -/
theorem stressMultImp_conserved (ν : Fin 4) (F : Mom3 → ℂ) (q : Mom3) :
    ∑ μ : Fin 4, (dd μ * Complex.ofReal (mom4 μ q)) * stressMultImp μ ν F q = 0 := by
  have hw : Complex.ofReal (omega1 q) ≠ 0 := by
    intro h
    exact omega1_ne_zero q (Complex.ofReal_eq_zero.mp h)
  have hterm : ∀ μ : Fin 4, (dd μ * Complex.ofReal (mom4 μ q)) * stressMultImp μ ν F q
      = F q / Complex.ofReal (omega1 q)
        * (Complex.ofReal (mom4 ν q) * (dd μ * (Complex.ofReal (mom4 μ q)) ^ 2)
          - dd μ * Complex.ofReal (mom4 μ q)
            * (if μ = ν then Complex.ofReal (dd μ) else 0)) := by
    intro μ
    simp only [stressMultImp]
    rw [div_mul_eq_mul_div, mul_div_assoc']
    ring
  have h1 : ∑ μ : Fin 4, dd μ * (Complex.ofReal (mom4 μ q)) ^ 2 = 1 := by
    have hper : ∀ μ : Fin 4, dd μ * (Complex.ofReal (mom4 μ q)) ^ 2
        = Complex.ofReal (dd μ * (mom4 μ q) ^ 2) := by
      intro μ
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
    have hshift : ∑ μ : Fin 4, dd μ * (Complex.ofReal (mom4 μ q)) ^ 2
        = Complex.ofReal (∑ μ : Fin 4, dd μ * (mom4 μ q) ^ 2) :=
      Eq.trans (Finset.sum_congr rfl fun μ _ => hper μ)
        (map_sum Complex.ofRealHom (fun μ => dd μ * (mom4 μ q) ^ 2) Finset.univ).symm
    rw [hshift, massShell q, Complex.ofReal_one]
  have h2 : ∑ μ : Fin 4, dd μ * Complex.ofReal (mom4 μ q)
      * (if μ = ν then Complex.ofReal (dd μ) else 0)
      = dd ν * Complex.ofReal (mom4 ν q) * Complex.ofReal (dd ν) := by
    simp [Finset.sum_ite_eq']
  have hmain : ∑ μ : Fin 4, (Complex.ofReal (mom4 ν q)
      * (dd μ * (Complex.ofReal (mom4 μ q)) ^ 2)
      - dd μ * Complex.ofReal (mom4 μ q)
        * (if μ = ν then Complex.ofReal (dd μ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    rcases Fin.eq_zero_or_eq_succ ν with rfl | ⟨j, rfl⟩
    · simp [dd_zero]
    · simp [dd_succ]
  rw [Finset.sum_congr rfl (fun μ _ => hterm μ), ← Finset.mul_sum, hmain, mul_zero]

/-! ### S8: linearity and the record-shaped domain endomorphisms -/

/-- `stressVec` is additive in the vector. -/
theorem stressVec_add (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (u v : genDomain) :
    stressVec W hmeas C hC0 hdom (u + v)
      = stressVec W hmeas C hC0 hdom u + stressVec W hmeas C hC0 hdom v := by
  refine lp.ext (funext fun n => ?_)
  rw [Lp.ext_iff]
  have hsec : (((stressVec W hmeas C hC0 hdom (u + v) : YMHilb) n : SectorL2 n) :
      (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => (W n p * ((u.1 n : (Fin n → Mom3) → ℂ)) p
        + W n p * ((v.1 n : (Fin n → Mom3) → ℂ)) p) := by
    have h1 : (((stressVec W hmeas C hC0 hdom (u + v) : YMHilb) n : SectorL2 n) :
        (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => W n p * (((u + v).1 n : SectorL2 n) :
          (Fin n → Mom3) → ℂ) p :=
      stressVec_coeFn W hmeas C hC0 hdom (u + v) n
    have hadd : ((u + v).1 : YMHilb) n = u.1 n + v.1 n := by
      rw [show ((u + v).1 : YMHilb) = u.1 + v.1 from rfl, lp.coeFn_add]
      rfl
    have h2 : ((((u + v).1 : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => ((u.1 n : (Fin n → Mom3) → ℂ)) p
          + ((v.1 n : (Fin n → Mom3) → ℂ)) p := by
      rw [hadd]
      exact Lp.coeFn_add (u.1 n) (v.1 n)
    calc (((stressVec W hmeas C hC0 hdom (u + v) : YMHilb) n : SectorL2 n) :
        (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => W n p * (((u + v).1 n : SectorL2 n) :
          (Fin n → Mom3) → ℂ) p := h1
      _ =ᵐ[sectorMeasure n] fun p => W n p * (((u.1 n : (Fin n → Mom3) → ℂ)) p
          + ((v.1 n : (Fin n → Mom3) → ℂ)) p) := by
          filter_upwards [h2] with p hp
          rw [hp]
      _ =ᵐ[sectorMeasure n] fun p => (W n p * ((u.1 n : (Fin n → Mom3) → ℂ)) p
          + W n p * ((v.1 n : (Fin n → Mom3) → ℂ)) p) :=
          Filter.Eventually.of_forall fun p => mul_add _ _ _
  show (((stressVec W hmeas C hC0 hdom (u + v) : YMHilb) n : SectorL2 n) :
      (Fin n → Mom3) → ℂ)
    =ᶠ[ae (sectorMeasure n)]
    (((((stressVec W hmeas C hC0 hdom u : YMHilb) n : SectorL2 n)
          + ((stressVec W hmeas C hC0 hdom v : YMHilb) n : SectorL2 n) : SectorL2 n) :
      (Fin n → Mom3) → ℂ))
  refine hsec.trans (Filter.EventuallyEq.symm ?_)
  filter_upwards [stressVec_coeFn W hmeas C hC0 hdom u n,
    stressVec_coeFn W hmeas C hC0 hdom v n,
    Lp.coeFn_add ((stressVec W hmeas C hC0 hdom u : YMHilb) n)
      ((stressVec W hmeas C hC0 hdom v : YMHilb) n)] with p h2 h3 hp
  rw [hp, Pi.add_apply, ← h2, ← h3]

/-- `stressVec` is homogeneous in the vector. -/
theorem stressVec_smul (W : ∀ n : ℕ, (Fin n → Mom3) → ℂ)
    (hmeas : ∀ n, Measurable (W n)) (C : ℝ) (hC0 : 0 ≤ C)
    (hdom : ∀ (n : ℕ) (p : Fin n → Mom3), ‖W n p‖ ≤ C * hamWeight n p)
    (c : ℂ) (u : genDomain) :
    stressVec W hmeas C hC0 hdom (c • u) = c • stressVec W hmeas C hC0 hdom u := by
  refine lp.ext (funext fun n => ?_)
  rw [Lp.ext_iff]
  have hsec : (((stressVec W hmeas C hC0 hdom (c • u) : YMHilb) n : SectorL2 n) :
      (Fin n → Mom3) → ℂ)
      =ᵐ[sectorMeasure n] fun p => c • (W n p * ((u.1 n : (Fin n → Mom3) → ℂ)) p) := by
    have h1 : (((stressVec W hmeas C hC0 hdom (c • u) : YMHilb) n : SectorL2 n) :
        (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => W n p * (((c • u).1 n : SectorL2 n) :
          (Fin n → Mom3) → ℂ) p :=
      stressVec_coeFn W hmeas C hC0 hdom (c • u) n
    have hsmul : ((c • u).1 : YMHilb) n = c • (u.1 n) := by
      rw [show ((c • u).1 : YMHilb) = c • u.1 from rfl, lp.coeFn_smul]
      rfl
    have h2 : ((((c • u).1 : YMHilb) n : SectorL2 n) : (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => c • ((u.1 n : (Fin n → Mom3) → ℂ)) p := by
      rw [hsmul]
      exact Lp.coeFn_smul c (u.1 n)
    calc (((stressVec W hmeas C hC0 hdom (c • u) : YMHilb) n : SectorL2 n) :
        (Fin n → Mom3) → ℂ)
        =ᵐ[sectorMeasure n] fun p => W n p * (((c • u).1 n : SectorL2 n) :
          (Fin n → Mom3) → ℂ) p := h1
      _ =ᵐ[sectorMeasure n] fun p => W n p * (c • ((u.1 n : (Fin n → Mom3) → ℂ)) p) := by
          filter_upwards [h2] with p hp
          rw [hp]
      _ =ᵐ[sectorMeasure n] fun p => c • (W n p * ((u.1 n : (Fin n → Mom3) → ℂ)) p) :=
          Filter.Eventually.of_forall fun p => mul_smul_comm _ _ _
  show (((stressVec W hmeas C hC0 hdom (c • u) : YMHilb) n : SectorL2 n) :
      (Fin n → Mom3) → ℂ)
    =ᶠ[ae (sectorMeasure n)]
    (((c • ((stressVec W hmeas C hC0 hdom u : YMHilb) n : SectorL2 n) : SectorL2 n) :
      (Fin n → Mom3) → ℂ))
  refine hsec.trans (Filter.EventuallyEq.symm ?_)
  filter_upwards [stressVec_coeFn W hmeas C hC0 hdom u n,
    Lp.coeFn_smul c ((stressVec W hmeas C hC0 hdom u : YMHilb) n)] with p h3 hp
  rw [hp, Pi.smul_apply, ← h3]

/-- `opOfMult` is additive in the vector. -/
theorem opOfMult_add (m : Mom3 → ℂ) (hm : Measurable m) (C : ℝ) (hC0 : 0 ≤ C)
    (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q) (u v : genDomain) :
    opOfMult m hm C hC0 hb (u + v) = opOfMult m hm C hC0 hb u + opOfMult m hm C hC0 hb v := by
  show stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
    (fun n p => norm_stressWeight_le m C hb n p) (u + v)
    = stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
      (fun n p => norm_stressWeight_le m C hb n p) u
    + stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
      (fun n p => norm_stressWeight_le m C hb n p) v
  exact stressVec_add _ _ _ _ _ u v

/-- `opOfMult` is homogeneous in the vector. -/
theorem opOfMult_smul (m : Mom3 → ℂ) (hm : Measurable m) (C : ℝ) (hC0 : 0 ≤ C)
    (hb : ∀ q : Mom3, ‖m q‖ ≤ C * omega1 q) (c : ℂ) (u : genDomain) :
    opOfMult m hm C hC0 hb (c • u) = c • opOfMult m hm C hC0 hb u := by
  show stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
    (fun n p => norm_stressWeight_le m C hb n p) (c • u)
    = c • stressVec (fun n => stressWeight m n) (fun n => measurable_stressWeight m hm n) C hC0
      (fun n p => norm_stressWeight_le m C hb n p) u
  exact stressVec_smul _ _ _ _ _ c u

/-- The smeared stress-energy operator `T_{μν}(F)` on the Fock generator domain: the
second quantization of the amplitude-weighted multiplier, as an endomorphism of
`genDomain`. -/
noncomputable def fockStress (μ ν : Fin 4) (F : Mom3 → ℂ) (hF1 : ∀ q : Mom3, ‖F q‖ ≤ 1)
    (hFm : Measurable F) : genDomain →ₗ[ℂ] genDomain where
  toFun u := ⟨opOfMult (stressMult μ ν F) (measurable_stressMult μ ν hFm) 1 (by norm_num)
    (fun q => by simpa using norm_stressMult_le μ ν F hF1 q) u,
    stressVec_dom _ _ 1 _ _ u⟩
  map_add' u v := by
    have h := opOfMult_add (stressMult μ ν F) (measurable_stressMult μ ν hFm) 1
      (by norm_num) (fun q => by simpa using norm_stressMult_le μ ν F hF1 q) u v
    exact Subtype.ext h
  map_smul' c u := by
    have h := opOfMult_smul (stressMult μ ν F) (measurable_stressMult μ ν hFm) 1
      (by norm_num) (fun q => by simpa using norm_stressMult_le μ ν F hF1 q) c u
    exact Subtype.ext h

/-- The smeared stress tensor is symmetric as a domain endomorphism. -/
theorem fockStress_symm (μ ν : Fin 4) (F : Mom3 → ℂ) (hF1 : ∀ q : Mom3, ‖F q‖ ≤ 1)
    (hFm : Measurable F) :
    fockStress μ ν F hF1 hFm = fockStress ν μ F hF1 hFm := by
  refine LinearMap.ext fun u => Subtype.ext ?_
  exact stressOp_symm μ ν F hFm hF1 u

/-- The smeared `T₀₀` amplitude cutoff sequence converges to the Hamiltonian as domain
endomorphisms. -/
theorem fockStress_generate_hamiltonian (F : ℕ → Mom3 → ℂ)
    (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1) (hFm : ∀ k, Measurable (F k))
    (hFpt : ∀ q : Mom3, Tendsto (fun k => F k q) atTop (nhds (1 : ℂ)))
    (u : genDomain) :
    Tendsto (fun k => ((fockStress 0 0 (F k) (hFb k) (hFm k) u : genDomain) : YMHilb))
      atTop (nhds (ymHamiltonian u)) :=
  T00seq_generates F hFb hFm hFpt u

/-- The smeared `T₀ᵢ` amplitude cutoff sequence converges to the `i`-th momentum
operator as domain endomorphisms. -/
theorem fockStress_generate_momentum (i : Fin 3) (F : ℕ → Mom3 → ℂ)
    (hFb : ∀ (k : ℕ) (q : Mom3), ‖F k q‖ ≤ 1) (hFm : ∀ k, Measurable (F k))
    (hFpt : ∀ q : Mom3, Tendsto (fun k => F k q) atTop (nhds (1 : ℂ)))
    (u : genDomain) :
    Tendsto (fun k => ((fockStress 0 (i.succ) (F k) (hFb k) (hFm k) u : genDomain) : YMHilb))
      atTop (nhds (ymMomentum i u)) :=
  T0iseq_generates i F hFb hFm hFpt u

end Judge.FockStress
