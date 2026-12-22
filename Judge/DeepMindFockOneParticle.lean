module

import Imscribing.YangMills.Core
import Imscribing.YangMills.YMFock

/-!
# On-shell Fourier amplitudes for the Fock field layer

First seed module of the free-field core (construction spec in the session
scratchpad `judge-field-core-spec.md`, charter in `Judge/BRIDGE_MAPPING.md`).

The one-particle amplitudes that index the creation and annihilation parts of the
smeared fields are the Schwartz Fourier transforms restricted to the mass shell
`p(q) = (omega1 q, q)` under the Minkowski pairing. Conventions fixed here:

* `minkPair u v = u₀v₀ - u₁v₁ - u₂v₂ - u₃v₃` (signature `(1, -1, -1, -1)`);
* `p4 q` is the on-shell momentum covector;
* `shAmp f q = ∫ x, e^{p(q)·x · i} f x` is the positive-frequency shell amplitude;
* `shAmp_norm_eq` : the phase has modulus one;
* `shAmp_integrable`, `shAmp_le_l1` : the amplitude is an L¹-type functional of `f`;
* `shAmpIntegrand_measurable` : joint measurability for Fubini against
  `shellMeasure × volume` in the two-point compatibility.
-/

namespace Judge.FockOneParticle

open MeasureTheory Real Complex YM YangMills

/-- Minkowski pairing on `Fin 4 → ℝ` with signature `(1, -1, -1, -1)`. -/
noncomputable def minkPair (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - ∑ i : Fin 3, u i.succ * v i.succ

theorem continuous_minkPair :
    Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => minkPair p.1 p.2) := by
  unfold minkPair
  have h0 : Continuous
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 0 * p.2 0) :=
    ((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply 0).comp continuous_snd)
  have hsum : Continuous
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        ∑ i : Fin 3, p.1 i.succ * p.2 i.succ) :=
    continuous_finset_sum Finset.univ fun i _ =>
      ((continuous_apply i.succ).comp continuous_fst).mul
        ((continuous_apply i.succ).comp continuous_snd)
  exact h0.sub hsum

/-- The on-shell momentum covector `p(q) = (ω(q), q)`. -/
noncomputable def p4 (q : Mom3) : Fin 4 → ℝ :=
  fun i =>
    if h : i.val = 0 then omega1 q
    else WithLp.ofLp q ⟨i.val - 1, by have := i.isLt; omega⟩

theorem p4_zero_coord (q : Mom3) : p4 q 0 = omega1 q := by
  unfold p4
  simp

theorem p4_succ_coord (q : Mom3) (i : Fin 3) : p4 q i.succ = WithLp.ofLp q i := by
  unfold p4
  have h : ¬((i.succ : Fin 4).val = 0) := by simp
  rw [dif_neg h]
  rfl

theorem p4_continuous : Continuous p4 := by
  unfold p4
  apply continuous_pi
  intro i
  by_cases h : i.val = 0
  · simp only [dif_pos h]
    exact continuous_omega1
  · simp only [dif_neg h]
    exact (continuous_apply (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin 3)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))

theorem minkPair_p4_snd_continuous :
    Continuous (fun p : Mom3 × (Fin 4 → ℝ) => minkPair (p4 p.1) p.2) :=
  continuous_minkPair.comp
    ((p4_continuous.comp continuous_fst).prodMk continuous_snd)

/-- The positive-frequency shell amplitude of a Schwartz test function. -/
noncomputable def shAmp (f : SchwartzMap Space4 ℂ) (q : Mom3) : ℂ :=
  ∫ x : Space4, exp (ofReal (minkPair (p4 q) x) * I) * f x ∂volume

theorem shAmp_integrand_continuous (f : SchwartzMap Space4 ℂ) (q : Mom3) :
    Continuous (fun x : Space4 => exp (ofReal (minkPair (p4 q) x) * I) * f x) := by
  have hT : Continuous (fun x : Space4 => (p4 q, x)) :=
    continuous_const.prodMk continuous_id
  have h1 : Continuous (fun x : Space4 => minkPair (p4 q) x) :=
    continuous_minkPair.comp hT
  exact (Complex.continuous_exp.comp
    ((continuous_ofReal.comp h1).mul continuous_const)).mul f.continuous

theorem shAmp_norm_eq (f : SchwartzMap Space4 ℂ) (q : Mom3) (x : Space4) :
    ‖exp (ofReal (minkPair (p4 q) x) * I) * f x‖ = ‖f x‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem shAmpIntegrand_measurable (f : SchwartzMap Space4 ℂ) :
    Measurable (fun p : Mom3 × Space4 =>
      exp (ofReal (minkPair (p4 p.1) p.2) * I) * f p.2) := by
  have h2 : Continuous (fun p : Mom3 × Space4 =>
      exp (ofReal (minkPair (p4 p.1) p.2) * I)) :=
    Complex.continuous_exp.comp
      ((continuous_ofReal.comp minkPair_p4_snd_continuous).mul continuous_const)
  exact (h2.mul (f.continuous.comp continuous_snd)).measurable

theorem shAmp_integrable (f : SchwartzMap Space4 ℂ) (q : Mom3) :
    Integrable (fun x : Space4 => exp (ofReal (minkPair (p4 q) x) * I) * f x) := by
  refine ⟨(shAmp_integrand_continuous f q).measurable.aestronglyMeasurable, ?_⟩
  have hfin : HasFiniteIntegral (fun x : Space4 => ‖f x‖) :=
    (SchwartzMap.integrable f).norm.hasFiniteIntegral
  exact hfin.mono'
    (Filter.Eventually.of_forall fun x => le_of_eq (shAmp_norm_eq f q x))

theorem shAmp_le_l1 (f : SchwartzMap Space4 ℂ) (q : Mom3) :
    ‖shAmp f q‖ ≤ ∫ x : Space4, ‖f x‖ ∂volume := by
  unfold shAmp
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (shAmp_integrable f q).norm (SchwartzMap.integrable f).norm ?_
  intro x
  exact le_of_eq (shAmp_norm_eq f q x)

end Judge.FockOneParticle
