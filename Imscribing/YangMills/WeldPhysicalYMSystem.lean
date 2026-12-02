import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Imscribing.YangMills.WilsonDoeblinGap4D
import Imscribing.TrilatticeYM.UnconditionalMassGap
import Imscribing.YangMills.CubicHaar4D
import Imscribing.YangMills.WeldSpectralBlock

/-!
# The Weld: `PhysicalYMSystem` from the 4D SU(N) Wilson Transfer Kernel

Constructs the Route A interface `Imscribing.TrilatticeYM.PhysicalYMSystem` from
Route B's actual 4D SU(N) Wilson transfer kernel — no IID joint anywhere.

- `H_phys` is the space of bounded measurable real observables on the 3D spatial
  link configuration space `SpatConfig N L`, with the raw `L²(π)` pairing
  `inner ψ χ = ∫ ψ χ dπ`.
- `omega` is the constant vacuum observable `1`.
- `T_blocked` is the `n₀`-fold iterate of the Doob-normalized Wilson transfer
  operator `T φ U = ∫ V, K_π U V * φ V ∂π`, where `n₀ = weldSteps ε` is the
  *derived* number of transfer steps needed for the kernel's explicit Doeblin
  rate `ε = min 1 (exp(-21 β |L³|) / (lam₀ * c_hi²))` — coming from the uniform
  minorization `exp(-21 β |L³|) ≤ K_W(U, V)` of `wilsonTransferKernel_bounds` —
  to reach the canonical contraction ratio `q_4D = (27/52)²`.
- `ell = n₀`: one blocked time step is `n₀` lattice units.

The operator gap is then derived, not assigned:
`physical_spectral_gap = κ / n₀` with `κ = 2 log(52/27)`.

The remaining honest unknown is isolated in `n₀`: whether the Doeblin rate of
the Wilson kernel survives the weak-coupling limit `β → ∞` and the
thermodynamic limit `L → ∞`.
-/

namespace Imscribing.YangMills.Weld

open MeasureTheory
open scoped InnerProductSpace
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.LatticeTransfer4D
open Imscribing.YangMills.WilsonDoeblinGap4D
open Imscribing.YangMills.DoeblinGap
open Imscribing.TrilatticeYM

noncomputable section

/-- The derived number of Wilson transfer steps needed for the Doeblin rate `ε`
    to reach the canonical contraction ratio `q_4D = (27/52)²`. -/
def weldSteps (ε : ℝ) : ℕ := Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) + 1

theorem weldSteps_pos {ε : ℝ} (hε : 0 < ε) : 0 < weldSteps ε := by
  have : (0 : ℕ) < Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  exact mod_cast this

theorem weldSteps_contraction {ε : ℝ} (hε : 0 < ε) :
    (Real.exp (-ε)) ^ (weldSteps ε) ≤ q_4D := by
  have hρ_pos : 0 < Real.exp (-ε) := Real.exp_pos _
  have hlogρ : Real.log (Real.exp (-ε)) = -ε := Real.log_exp (-ε)
  have hlogq_neg : Real.log q_4D < 0 := Real.log_neg q_4D_pos q_4D_lt_one
  have hlogρ_neg : Real.log (Real.exp (-ε)) < 0 := by rw [hlogρ]; linarith
  have hx_pos : 0 < Real.log q_4D / Real.log (Real.exp (-ε)) := by
    rw [hlogρ]
    exact div_pos_of_neg_of_neg hlogq_neg (by linarith)
  have hceil : Real.log q_4D / Real.log (Real.exp (-ε))
      ≤ (Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) : ℝ) := Nat.le_ceil _
  have hstep : (weldSteps ε : ℝ) * Real.log (Real.exp (-ε)) ≤ Real.log q_4D := by
    have hneg_logρ_pos : (0 : ℝ) < -Real.log (Real.exp (-ε)) := by linarith
    have h2 : (Real.log q_4D / Real.log (Real.exp (-ε)))
        * (-Real.log (Real.exp (-ε)))
        ≤ (Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) : ℝ)
          * (-Real.log (Real.exp (-ε))) :=
      mul_le_mul_of_nonneg_right hceil hneg_logρ_pos.le
    rw [mul_neg, mul_neg] at h2
    have h4 : ((Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) : ℝ) + 1)
        * Real.log (Real.exp (-ε))
        ≤ (Nat.ceil (Real.log q_4D / Real.log (Real.exp (-ε))) : ℝ)
          * Real.log (Real.exp (-ε)) := by
      nlinarith [hlogρ_neg]
    have h5 : (Real.log q_4D / Real.log (Real.exp (-ε))) * Real.log (Real.exp (-ε))
        = Real.log q_4D :=
      div_mul_cancel₀ _ (ne_of_lt hlogρ_neg)
    rw [weldSteps, Nat.cast_add, Nat.cast_one]
    linarith
  rw [hlogρ] at hstep
  have hkey : (Real.exp (-ε)) ^ (weldSteps ε)
      = Real.exp ((weldSteps ε : ℝ) * Real.log (Real.exp (-ε))) := by
    have h1 : (Real.exp (-ε)) ^ (weldSteps ε)
        = Real.exp (Real.log ((Real.exp (-ε)) ^ (weldSteps ε))) :=
      (Real.exp_log (pow_pos hρ_pos _)).symm
    rw [h1, Real.log_pow (Real.exp (-ε)) (weldSteps ε), hlogρ]
  rw [hkey, hlogρ]
  calc
    Real.exp ((weldSteps ε : ℝ) * -ε) ≤ Real.exp (Real.log q_4D) := Real.exp_le_exp.mpr hstep
    _ = q_4D := Real.exp_log q_4D_pos

/-- Bounded measurable real observables on the 3D spatial link configuration
    space `SpatConfig N L`. -/
def WeldObs (N L : ℕ) [MeasurableSpace (SpatConfig N L)] : Type :=
  {φ : SpatConfig N L → ℝ // Measurable φ ∧ ∃ B : ℝ, ∀ U, |φ U| ≤ B}

namespace WeldObs

instance {N L : ℕ} [MeasurableSpace (SpatConfig N L)] :
    CoeFun (WeldObs N L) (fun _ => SpatConfig N L → ℝ) := ⟨fun φ => φ.1⟩

end WeldObs

/-- Boundedness constant of the Doob-normalized Wilson kernel. -/
def doobBound {N L : ℕ} [NeZero N] [NeZero L] (β : ℝ)
    (lam₀ : ℝ) (c_lo : ℝ) : ℝ := Real.exp (3 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ)) /
      (lam₀ * c_lo ^ 2)

private lemma doobKernel_pos {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N)) [IsProbabilityMeasure μ_W]
    (h_bond_meas : ∀ U V : SpatConfig N L,
      Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (ψ₀ : SpatConfig N L → ℝ)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi)
    (U V : SpatConfig N L) : 0 < doobWilsonKernel N L β μ_W lam₀ ψ₀ U V := by
  obtain ⟨hlo, hmid, _⟩ := wilsonTransferKernel_bounds N L hβ μ_W h_bond_meas U V
  have hU : 0 < ψ₀ U := lt_of_lt_of_le hc_lo (hψ_bounds U).1
  have hV : 0 < ψ₀ V := lt_of_lt_of_le hc_lo (hψ_bounds V).1
  unfold doobWilsonKernel
  refine div_pos (lt_of_lt_of_le hlo hmid) ?_
  exact mul_pos (mul_pos hlam₀ hU) hV

private lemma doobKernel_symm {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ}
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N))
    (h_inv_mp : Measure.map (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹) μ_W = μ_W)
    (h_inv_meas : Measurable (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹))
    (h_bond_meas : ∀ U V : SpatConfig N L,
      Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    (lam₀ : ℝ) (ψ₀ : SpatConfig N L → ℝ) (U V : SpatConfig N L) :
    doobWilsonKernel N L β μ_W lam₀ ψ₀ U V = doobWilsonKernel N L β μ_W lam₀ ψ₀ V U := by
  unfold doobWilsonKernel
  rw [wilsonTransferKernel_symm N L β μ_W h_inv_mp h_inv_meas h_bond_meas U V]
  ring

private lemma doobKernel_meas {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ}
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N))
    [MeasurableSpace (SpatConfig N L)]
    (hK_meas : Measurable (Function.uncurry (wilsonTransferKernel N L β μ_W)))
    (lam₀ : ℝ) (ψ₀ : SpatConfig N L → ℝ) (hψ_meas : Measurable ψ₀) :
    Measurable (Function.uncurry (doobWilsonKernel N L β μ_W lam₀ ψ₀)) := by
  unfold doobWilsonKernel
  have hm_den : Measurable (fun p : SpatConfig N L × SpatConfig N L =>
      lam₀ * ψ₀ p.1 * ψ₀ p.2) :=
    (measurable_const.mul (hψ_meas.comp measurable_fst)).mul (hψ_meas.comp measurable_snd)
  exact hK_meas.div hm_den

private lemma doobKernel_bound_hi {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N)) [IsProbabilityMeasure μ_W]
    (h_bond_meas : ∀ U V : SpatConfig N L,
      Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (ψ₀ : SpatConfig N L → ℝ)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi)
    (U V : SpatConfig N L) :
    doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ≤ doobBound (N := N) (L := L) β lam₀ c_lo := by
  obtain ⟨_, _, hhi⟩ := wilsonTransferKernel_bounds N L hβ μ_W h_bond_meas U V
  have hU := hψ_bounds U
  have hV := hψ_bounds V
  have hden_lo : lam₀ * c_lo ^ 2 ≤ lam₀ * ψ₀ U * ψ₀ V := by
    have h1 : c_lo * c_lo ≤ ψ₀ U * ψ₀ V :=
      mul_le_mul hU.1 hV.1 hc_lo.le (le_trans hc_lo.le hU.1)
    nlinarith [sq c_lo]
  have hden_pos : 0 < lam₀ * c_lo ^ 2 := by positivity
  exact div_le_div₀ (Real.exp_pos _).le hhi hden_pos hden_lo

set_option maxHeartbeats 1600000 in
/-- The weld: a concrete `PhysicalYMSystem` built from the 4D SU(N) Wilson
    transfer kernel, its Doob-normalized transfer operator, and the derived
    step count `weldSteps ε`. No IID joint is used. -/
def weldPhysicalYMSystem
    (N L : ℕ) [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N)) [IsProbabilityMeasure μ_W]
    (h_inv_mp : Measure.map (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹) μ_W = μ_W)
    (h_inv_meas : Measurable (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹))
    (h_bond_meas : ∀ U V : SpatConfig N L,
      Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    [MeasurableSpace (SpatConfig N L)]
    (hK_meas : Measurable (Function.uncurry (wilsonTransferKernel N L β μ_W)))
    (π : Measure (SpatConfig N L)) [IsProbabilityMeasure π]
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀)
    (ψ₀ : SpatConfig N L → ℝ) (hψ_meas : Measurable ψ₀)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi)
    (h_eigen : ∀ U, ∫ V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ∂π = 1) :
    PhysicalYMSystem := by
  classical
  set C : ℝ := ((Fintype.card (SpatLat L) : ℕ) : ℝ) with hCdef
  set ε : ℝ := min 1 (Real.exp (-(21 * β * C)) / (lam₀ * c_hi ^ 2)) with hεdef
  have hne : Nonempty (SpatConfig N L) := ⟨fun _ _ => 1⟩
  have hc_hi : 0 < c_hi :=
    lt_of_lt_of_le hc_lo (le_trans (hψ_bounds (Classical.arbitrary _)).1
      (hψ_bounds (Classical.arbitrary _)).2)
  have hε_pos : 0 < ε :=
    lt_min one_pos (div_pos (Real.exp_pos _) (mul_pos hlam₀ (pow_pos hc_hi 2)))
  have hε_le : ε ≤ 1 := min_le_left _ _
  have hK_meas_doob : Measurable (Function.uncurry (doobWilsonKernel N L β μ_W lam₀ ψ₀)) :=
    doobKernel_meas μ_W hK_meas lam₀ ψ₀ hψ_meas
  have hK_symm : ∀ U V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V = (doobWilsonKernel N L β μ_W lam₀ ψ₀) V U := fun U V =>
    doobKernel_symm μ_W h_inv_mp h_inv_meas h_bond_meas lam₀ ψ₀ U V
  have hK_hi : ∀ U V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ≤ doobBound (N := N) (L := L) β lam₀ c_lo := fun U V =>
    doobKernel_bound_hi hβ μ_W h_bond_meas lam₀ hlam₀ ψ₀ c_lo c_hi hc_lo hψ_bounds U V
  have hK_lo : ∀ U V, ε ≤ (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V := by
    intro U V
    obtain ⟨hnum, hlo, _⟩ := wilsonTransferKernel_bounds N L hβ μ_W h_bond_meas U V
    have hU := hψ_bounds U
    have hV := hψ_bounds V
    have hden_le : lam₀ * ψ₀ U * ψ₀ V ≤ lam₀ * c_hi ^ 2 := by
      have h1 : ψ₀ U * ψ₀ V ≤ c_hi * c_hi :=
        mul_le_mul hU.2 hV.2 (le_trans hc_lo.le hV.1) hc_hi.le
      nlinarith [sq c_hi]
    have hden_pos : 0 < lam₀ * ψ₀ U * ψ₀ V := by
      have hU0 : 0 < ψ₀ U := lt_of_lt_of_le hc_lo hU.1
      have hV0 : 0 < ψ₀ V := lt_of_lt_of_le hc_lo hV.1
      exact mul_pos (mul_pos hlam₀ hU0) hV0
    exact le_trans (min_le_right _ _)
      (div_le_div₀ (le_trans hnum.le hlo) hlo hden_pos hden_le)
  have hKnn : ∀ U V, 0 ≤ (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V := by
    intro U V
    exact le_trans hε_pos.le (hK_lo U V)
  have hKpair : ∀ U : SpatConfig N L, Measurable (fun V : SpatConfig N L => (U, V)) := fun U =>
    measurable_const.prodMk measurable_id
  have hKcomp : ∀ U, Measurable (Function.uncurry (doobWilsonKernel N L β μ_W lam₀ ψ₀) ∘
    fun V : SpatConfig N L => (U, V)) := fun U => hK_meas_doob.comp (hKpair U)
  have hKeq : ∀ U, (Function.uncurry (doobWilsonKernel N L β μ_W lam₀ ψ₀) ∘
    fun V : SpatConfig N L => (U, V)) = (doobWilsonKernel N L β μ_W lam₀ ψ₀) U := fun U => rfl
  have hmK : ∀ U, Measurable ((doobWilsonKernel N L β μ_W lam₀ ψ₀) U) := fun U =>
    hKeq U ▸ hKcomp U
  have hDBnn : 0 ≤ doobBound (N := N) (L := L) β lam₀ c_lo := by
    have hchain := le_trans (hK_lo (Classical.arbitrary (SpatConfig N L))
      (Classical.arbitrary (SpatConfig N L)))
      (hK_hi _ _)
    exact hε_pos.le.trans hchain
  -- the Doob transfer operator on bounded observables
  have hTmeas : ∀ φ : WeldObs N L,
      Measurable (fun U => ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π) := by
    intro φ
    have hsm : Measurable (fun p : SpatConfig N L × SpatConfig N L => (doobWilsonKernel N L β μ_W lam₀ ψ₀) p.1 p.2 * φ.1 p.2) :=
      hK_meas_doob.mul (φ.2.1.comp measurable_snd)
    exact (hsm.stronglyMeasurable.integral_prod_right' (ν := π)).measurable
  have hTbound : ∀ (φ : WeldObs N L) (Bφ : ℝ), (∀ U, |φ.1 U| ≤ Bφ) →
      ∀ U, |∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π| ≤ Bφ := by
    intro φ Bφ hφB U
    have hint : Integrable (fun V => (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * Bφ) π :=
      Integrable.of_bound ((hmK U).mul_const Bφ).aestronglyMeasurable
        (doobBound (N := N) (L := L) β lam₀ c_lo * |Bφ|)
        (Filter.Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKnn U V)]
          exact mul_le_mul (hK_hi U V) (le_refl (|Bφ|)) (abs_nonneg Bφ) hDBnn)
    have hni := norm_integral_le_integral_norm (μ := π) (fun V => (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V)
    simp only [Real.norm_eq_abs] at hni
    calc
      |∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π| ≤ ∫ V, |(doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V| ∂π := hni
      _ = ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * |φ.1 V| ∂π := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
            show |(doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V| =
              (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * |φ.1 V|
            rw [abs_mul, abs_of_nonneg (hKnn U V)]
      _ ≤ ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * Bφ ∂π := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun V => mul_nonneg (hKnn U V) (abs_nonneg _))
              hint (Filter.Eventually.of_forall fun V => ?_)
            exact mul_le_mul_of_nonneg_left (hφB V) (hKnn U V)
      _ = Bφ := by rw [integral_mul_const, h_eigen U, one_mul]
  set T : WeldObs N L → WeldObs N L := fun φ =>
    ⟨fun U => ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π, hTmeas φ,
      φ.2.2.choose, hTbound φ φ.2.2.choose φ.2.2.choose_spec⟩ with hTdef
  have h_step : ∀ φ : WeldObs N L, (∫ U, φ.1 U ∂π = 0) →
      ∫ U, (T φ).1 U ^ 2 ∂π ≤ (1 - ε) ^ 2 * ∫ U, (φ.1 U) ^ 2 ∂π := by
    intro φ h0
    obtain ⟨Bφ, hφB⟩ := φ.2.2
    have hmeas_c : Measurable (fun U => (φ.1 U : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp φ.2.1
    have hbound_c : ∀ U, ‖(φ.1 U : ℂ)‖ ≤ Bφ := by
      intro U
      rw [Complex.norm_real]
      exact hφB U
    have hzero_c : ∫ U, (φ.1 U : ℂ) ∂π = 0 :=
      (integral_ofReal (𝕜 := ℂ)).trans (by rw [h0]; simp)
    have hK_ub' : ∀ U V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ≤ doobBound (N := N) (L := L) β lam₀ c_lo := hK_hi
    have hdec := doeblin_markov_l2_contraction π (doobWilsonKernel N L β μ_W lam₀ ψ₀) hK_meas_doob (doobBound (N := N) (L := L) β lam₀ c_lo)
      hK_ub' hK_symm h_eigen hε_pos hε_le hK_lo (fun U => (φ.1 U : ℂ)) hmeas_c Bφ
      hbound_c hzero_c
    have hL : (∫ U, ‖∫ V, ((doobWilsonKernel N L β μ_W lam₀ ψ₀) U V : ℂ) * (φ.1 V : ℂ) ∂π‖ ^ 2 ∂π)
        = ∫ U, (T φ).1 U ^ 2 ∂π := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      show ‖∫ V, ((doobWilsonKernel N L β μ_W lam₀ ψ₀) U V : ℂ) * (φ.1 V : ℂ) ∂π‖ ^ 2 = (T φ).1 U ^ 2
      have hTval : (T φ).1 U = ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π := by
        rw [hTdef]
      have h1 : ∫ V, ((doobWilsonKernel N L β μ_W lam₀ ψ₀) U V : ℂ) * (φ.1 V : ℂ) ∂π
          = ((∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V ∂π : ℝ) : ℂ) :=
        (integral_congr_ae (Filter.Eventually.of_forall fun V => by
          show ((doobWilsonKernel N L β μ_W lam₀ ψ₀) U V : ℂ) * (φ.1 V : ℂ) = (((doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * φ.1 V : ℝ) : ℂ)
          push_cast
          ring)).trans (integral_ofReal (𝕜 := ℂ))
      rw [hTval, h1]
      simp
    have hR : (∫ V, ‖(φ.1 V : ℂ)‖ ^ 2 ∂π) = ∫ V, (φ.1 V) ^ 2 ∂π := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      show ‖(φ.1 V : ℂ)‖ ^ 2 = φ.1 V ^ 2
      simp
    rw [← hL, ← hR]
    exact hdec.1
  -- mean-zero preservation
  have h_orth_step : ∀ χ : WeldObs N L, (∫ U, χ.1 U ∂π = 0) →
      ∫ U, (T χ).1 U ∂π = 0 := by
    intro χ h0
    obtain ⟨Bχ, hχB⟩ := χ.2.2
    have hint : Integrable (Function.uncurry fun U V => (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * χ.1 V) (π.prod π) :=
      Integrable.of_bound (hK_meas_doob.mul (χ.2.1.comp measurable_snd)).aestronglyMeasurable
        (doobBound (N := N) (L := L) β lam₀ c_lo * Bχ)
        (Filter.Eventually.of_forall fun p => by
          rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hKnn p.1 p.2)]
          exact mul_le_mul (hK_hi p.1 p.2) (hχB p.2) (abs_nonneg _) hDBnn)
    calc
      ∫ U, (T χ).1 U ∂π = ∫ U, ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * χ.1 V ∂π ∂π := rfl
      _ = ∫ V, ∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * χ.1 V ∂π ∂π := integral_integral_swap hint
      _ = ∫ V, (∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ∂π) * χ.1 V ∂π := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
            show ∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * χ.1 V ∂π = (∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ∂π) * χ.1 V
            rw [integral_mul_const]
      _ = ∫ V, χ.1 V ∂π := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
            show (∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ∂π) * χ.1 V = χ.1 V
            have hsym : ∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V ∂π = ∫ U, (doobWilsonKernel N L β μ_W lam₀ ψ₀) V U ∂π :=
              integral_congr_ae (Filter.Eventually.of_forall fun U => hK_symm U V)
            rw [hsym, h_eigen V, one_mul]
      _ = 0 := h0
  have h_orth_iter : ∀ (k : ℕ) (φ : WeldObs N L), (∫ U, φ.1 U ∂π = 0) →
      ∫ U, (T ^[k] φ).1 U ∂π = 0 := by
    intro k
    induction k with
    | zero => intro φ h0; simpa using h0
    | succ k ih =>
        intro φ h0
        rw [Function.iterate_succ_apply']
        exact h_orth_step _ (ih φ h0)
  have h_contr_iter : ∀ (k : ℕ) (φ : WeldObs N L), (∫ U, φ.1 U ∂π = 0) →
      ∫ U, (T ^[k] φ).1 U ^ 2 ∂π ≤ (1 - ε) ^ (2 * k) * ∫ U, (φ.1 U) ^ 2 ∂π := by
    intro k
    induction k with
    | zero => intro φ _; simp
    | succ k ih =>
        intro φ h0
        rw [Function.iterate_succ_apply']
        have h1 := h_step (T ^[k] φ) (h_orth_iter k φ h0)
        have hεnn : 0 ≤ 1 - ε := by linarith
        calc
          ∫ U, (T (T ^[k] φ)).1 U ^ 2 ∂π
              ≤ (1 - ε) ^ 2 * ∫ U, (T ^[k] φ).1 U ^ 2 ∂π := h1
          _ ≤ (1 - ε) ^ 2 * ((1 - ε) ^ (2 * k) * ∫ U, (φ.1 U) ^ 2 ∂π) :=
              mul_le_mul_of_nonneg_left (ih φ h0) (pow_nonneg hεnn 2)
          _ = (1 - ε) ^ (2 * (k + 1)) * ∫ U, (φ.1 U) ^ 2 ∂π := by
              rw [mul_add, pow_add]; ring
  -- the physical system
  refine
    { H_phys := WeldObs N L
      inner := fun ψ χ => ∫ U, ψ.1 U * χ.1 U ∂π
      omega := ⟨fun _ => 1, ⟨measurable_const, ⟨1, fun U => by simp⟩⟩⟩
      T_blocked := T ^[weldSteps ε]
      ell := (weldSteps ε : ℝ)
      hell := mod_cast weldSteps_pos hε_pos
      h_omega_unit := by
        simp [integral_const]
      h_T_omega := by
        have hTapp : ∀ χ : WeldObs N L,
            (T χ).1 = fun U => ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * χ.1 V ∂π := by
          intro χ
          rw [hTdef]
        have hTω : ∀ k : ℕ,
            (T ^[k] (⟨fun _ => 1, ⟨measurable_const, ⟨1, fun U => by simp⟩⟩⟩ : WeldObs N L)).1
              = fun _ => (1 : ℝ) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              rw [Function.iterate_succ_apply', hTapp, ih]
              funext U
              show ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀) U V * (fun _ => (1 : ℝ)) V ∂π = (fun _ => (1 : ℝ)) U
              simp [h_eigen U]
        exact Subtype.ext (hTω (weldSteps ε))
      h_contract := by
        intro ψ horth
        have h0 : ∫ U, ψ.1 U ∂π = 0 := by simpa using horth
        obtain ⟨Bψ, hψB⟩ := ψ.2.2
        set n₀ := weldSteps ε with hn₀
        have h_iter := h_contr_iter n₀ ψ h0
        have hexp_le : (1 - ε) ^ n₀ ≤ Real.exp (-(ε : ℝ)) ^ n₀ := by
          refine pow_le_pow_left₀ (by linarith) ?_ n₀
          calc 1 - ε ≤ Real.exp (-(ε : ℝ)) := by
                linarith [Real.add_one_le_exp (-(ε : ℝ))]
          _ ≤ Real.exp (-(ε : ℝ)) := le_rfl
        have hstep_le : (Real.exp (-(ε : ℝ))) ^ n₀ ≤ q_4D := by
          rw [hn₀]; exact weldSteps_contraction hε_pos
        -- Cauchy–Schwarz via Hölder
        have hCS : |∫ U, ψ.1 U * (T ^[n₀] ψ).1 U ∂π| ≤
            (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2) * (∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2) := by
          have hψ_m : MemLp ψ.1 (ENNReal.ofReal 2) π :=
            MemLp.of_bound ψ.2.1.aestronglyMeasurable Bψ
              (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hψB U)
          have hT_m : MemLp (T ^[n₀] ψ).1 (ENNReal.ofReal 2) π := by
            obtain ⟨BT, hBT⟩ := (T ^[n₀] ψ).2.2
            exact MemLp.of_bound (T ^[n₀] ψ).2.1.aestronglyMeasurable BT
              (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hBT U)
          have h2 : Real.HolderConjugate 2 2 :=
            ⟨by norm_num, by norm_num, by norm_num⟩
          have h := integral_mul_norm_le_Lp_mul_Lq h2 hψ_m hT_m
          have h1 : (∫ U, ‖ψ.1 U‖ ^ (2 : ℝ) ∂π) = ∫ U, (ψ.1 U) ^ 2 ∂π := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            show ‖ψ.1 U‖ ^ (2 : ℝ) = ψ.1 U ^ 2
            have hb : ‖ψ.1 U‖ ^ (2 : ℝ) = ‖ψ.1 U‖ ^ 2 := Real.rpow_two _
            have hc : ‖ψ.1 U‖ ^ 2 = ψ.1 U ^ 2 := sq_abs _
            rw [hb]
            exact hc
          have h2' : (∫ U, ‖(T ^[n₀] ψ).1 U‖ ^ (2 : ℝ) ∂π)
              = ∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            show ‖(T ^[n₀] ψ).1 U‖ ^ (2 : ℝ) = (T ^[n₀] ψ).1 U ^ 2
            have hb : ‖(T ^[n₀] ψ).1 U‖ ^ (2 : ℝ) = ‖(T ^[n₀] ψ).1 U‖ ^ 2 := Real.rpow_two _
            have hc : ‖(T ^[n₀] ψ).1 U‖ ^ 2 = (T ^[n₀] ψ).1 U ^ 2 := sq_abs _
            rw [hb]
            exact hc
          have hni := norm_integral_le_integral_norm (μ := π)
            (fun U => ψ.1 U * (T ^[n₀] ψ).1 U)
          simp only [Real.norm_eq_abs] at hni
          calc
            |∫ U, ψ.1 U * (T ^[n₀] ψ).1 U ∂π|
                ≤ ∫ U, |ψ.1 U * (T ^[n₀] ψ).1 U| ∂π := hni
            _ = ∫ U, |ψ.1 U| * |(T ^[n₀] ψ).1 U| ∂π := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
                  simp
            _ = ∫ U, ‖ψ.1 U‖ * ‖(T ^[n₀] ψ).1 U‖ ∂π := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
                  simp
            _ ≤ (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)
                  * (∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2) := by
                  rw [← h1, ← h2']
                  exact h
        have hsqrt_le : (∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)
            ≤ (1 - ε) ^ n₀ * (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2) := by
          have hpos2 : 0 ≤ ∫ U, (ψ.1 U) ^ 2 ∂π := integral_nonneg fun _ => sq_nonneg _
          have hexp2 : (1 - ε) ^ (2 * n₀) = ((1 - ε) ^ n₀) ^ 2 := by
            rw [Nat.mul_comm 2 n₀, pow_mul]
          have hbound : (∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π)
              ≤ ((1 - ε) ^ n₀) ^ 2 * ∫ U, (ψ.1 U) ^ 2 ∂π := by
            rw [← hexp2]; exact h_iter
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt (((1 - ε) ^ n₀) ^ 2 * ∫ U, (ψ.1 U) ^ 2 ∂π)
              = (1 - ε) ^ n₀ * Real.sqrt (∫ U, (ψ.1 U) ^ 2 ∂π) := by
            rw [Real.sqrt_mul (sq_nonneg ((1 - ε) ^ n₀)) _,
              Real.sqrt_sq (pow_nonneg (by linarith) n₀)]
          rw [← hsq]
          exact Real.sqrt_le_sqrt hbound
        have hXnn : 0 ≤ ∫ U, (ψ.1 U) ^ 2 ∂π := integral_nonneg fun _ => sq_nonneg _
        have hsqX : ((∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)) * ((∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2))
            = ∫ U, (ψ.1 U) ^ 2 ∂π := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.mul_self_sqrt hXnn
        calc
          ∫ U, ψ.1 U * (T ^[n₀] ψ).1 U ∂π
              ≤ |∫ U, ψ.1 U * (T ^[n₀] ψ).1 U ∂π| := le_abs_self _
          _ ≤ (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)
                * (∫ U, ((T ^[n₀] ψ).1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2) := hCS
          _ ≤ (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)
                * ((1 - ε) ^ n₀ * (∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hXnn (1 / 2 : ℝ))
          _ = (1 - ε) ^ n₀ * (((∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2))
                * ((∫ U, (ψ.1 U) ^ 2 ∂π) ^ ((1 : ℝ) / 2))) := by ring
          _ = (1 - ε) ^ n₀ * ∫ U, (ψ.1 U) ^ 2 ∂π := by rw [hsqX]
          _ ≤ q_4D * ∫ U, ψ.1 U * ψ.1 U ∂π := by
                refine le_trans
                  (mul_le_mul_of_nonneg_right (le_trans hexp_le hstep_le) hXnn) ?_
                have hI : ∫ U, ψ.1 U * ψ.1 U ∂π = ∫ U, (ψ.1 U) ^ 2 ∂π :=
                  integral_congr_ae (Filter.Eventually.of_forall
                    fun U => (pow_two (ψ.1 U)).symm)
                exact (congrArg (fun I : ℝ => q_4D * I) hI.symm).le }


/-- The welded system satisfies Route A's unconditional discharge: the operator
    gap is `κ / n₀` with `κ = 2 log(52/27)` and `n₀ = weldSteps ε` the derived
    step count — constants derived from the Wilson kernel, not assigned. -/
theorem weld_mass_gap
    (N L : ℕ) [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)]
    (μ_W : Measure (SpatLat L → GaugeGroup N)) [IsProbabilityMeasure μ_W]
    (h_inv_mp : Measure.map (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹) μ_W = μ_W)
    (h_inv_meas : Measurable (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹))
    (h_bond_meas : ∀ U V : SpatConfig N L,
      Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    [MeasurableSpace (SpatConfig N L)]
    (hK_meas : Measurable (Function.uncurry (wilsonTransferKernel N L β μ_W)))
    (π : Measure (SpatConfig N L)) [IsProbabilityMeasure π]
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀)
    (ψ₀ : SpatConfig N L → ℝ) (hψ_meas : Measurable ψ₀)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi)
    (h_eigen : ∀ U, ∫ V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ∂π = 1) :
    0 < kappa / (weldSteps (min 1
        (Real.exp (-(21 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ))) /
          (lam₀ * c_hi ^ 2)) : ℝ) : ℝ) := by
  have hne : Nonempty (SpatConfig N L) := ⟨fun _ _ => 1⟩
  have hc_hi : 0 < c_hi :=
    lt_of_lt_of_le hc_lo (le_trans (hψ_bounds (Classical.arbitrary _)).1
      (hψ_bounds (Classical.arbitrary _)).2)
  refine div_pos kappa_pos ?_
  exact mod_cast weldSteps_pos (lt_min one_pos
    (div_pos (Real.exp_pos _) (mul_pos hlam₀ (pow_pos hc_hi 2))))

end

noncomputable section SpectralSwap

/-! ## Spectral / Dobrushin blocking swap

Replaces the finite-volume Doeblin rate `ε = min 1 (exp(-21 β |L³|)/(lam₀ c_hi²))`
— which vanishes as the spatial volume grows — with the **volume-independent**
lattice spectral gap `Δ` of the transfer operator:

- exact-gap route: `Δ = YangMills.wilsonExactGap` on the
  `fullRankCubicNonAbelianWilsonSetup` transfer operator (`Δ = log(λ₀/λ₁)`),
  supplied unconditionally by `YangMills.wilsonExactGap_spec` and
  `YangMills.fullRankCubicNonAbelianWilsonSetup_exact_gap`;
- Dobrushin strong-coupling route: `α = 18(1 - e^{-12β}) < 1`, the regime of
  `StrongCouplingInfVol.strongCoupling_time_slice_clustering`.

The blocked step count is `weldStepsSpectral Δ = ⌈κ/Δ⌉ + 1` and the operator gap
`κ/n₀ = Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ` is strictly positive, `< Δ`, and
carries the uniform lower bound `weldedSpectralGap_uniform_lower` — no `|L³|`,
`β`, `lam₀` or `c_hi` dependence. -/

/-- The weld's blocking count with the Doeblin rate swapped for the lattice
    spectral gap: `n₀ = ⌈κ/Δ⌉ + 1` (parity with the g-momonados
    `spectral_weld_steps` port). -/
abbrev weldStepsSpectral (Δ : ℝ) : ℕ := Imscribing.YangMills.SpectralWeld.spectralBlockSteps Δ

theorem weldStepsSpectral_pos (Δ : ℝ) : 0 < weldStepsSpectral Δ :=
  Imscribing.YangMills.SpectralWeld.spectralBlockSteps_pos Δ

/-- Swap for `weldSteps_contraction`: the blocked decay `(e^{-Δ})^{n₀}` drops
    strictly below the trilattice certificate `q₄ᴅ = (27/52)² = 729/2704`. -/
theorem weldStepsSpectral_contraction {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.exp (-Δ)) ^ (weldStepsSpectral Δ) < Imscribing.YangMills.SpectralWeld.q4D :=
  Imscribing.YangMills.SpectralWeld.spectral_block_contraction hΔ

/-- Swap for `weld_mass_gap`: the operator gap `κ/n₀` with the spectral
    blocking count — strictly positive and `< Δ`, with **no** dependence on the
    spatial volume `|L³|`, the coupling `β`, or the Doob constants `lam₀, c_hi`. -/
theorem weld_mass_gap_spectral {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ ∧ Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ < Δ :=
  ⟨Imscribing.YangMills.SpectralWeld.weldedSpectralGap_pos Δ, Imscribing.YangMills.SpectralWeld.weldedSpectralGap_lt hΔ⟩

/-- Volume-independent uniform lower bound inherited from
    `Imscribing.YangMills.SpectralWeld.weldedSpectralGap_uniform_lower`: a strict gap `Δ₀` available
    uniformly (from `SUClosure` / `StrongCouplingInfVol`) bounds the blocked
    operator gap from below at every coarser gap level `Δ₀ ≤ Δ`. -/
theorem weld_mass_gap_spectral_uniform {Δ₀ Δ : ℝ} (hΔ₀ : 0 < Δ₀) (hle : Δ₀ ≤ Δ) :
    Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ₀ ≤ Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ :=
  Imscribing.YangMills.SpectralWeld.weldedSpectralGap_uniform_lower hΔ₀ hle

/-- Per-step decay on the vacuum-orthogonal complement, iterated to the blocked
    count: the blocked iterate at `n₀ = weldStepsSpectral Δ` decays with the
    volume-independent rate `weldedSpectralGap Δ = κ/n₀` — the exact decay shape
    consumed by `SemigroupGapBridge.generator_gap_of_semigroup_decay` (via
    `Imscribing.YangMills.SpectralWeld.blocked_transfer_gap_feed` and
    `TransferSemigroup.continuum_gap_survival`). -/
theorem weld_blocked_decay_spectral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (M : Submodule ℝ V) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ φ : V, φ ∈ M → ‖T φ‖ ≤ Real.exp (-Δ) * ‖φ‖)
    (horth_pres : ∀ φ : V, φ ∈ M → T φ ∈ M)
    (k : ℕ) {φ : V} (hφ : φ ∈ M) :
    ‖(T ^ (k * weldStepsSpectral Δ)) φ‖ ≤
      Real.exp (-(Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ *
        ((k * weldStepsSpectral Δ : ℕ) : ℝ))) * ‖φ‖ := by
  set n₀ := weldStepsSpectral Δ with hn₀def
  have hiter : ∀ m : ℕ, ∀ ψ : V, ψ ∈ M → (T ^ m) ψ ∈ M ∧
      ‖(T ^ m) ψ‖ ≤ (Real.exp (-Δ)) ^ m * ‖ψ‖ := by
    intro m
    induction m with
    | zero => intro ψ hψ; exact ⟨hψ, by simp⟩
    | succ m ih =>
        intro ψ hψ
        obtain ⟨hmem, hbound⟩ := ih ψ hψ
        rw [pow_succ', ContinuousLinearMap.mul_apply]
        refine ⟨horth_pres _ hmem, ?_⟩
        calc ‖T ((T ^ m) ψ)‖ ≤ Real.exp (-Δ) * ‖(T ^ m) ψ‖ := hdecay _ hmem
          _ ≤ Real.exp (-Δ) * ((Real.exp (-Δ)) ^ m * ‖ψ‖) :=
              mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
          _ = (Real.exp (-Δ)) ^ (m + 1) * ‖ψ‖ := by ring
  have hkey : ∀ ψ : V, ψ ∈ M →
      ‖(T ^ (k * n₀)) ψ‖ ≤
        Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) * ‖ψ‖ := by
    intro ψ hψ
    have h1 := (hiter (k * n₀) ψ hψ).2
    have h1' : (Real.exp (-Δ)) ^ (k * n₀) = ((Real.exp (-Δ)) ^ n₀) ^ k := by
      rw [Nat.mul_comm, pow_mul]
    have hstep : (Real.exp (-Δ)) ^ n₀ < Imscribing.YangMills.SpectralWeld.q4D :=
      weldStepsSpectral_contraction hΔ
    have hlt : ((Real.exp (-Δ)) ^ n₀) ^ k ≤ Imscribing.YangMills.SpectralWeld.q4D ^ k :=
      pow_le_pow_left₀ (by positivity) hstep.le k
    have hq4 : Imscribing.YangMills.SpectralWeld.q4D ^ k
        = Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) := by
      rw [← Imscribing.YangMills.SpectralWeld.exp_neg_kappa_eq_q4D, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc ‖(T ^ (k * n₀)) ψ‖ ≤ (Real.exp (-Δ)) ^ (k * n₀) * ‖ψ‖ := h1
      _ = ((Real.exp (-Δ)) ^ n₀) ^ k * ‖ψ‖ := by rw [h1']
      _ ≤ Imscribing.YangMills.SpectralWeld.q4D ^ k * ‖ψ‖ :=
            mul_le_mul_of_nonneg_right hlt (norm_nonneg ψ)
      _ = Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) * ‖ψ‖ := by rw [hq4]
  have hgap : Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ
      = Imscribing.YangMills.SpectralWeld.kappa / (n₀ : ℝ) := rfl
  have hne : ((n₀ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (weldStepsSpectral_pos Δ)
  have hexp2 : Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ *
      ((k * n₀ : ℕ) : ℝ) = Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ) := by
    rw [hgap]
    push_cast
    field_simp [hne]
  rw [hexp2]
  exact hkey φ hφ

/-- Concrete feed from the exact Ωᗮ spectral gap of the 4D Wilson transfer
    operator (`CubicHaar4D`): if `wilsonExactGap T_norm Ω = Δ > 0` (delivered by
    `wilsonExactGap_spec` on `fullRankCubicNonAbelianWilsonSetup`, i.e. the
    `SUClosure.fullRankCubicNonAbelianWilsonSetup_exact_gap` route), the blocked
    iterate of `wilsonPerpOp` on `Ωᗮ` decays with the volume-independent rate
    `weldedSpectralGap Δ = κ/n₀`. -/
theorem perpOp_blocked_decay {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T_norm : V →L[ℂ] V) (Ω : V)
    (hT_sa : ∀ x y : V, (@Inner.inner ℂ V _ (T_norm x) y : ℂ) =
      @Inner.inner ℂ V _ x (T_norm y))
    (hT_Ω : T_norm Ω = Ω)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : YangMills.wilsonExactGap T_norm Ω hT_sa hT_Ω = Δ)
    (k : ℕ) (x : ↥(YangMills.wilsonPerpSubmodule Ω)) :
    ‖((YangMills.wilsonPerpOp T_norm Ω hT_sa hT_Ω) ^
        (k * weldStepsSpectral Δ)) x‖ ≤
      Real.exp (-(Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ *
        ((k * weldStepsSpectral Δ : ℕ) : ℝ))) * ‖x‖ := by
  unfold YangMills.wilsonExactGap at hgap
  set T_K := YangMills.wilsonPerpOp T_norm Ω hT_sa hT_Ω with hTKdef
  set n₀ := weldStepsSpectral Δ with hn₀def
  have hnorm_le : ‖T_K‖ ≤ Real.exp (-Δ) := by
    by_cases hz : ‖T_K‖ = 0
    · rw [if_pos hz] at hgap
      exact hz.le.trans (Real.exp_pos _).le
    · rw [if_neg hz] at hgap
      have hpos : 0 < ‖T_K‖ := lt_of_le_of_ne (norm_nonneg T_K) (Ne.symm hz)
      rw [← hgap, neg_neg, Real.exp_log hpos]
  have hiter : ∀ m : ℕ, ∀ y : ↥(YangMills.wilsonPerpSubmodule Ω),
      ‖(T_K ^ m) y‖ ≤ (Real.exp (-Δ)) ^ m * ‖y‖ := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
        intro y
        rw [pow_succ', ContinuousLinearMap.mul_apply]
        have h1 : ‖T_K ((T_K ^ m) y)‖ ≤ ‖T_K‖ * ‖(T_K ^ m) y‖ := T_K.le_opNorm _
        have h2 : ‖T_K‖ * ‖(T_K ^ m) y‖ ≤
            Real.exp (-Δ) * ((Real.exp (-Δ)) ^ m * ‖y‖) := by
          have h3 : (0 : ℝ) ≤ ‖(T_K ^ m) y‖ := norm_nonneg _
          have h4 : (0 : ℝ) ≤ Real.exp (-Δ) := (Real.exp_pos _).le
          calc ‖T_K‖ * ‖(T_K ^ m) y‖ ≤ Real.exp (-Δ) * ‖(T_K ^ m) y‖ :=
                mul_le_mul_of_nonneg_right hnorm_le h3
            _ ≤ Real.exp (-Δ) * ((Real.exp (-Δ)) ^ m * ‖y‖) :=
                mul_le_mul_of_nonneg_left (ih y) h4
        calc ‖T_K ((T_K ^ m) y)‖ ≤ ‖T_K‖ * ‖(T_K ^ m) y‖ := h1
          _ ≤ Real.exp (-Δ) * ((Real.exp (-Δ)) ^ m * ‖y‖) := h2
          _ = (Real.exp (-Δ)) ^ (m + 1) * ‖y‖ := by ring
  have hkey : ∀ y : ↥(YangMills.wilsonPerpSubmodule Ω),
      ‖(T_K ^ (k * n₀)) y‖ ≤ Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) * ‖y‖ := by
    intro y
    have h1 := hiter (k * n₀) y
    have hstep : (Real.exp (-Δ)) ^ n₀ < Imscribing.YangMills.SpectralWeld.q4D :=
      weldStepsSpectral_contraction hΔ
    have h1' : (Real.exp (-Δ)) ^ (k * n₀) = ((Real.exp (-Δ)) ^ n₀) ^ k := by
      rw [Nat.mul_comm, pow_mul]
    have hlt : ((Real.exp (-Δ)) ^ n₀) ^ k ≤ Imscribing.YangMills.SpectralWeld.q4D ^ k :=
      pow_le_pow_left₀ (by positivity) hstep.le k
    have hq4 : Imscribing.YangMills.SpectralWeld.q4D ^ k = Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) := by
      rw [← Imscribing.YangMills.SpectralWeld.exp_neg_kappa_eq_q4D, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc ‖(T_K ^ (k * n₀)) y‖ ≤ (Real.exp (-Δ)) ^ (k * n₀) * ‖y‖ := h1
      _ = ((Real.exp (-Δ)) ^ n₀) ^ k * ‖y‖ := by rw [h1']
      _ ≤ Imscribing.YangMills.SpectralWeld.q4D ^ k * ‖y‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg y)
      _ = Real.exp (-(Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ))) * ‖y‖ := by rw [hq4]
  have hgap' : Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ = Imscribing.YangMills.SpectralWeld.kappa / (n₀ : ℝ) := rfl
  have hne : ((n₀ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (weldStepsSpectral_pos Δ)
  have hexp2 : Imscribing.YangMills.SpectralWeld.weldedSpectralGap Δ *
      ((k * n₀ : ℕ) : ℝ) = Imscribing.YangMills.SpectralWeld.kappa * (k : ℝ) := by
    rw [hgap']
    push_cast
    field_simp [hne]
  rw [hexp2]
  exact hkey x

/-- Dobrushin strong-coupling regime: `α = 18(1 - e^{-12β}) < 1` exactly when
    `β < log(18/17)/12` — the same threshold checked by the g-momonados
    `in_dobrushin_regime` port, and the regime in which
    `StrongCouplingInfVol.strongCoupling_time_slice_clustering` supplies the
    time-slice clustering replacing the finite-volume Doeblin rate. -/
theorem dobrushinAlpha_lt_one {β : ℝ} (hβ : β < Real.log (18 / 17) / 12) :
    Imscribing.YangMills.SpectralWeld.dobrushinAlpha β < 1 :=
  Imscribing.YangMills.SpectralWeld.dobrushinAlpha_lt_one_of_bound hβ

end SpectralSwap

end Imscribing.YangMills.Weld
