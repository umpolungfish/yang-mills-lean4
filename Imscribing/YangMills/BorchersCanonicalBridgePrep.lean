module

import all Imscribing.YangMills.CanonicalFiniteVolumeBorchers4D
import all Imscribing.YangMills.CanonicalWilsonHaar4D
import Mathlib.Topology.Metrizable.Basic

/-!
# Canonical Borchers bridge: point algebra, shift calculus, density and measure

Parts 1-3 of the bridge: centered half-torus point algebra, positivity-driven
vanishing of `PosSchwartzSubmodule` test functions, Schwartz shift calculus,
reflection covariance of the spatial plaquette density, and invariance of
`wilsonHaarLinkMeasure` under the OS link reflection.
-/

noncomputable section

namespace Imscribing.YangMills.BorchersCanonicalBridge

open scoped Topology
open Filter MeasureTheory
open Imscribing.YangMills.ClaySpec
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D
open Imscribing.YangMills.LatticeRP4D
open Imscribing.YangMills.LatticeOSRP4D
open Imscribing.YangMills.LatticeSchwingerRP4D
open Imscribing.YangMills.CenteredTranslation4D
open Imscribing.YangMills.CanonicalHaar4D
open Imscribing.YangMills.CanonicalHalfRP4D
open Imscribing.YangMills.CanonicalLatticeBorchers
open Imscribing.YangMills.CanonicalFVBorchers4D
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.ConcreteTensorSchwartz
open Imscribing.YangMills.ConcreteSchwartzShiftAndReflect
open Imscribing.YangMills.ConcreteReflectOps
open Imscribing.YangMills.ConcreteMinimalReduction


/-! ### Part 1: point algebra on the centered half torus -/

/-- Time value of the reflected site: `reflectSite` maps slice `v` to `2M-1-v`. -/
theorem reflectSite_val_time {M : ℕ} [NeZero M] (x : Lat4 (2 * M)) :
    ((reflectSite (2 * M) x) 0).val = 2 * M - 1 - (x 0).val := by
  have hlt : (x 0).val < 2 * M := ZMod.val_lt (x 0)
  simp only [reflectSite, ↓reduceIte]
  have hsub : ((x 0).val + (2 * M - 1 - (x 0).val) + 1 : ℕ) = 2 * M := by omega
  have hz : (((x 0).val + (2 * M - 1 - (x 0).val) + 1 : ℕ) : ZMod (2 * M)) = 0 := by
    rw [hsub]; exact ZMod.natCast_self (2 * M)
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hz
  have heq : (-(x 0 + 1) : ZMod (2 * M)) = ((2 * M - 1 - (x 0).val : ℕ) : ZMod (2 * M)) := by
    linear_combination -hz
  rw [heq, ZMod.val_natCast_of_lt (by omega)]

/-- Centered coordinate below the half point is the raw representative. -/
theorem centeredCoord_of_lt {M : ℕ} [NeZero M] {v : ZMod (2 * M)} (hv : v.val < M) :
    centeredCoord (2 * M) v = (v.val : ℤ) := by
  dsimp only [centeredCoord, Imscribing.YangMills.CenteredLattice4D.centeredCoord]
  have hcond : (2 : ℤ) * (v.val : ℤ) < ((2 * M : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (2 : ℕ) * v.val < 2 * M)
  rw [if_pos hcond]

/-- Centered coordinate at or above the half point is the shifted representative. -/
theorem centeredCoord_of_ge {M : ℕ} [NeZero M] {v : ZMod (2 * M)} (hv : M ≤ v.val) :
    centeredCoord (2 * M) v = (v.val : ℤ) - ((2 * M : ℕ) : ℤ) := by
  dsimp only [centeredCoord, Imscribing.YangMills.CenteredLattice4D.centeredCoord]
  have hcond : ¬ (2 : ℤ) * (v.val : ℤ) < ((2 * M : ℕ) : ℤ) := by
    have hlt : (v.val : ℕ) < 2 * M := ZMod.val_lt v
    omega
  rw [if_neg hcond]

/-- Component form of the centered embedding. -/
theorem centeredLatSite_apply {M : ℕ} [NeZero M] (a : ℝ) (x : Lat4 (2 * M)) (ν : Fin 4) :
    (centeredLatSite (2 * M) a x) ν = a * ((centeredCoord (2 * M) (x ν) : ℤ) : ℝ) := by
  dsimp [centeredLatSite]

/-- Component form of the positive-half embedding. -/
theorem posHalfLatSite_apply (M : ℕ) [NeZero M] (a : ℝ) (x : Lat4 (2 * M)) (ν : Fin 4) :
    (posHalfLatSite M a x) ν =
      if ν = 0 then a * (((x 0).val : ℝ) + 1)
      else a * ((centeredCoord (2 * M) (x ν) : ℤ) : ℝ) := by
  dsimp [posHalfLatSite]
  refine Fin.cases ?_ (fun j => ?_) ν
  · simp [Fin.cons_zero]
  · simp [Fin.cons_succ, Fin.succ_ne_zero]

/-- **Half-torus shift identity:** on the positive half, the positive-half
embedding is the centered embedding shifted by `+a * e_0`. -/
theorem posHalfLatSite_eq_centered_shift {M : ℕ} [NeZero M] (a : ℝ) {x : Lat4 (2 * M)}
    (hx : (x 0).val < M) :
    posHalfLatSite M a x = centeredLatSite (2 * M) a x - ((-a) • stdBasis4 0) := by
  ext μ
  have h1 := posHalfLatSite_apply M a x μ
  have h2 := centeredLatSite_apply (M := M) a x μ
  have h3 : ((-a) • stdBasis4 0) μ = if μ = 0 then -a else 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, stdBasis4_apply]
    by_cases hμ : μ = 0 <;> simp [hμ]
  by_cases hμ : μ = 0
  · subst hμ
    rw [PiLp.sub_apply, h3, h1, if_pos rfl, h2, centeredCoord_of_lt hx, if_pos rfl]
    push_cast
    ring
  · rw [PiLp.sub_apply, h3, h1, if_neg hμ, h2, if_neg hμ, sub_zero]

/-- Componentwise action of the tuple time reflection: time negated, spatial fixed. -/
theorem timeReflectCLM_apply_components {n : ℕ} (w : Fin n → ContinuumInterfaces.Spacetime4)
    (k : Fin n) (ν : Fin 4) :
    (timeReflectCLM n w k) ν = if ν = 0 then -(w k 0) else w k ν := by
  dsimp only [timeReflectCLM]
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, stdBasis4_apply, Fin.isValue]
  split_ifs with hν
  · rw [hν]; ring
  · ring

/-- **Reflected matching:** the time reflection of the centered embedding of the
reflected site equals the positive-half embedding of the original site. -/
theorem timeReflect_centered_reflectSite_eq_posHalf {M : ℕ} [NeZero M] (a : ℝ)
    {x : Lat4 (2 * M)} (hx : (x 0).val < M) :
    timeReflectCLM 1 (fun _ : Fin 1 => centeredLatSite (2 * M) a (reflectSite (2 * M) x)) 0 =
      posHalfLatSite M a x := by
  have hy : M ≤ ((reflectSite (2 * M) x) 0).val := by
    rw [reflectSite_val_time]; omega
  have hval : ((reflectSite (2 * M) x) 0).val = 2 * M - 1 - (x 0).val :=
    reflectSite_val_time x
  ext ν
  have hcomp := timeReflectCLM_apply_components
    (fun _ : Fin 1 => centeredLatSite (2 * M) a (reflectSite (2 * M) x)) 0 ν
  rw [hcomp]
  have htarget := posHalfLatSite_apply M a x ν
  by_cases hν : ν = 0
  · subst hν
    rw [if_pos rfl]
    have hcen : (centeredLatSite (2 * M) a (reflectSite (2 * M) x)) 0
        = -a - a * ((x 0).val : ℝ) := by
      rw [centeredLatSite_apply, centeredCoord_of_ge hy, hval]
      have hlt : (x 0).val < 2 * M := ZMod.val_lt (x 0)
      have hle : (x 0).val ≤ 2 * M - 1 := by omega
      push_cast
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega : (1:ℕ) ≤ 2 * M)]
      push_cast
      ring
    rw [hcen, htarget, if_pos rfl]
    ring
  · rw [if_neg hν]
    have hspatial : (centeredLatSite (2 * M) a (reflectSite (2 * M) x)) ν
        = (centeredLatSite (2 * M) a x) ν := by
      rw [centeredLatSite_apply, centeredLatSite_apply]
      have hrefl_coord : (reflectSite (2 * M) x) ν = x ν := by
        dsimp [reflectSite]; rw [if_neg hν]
      rw [hrefl_coord]
    rw [hspatial, htarget, if_neg hν, centeredLatSite_apply]

/-! ### Positivity-driven vanishing of `PosSchwartzSubmodule` test functions -/

/-- Evaluation characterization: a positive-time Schwartz test function of positive
degree vanishes unless every time coordinate is strictly positive. -/
theorem posSchwartz_time_pos {n : ℕ} (fn : PosSchwartzSubmodule n) (hn : n ≠ 0)
    {w : Fin n → ContinuumInterfaces.Spacetime4} (hw : fn.1 w ≠ 0) (i : Fin n) :
    0 < (w i) 0 :=
  (Or.elim fn.2 (fun h0 => absurd h0 hn) fun hpos => hpos w hw i)

/-- **Vanishing on reflected positive-half tuples:** if some first-stage lattice
coordinate lies on the positive half, the reflected centered tuple has a
nonpositive time component and the test function vanishes. -/
theorem reflectConjSchwartz_vanishes_pos_half {M m : ℕ} [NeZero M] {a : ℝ} (ha : 0 < a)
    (fm : PosSchwartzSubmodule m) (hm : m ≠ 0) {z : Fin m → Lat4 (2 * M)}
    (hz : ∃ k, ((z k) 0).val < M) :
    ConcreteReflectOps.reflectConjSchwartz m fm.1
        (fun k => centeredLatSite (2 * M) a (z k)) = 0 := by
  obtain ⟨k, hk⟩ := hz
  by_contra hne
  have hstar : fm.1 (euclidTimeReflect m (fun k' => centeredLatSite (2 * M) a (z k'))) ≠ 0 := by
    have heqapp : ConcreteReflectOps.reflectConjSchwartz m fm.1
        (fun k' => centeredLatSite (2 * M) a (z k'))
        = star (fm.1 (euclidTimeReflect m (fun k' => centeredLatSite (2 * M) a (z k')))) :=
      ConcreteReflectOps.reflectConjSchwartz_apply m fm.1 _
    rw [heqapp] at hne
    exact fun h0 => hne (by rw [h0]; simp)
  have hpt := posSchwartz_time_pos fm hm hstar k
  have hcomp : ((euclidTimeReflect m (fun k' => centeredLatSite (2 * M) a (z k'))) k) 0
      = -(a * (((z k) 0).val : ℝ)) := by
    have heq : euclidTimeReflect m (fun k' => centeredLatSite (2 * M) a (z k'))
        = timeReflectCLM m (fun k' => centeredLatSite (2 * M) a (z k')) := rfl
    have h1 := timeReflectCLM_apply_components
      (fun k' => centeredLatSite (2 * M) a (z k')) k 0
    rw [heq, h1]
    simp only [Fin.isValue, if_true]
    rw [centeredLatSite_apply, centeredCoord_of_lt hk]
    push_cast
    ring
  rw [hcomp] at hpt
  have hge : 0 ≤ (a : ℝ) * (((z k) 0).val : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg _)
  linarith

/-! ### Part 1b: Schwartz shift calculus and half-torus vanishing -/

/-- Coercion of the shifted-minus-original Schwartz function. -/
private lemma shiftPos_sub_apply {n : ℕ} (v : Fin n → ContinuumInterfaces.Spacetime4)
    (f : EuclideanSchwartz n) (x : Fin n → ContinuumInterfaces.Spacetime4) :
    (shiftPos v f - f) x = f (x - v) - f x := rfl

/-- Coercion of a shifted Schwartz function. -/
private lemma shiftPos_apply {n : ℕ} (v : Fin n → ContinuumInterfaces.Spacetime4)
    (f : EuclideanSchwartz n) (x : Fin n → ContinuumInterfaces.Spacetime4) :
    (shiftPos v f) x = f (x - v) := rfl

/-- Continuity of `a ↦ -a * e_0` in every tuple slot. -/
private lemma continuous_negA_stdBasis {n : ℕ} : Continuous fun a : ℝ =>
    (fun _ : Fin n => (-a) • stdBasis4 0 : Fin n → ContinuumInterfaces.Spacetime4) := by
  refine continuous_pi fun k => ?_
  exact (continuous_id.neg).smul continuous_const

/-- The norm of the shift vector `-a * e_0` tends to `0` with `a`. -/
private lemma norm_negA_stdBasis_tendsto {n : ℕ} :
    Tendsto (fun a : ℝ =>
      ‖(fun _ : Fin n => (-a) • stdBasis4 0 : Fin n → ContinuumInterfaces.Spacetime4)‖)
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun a : ℝ =>
      ‖(fun _ : Fin n => (-a) • stdBasis4 0 : Fin n → ContinuumInterfaces.Spacetime4)‖ :=
    continuous_norm.comp continuous_negA_stdBasis
  have ht3 := hc.tendsto 0
  simp only [neg_zero, zero_smul] at ht3
  have hlim : (fun _ : Fin n => (0 : ContinuumInterfaces.Spacetime4)) = 0 := by
    funext k; simp
  rw [hlim, norm_zero] at ht3
  exact ht3

/-- **Continuous Schwartz shift continuity:** `shiftPos (-a e_0) gn - gn -> 0` in every
Schwartz seminorm `SchwartzMap.seminorm ℂ j 0` as `a -> 0`. -/
theorem schwartz_shiftPos_sub_seminorm_tendsto_zero {n : ℕ} (gn : EuclideanSchwartz n)
    (j : ℕ) :
    Tendsto (fun a : ℝ =>
      SchwartzMap.seminorm ℂ j 0
        (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn)) (𝓝 0) (𝓝 0) := by
  set S0 : ℝ := SchwartzMap.seminorm ℂ 0 1 gn with hS0
  set S1 : ℝ := SchwartzMap.seminorm ℂ (j + 1) 1 gn with hS1
  have hS0nn : 0 ≤ S0 := by
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ gn 1 0
    calc (0:ℝ) ≤ ‖iteratedFDeriv ℝ 1 (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) 0‖ :=
        norm_nonneg _
      _ ≤ S0 := h
  have hS1nn : 0 ≤ S1 := by
    have h := SchwartzMap.le_seminorm ℂ (j + 1) 1 gn 0
    have hnn : 0 ≤ ‖(0 : Fin n → ContinuumInterfaces.Spacetime4)‖ ^ (j + 1) *
        ‖iteratedFDeriv ℝ 1 (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) 0‖ :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    exact hnn.trans h
  have hd : ∀ z : Fin n → ContinuumInterfaces.Spacetime4,
      DifferentiableAt ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z :=
    fun z => (gn.smooth'.differentiable (by simp)).differentiableAt
  have hfderiv_bd : ∀ z : Fin n → ContinuumInterfaces.Spacetime4,
      ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖ ≤ S0 := by
    intro z
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ gn 1 z
    rwa [norm_iteratedFDeriv_one, ← hS0] at h
  have hMVT : ∀ (w x : Fin n → ContinuumInterfaces.Spacetime4),
      ‖gn (x - w) - gn x‖ ≤ S0 * ‖w‖ := by
    intro w x
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := ⇑gn)
      (fun z _ => hd z) (fun z _ => hfderiv_bd z) (Set.mem_univ x) (Set.mem_univ (x - w))
    have hab : (x - w) - x = -w := by abel
    rw [hab, norm_neg] at h
    exact h
  have hseg : ∀ (w x : Fin n → ContinuumInterfaces.Spacetime4), 1 < ‖x‖ → 2 * ‖w‖ ≤ ‖x‖ →
      ‖gn (x - w) - gn x‖ ≤ S1 * 2 ^ (j + 1) * ‖w‖ / ‖x‖ ^ (j + 1) := by
    intro w x hx1 hx2
    have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
    have hb : ∀ z ∈ segment ℝ x (x - w),
        ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖
          ≤ S1 * 2 ^ (j + 1) / ‖x‖ ^ (j + 1) := by
      intro z hz
      obtain ⟨p, q, hp, hq, hpq, hzpq⟩ := hz
      have hzw : z = x - q • w := by
        rw [← hzpq, smul_sub, add_sub, ← add_smul, hpq, one_smul]
      have hzge : ‖x‖ / 2 ≤ ‖z‖ := by
        rw [hzw]
        have h1 : ‖x‖ - ‖q • w‖ ≤ ‖x - q • w‖ := norm_sub_norm_le x (q • w)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq] at h1
        have h2 : q * ‖w‖ ≤ ‖w‖ := by
          have hwnonneg : 0 ≤ ‖w‖ := norm_nonneg _
          nlinarith
        linarith
      have hder : ‖z‖ ^ (j + 1) *
          ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖ ≤ S1 := by
        have hget := SchwartzMap.le_seminorm ℂ (j + 1) 1 gn z
        rwa [norm_iteratedFDeriv_one, ← hS1] at hget
      have hpow : ‖x‖ ^ (j + 1) ≤ 2 ^ (j + 1) * ‖z‖ ^ (j + 1) := by
        have hx2z : ‖x‖ ≤ 2 * ‖z‖ := by linarith
        calc ‖x‖ ^ (j + 1) ≤ (2 * ‖z‖) ^ (j + 1) := pow_le_pow_left₀ (by linarith) hx2z _
          _ = 2 ^ (j + 1) * ‖z‖ ^ (j + 1) := by rw [mul_pow]
      have hprod : ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖
          * ‖x‖ ^ (j + 1) ≤ S1 * 2 ^ (j + 1) := by
        calc ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖ * ‖x‖ ^ (j + 1)
            ≤ ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖
                * (2 ^ (j + 1) * ‖z‖ ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = 2 ^ (j + 1) * (‖z‖ ^ (j + 1) *
                ‖fderiv ℝ (⇑gn : (Fin n → ContinuumInterfaces.Spacetime4) → ℂ) z‖) := by ring
          _ ≤ 2 ^ (j + 1) * S1 := mul_le_mul_of_nonneg_left hder (by positivity)
          _ = S1 * 2 ^ (j + 1) := mul_comm _ _
      rw [le_div_iff₀ (pow_pos hxpos (j + 1))]
      exact hprod
    have h := (convex_segment x (x - w)).norm_image_sub_le_of_norm_fderiv_le (f := ⇑gn)
      (fun z _ => hd z) hb (left_mem_segment ℝ x (x - w))
      (right_mem_segment ℝ x (x - w))
    have hab : (x - w) - x = -w := by abel
    rw [hab, norm_neg] at h
    have hne : (‖x‖ ^ (j + 1) : ℝ) ≠ 0 := ne_of_gt (pow_pos hxpos (j + 1))
    rw [le_div_iff₀ (pow_pos hxpos (j + 1))]
    calc ‖gn (x - w) - gn x‖ * ‖x‖ ^ (j + 1)
        ≤ (S1 * 2 ^ (j + 1) / ‖x‖ ^ (j + 1)) * ‖w‖ * ‖x‖ ^ (j + 1) :=
          mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg x) (j + 1))
      _ = S1 * 2 ^ (j + 1) * ‖w‖ := by field_simp
  have hnonneg : ∀ a : ℝ,
      0 ≤ SchwartzMap.seminorm ℂ j 0
        (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn) := by
    intro a
    have h := SchwartzMap.le_seminorm ℂ j 0
      (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn) 0
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg (iteratedFDeriv ℝ 0
        (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn) 0)) |>.trans h
  have hbound : ∀ a : ℝ,
      2 * ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
            Fin n → ContinuumInterfaces.Spacetime4)‖ < 1 →
      SchwartzMap.seminorm ℂ j 0
        (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn)
        ≤ ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
              Fin n → ContinuumInterfaces.Spacetime4)‖ * (S0 + 2 ^ (j + 1) * S1) := by
    intro a hva
    set v : Fin n → ContinuumInterfaces.Spacetime4 :=
      (fun _ : Fin n => (-a) • stdBasis4 0) with hvdef
    have hvp : 0 ≤ ‖v‖ := norm_nonneg _
    refine SchwartzMap.seminorm_le_bound ℂ j 0 _ (by positivity) fun x => ?_
    rw [norm_iteratedFDeriv_zero, shiftPos_sub_apply]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · calc ‖x‖ ^ j * ‖gn (x - v) - gn x‖
        ≤ (1:ℝ) * ‖gn (x - v) - gn x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg x) hx) (norm_nonneg _)
      _ = ‖gn (x - v) - gn x‖ := by rw [one_mul]
      _ ≤ S0 * ‖v‖ := hMVT v x
      _ ≤ ‖v‖ * (S0 + 2 ^ (j + 1) * S1) := by
          have hstep : ‖v‖ * (S0 + 2 ^ (j + 1) * S1)
              = S0 * ‖v‖ + (2 ^ (j + 1) * S1) * ‖v‖ := by ring
          rw [hstep]
          have hsign : 0 ≤ (2 ^ (j + 1) * S1) * ‖v‖ :=
            mul_nonneg (mul_nonneg (by positivity) hS1nn) hvp
          exact le_add_of_nonneg_right hsign
    · have hx2 : 2 * ‖v‖ ≤ ‖x‖ := by linarith
      have hm := hseg v x hx hx2
      have hxpos2 : 0 < ‖x‖ := lt_trans zero_lt_one hx
      calc ‖x‖ ^ j * ‖gn (x - v) - gn x‖
          ≤ ‖x‖ ^ j * (S1 * 2 ^ (j + 1) * ‖v‖ / ‖x‖ ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg x) j)
        _ = S1 * 2 ^ (j + 1) * ‖v‖ / ‖x‖ := by
            field_simp
            rw [pow_succ]
            ring
        _ ≤ S1 * 2 ^ (j + 1) * ‖v‖ := by
            have h1 : (1:ℝ) ≤ ‖x‖ := hx.le
            have hsign : 0 ≤ S1 * 2 ^ (j + 1) * ‖v‖ :=
              mul_nonneg (mul_nonneg hS1nn (by positivity)) hvp
            have h2 : (S1 * 2 ^ (j + 1) * ‖v‖) * 1
                ≤ (S1 * 2 ^ (j + 1) * ‖v‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hS1nn (by positivity)) hvp)
            rw [div_le_iff₀ hxpos2]
            rwa [mul_one] at h2
        _ ≤ ‖v‖ * (S0 + 2 ^ (j + 1) * S1) := by
            have hstep : ‖v‖ * (S0 + 2 ^ (j + 1) * S1)
                = S1 * 2 ^ (j + 1) * ‖v‖ + S0 * ‖v‖ := by ring
            rw [hstep]
            exact le_add_of_nonneg_right (mul_nonneg hS0nn hvp)
  have vsmall : ∀ᶠ a in 𝓝 (0:ℝ),
      2 * ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
        Fin n → ContinuumInterfaces.Spacetime4)‖ < 1 := by
    have hpre : ∀ᶠ a in 𝓝 (0:ℝ),
        ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
          Fin n → ContinuumInterfaces.Spacetime4)‖ < (1:ℝ) / 2 :=
      tendsto_def.mp norm_negA_stdBasis_tendsto (Set.Iio ((1:ℝ) / 2))
        (Iio_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))
    exact hpre.mono fun a ha => by linarith
  have hg : Tendsto (fun a : ℝ =>
      ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
        Fin n → ContinuumInterfaces.Spacetime4)‖ * (S0 + 2 ^ (j + 1) * S1))
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ =>
        ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
          Fin n → ContinuumInterfaces.Spacetime4)‖ * (S0 + 2 ^ (j + 1) * S1))
        (𝓝 0) (𝓝 ((0:ℝ) * (S0 + 2 ^ (j + 1) * S1))) :=
      norm_negA_stdBasis_tendsto.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => S0 + 2 ^ (j + 1) * S1)
          (𝓝 0) (𝓝 (S0 + 2 ^ (j + 1) * S1)))
    rwa [zero_mul] at h1
  have hft : ∀ᶠ a in 𝓝 (0:ℝ),
      SchwartzMap.seminorm ℂ j 0
        (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn - gn)
        ≤ ‖(fun _ : Fin n => (-a) • stdBasis4 0 :
              Fin n → ContinuumInterfaces.Spacetime4)‖ * (S0 + 2 ^ (j + 1) * S1) := by
    filter_upwards [vsmall] with a hva
    exact hbound a hva
  exact squeeze_zero' (Eventually.of_forall hnonneg) hft hg

/-- **Shift evaluation on positive-half tuples:** shifting by `-a * e_0` converts the
centered embedding of an all-positive tuple into the positive-half embedding. -/
theorem shiftPos_eval_pos {M n : ℕ} [NeZero M] {a : ℝ}
    (gn : EuclideanSchwartz n) {ys : Fin n → Lat4 (2 * M)}
    (hys : ∀ k, ((ys k) 0).val < M) :
    shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn
        (fun k => centeredLatSite (2 * M) a (ys k))
      = gn (fun k => posHalfLatSite M a (ys k)) := by
  rw [shiftPos_apply]
  congr 1
  funext k
  rw [Pi.sub_apply]
  exact (posHalfLatSite_eq_centered_shift a (hys k)).symm

/-- **Vanishing on the negative half:** if some tuple coordinate lies at or beyond the
half point, the `-a * e_0`-shifted centered tuple has a nonpositive time component
there, and a positive-degree `PosSchwartzSubmodule` test function vanishes. -/
theorem shiftPos_vanishes_neg_half {M n : ℕ} [NeZero M] {a : ℝ} (ha : 0 < a)
    (gn : PosSchwartzSubmodule n) (hn : n ≠ 0) {xs : Fin n → Lat4 (2 * M)}
    (hx : ∃ k, M ≤ ((xs k) 0).val) :
    shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn.1
        (fun k => centeredLatSite (2 * M) a (xs k)) = 0 := by
  obtain ⟨k, hk⟩ := hx
  by_contra hne
  have hshift : (shiftPos (fun _ : Fin n => (-a) • stdBasis4 0) gn.1)
      (fun k => centeredLatSite (2 * M) a (xs k))
      = gn.1 ((fun k => centeredLatSite (2 * M) a (xs k))
        - (fun _ : Fin n => (-a) • stdBasis4 0)) := rfl
  rw [hshift] at hne
  have hpt := posSchwartz_time_pos gn hn hne k
  have hval_lt : ((xs k) 0).val < 2 * M := ZMod.val_lt (xs k 0)
  have htime : (((fun k' => centeredLatSite (2 * M) a (xs k'))
      - (fun _ : Fin n => (-a) • stdBasis4 0)) k) 0 ≤ 0 := by
    simp only [Pi.sub_apply]
    rw [PiLp.sub_apply, centeredLatSite_apply, centeredCoord_of_ge hk]
    have hsb : ((-a) • stdBasis4 0 : ContinuumInterfaces.Spacetime4) 0 = -a := by
      simp [stdBasis4_apply]
    rw [hsb]
    push_cast
    have hle2 : (xs k 0).val ≤ 2 * M - 1 := by omega
    have h1 : ((xs k 0).val : ℝ) - 2 * ((M : ℝ)) + 1 ≤ 0 := by
      have hc : ((xs k 0).val : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast hle2
      have hc2 : ((2 * M - 1 : ℕ) : ℝ) = 2 * ((M : ℝ)) - 1 := by
        rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      rw [hc2] at hc
      linarith
    have h3 : (0 : ℝ) ≤ (a : ℝ) * -(((xs k 0).val : ℝ) - 2 * ((M : ℝ)) + 1) :=
      mul_nonneg ha.le (by linarith)
    have h4 : (a : ℝ) * -(((xs k 0).val : ℝ) - 2 * ((M : ℝ)) + 1)
        = -((a : ℝ) * (((xs k 0).val : ℝ) - 2 * ((M : ℝ))) + a) := by ring
    linarith [h3, h4]
  linarith

/-! ### Part 2: Reflection covariance of the spatial plaquette density

`spatialPlaqDensity` only involves spatial links `μ, ν ∈ Fin 3` at the four corners
`x, x + e_i, x + e_j, x + e_i + e_j`. Since `reflectSite` fixes spatial coordinates and
commutes with spatial steps, the density is exactly reflection covariant:
`spatialPlaqDensity N L (linkReflect U) x = spatialPlaqDensity N L U (reflectSite L x)`,
with no half-torus restriction. -/

section Part2Density

/- `reflectSite`, `linkReflect`, `stepDir`, `plaquetteHolonomy`, `realTrace` are already
in scope via the `LatticeRP4D` / `WilsonLattice4D` / `LatticeSchwingerRP4D` opens above. -/

private lemma refl_add_stepDir_spatial {L : ℕ} (x : Lat4 L) {μ : Fin 4} (hμ : μ ≠ 0) :
    reflectSite L (x + stepDir L μ) = reflectSite L x + stepDir L μ := by
  ext ν
  by_cases hν : ν = 0
  · subst hν; simp [reflectSite, stepDir, hμ.symm]
  · simp [reflectSite, stepDir, hν]

private lemma linkReflect_apply_spatial {N L : ℕ} (U : LinkConfig N L) (x : Lat4 L)
    {ν : Fin 4} (hν : ν ≠ 0) :
    linkReflect U x ν = U (reflectSite L x) ν := by
  simp only [linkReflect, if_neg hν]

/-- **Spatial plaquette holonomy is Θ-covariant**: for spatial directions `i, j ∈ Fin 3`,
    `plaquetteHolonomy (linkReflect U) x i.succ j.succ = plaquetteHolonomy U (reflectSite L x) i.succ j.succ`. -/
private lemma plaquetteHolonomy_linkReflect_spatial {N L : ℕ} (U : LinkConfig N L) (x : Lat4 L)
    (i j : Fin 3) :
    plaquetteHolonomy (linkReflect U) x i.succ j.succ =
      plaquetteHolonomy U (reflectSite L x) i.succ j.succ := by
  have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hne0j : j.succ ≠ 0 := Fin.succ_ne_zero j
  have h1 : linkReflect U x i.succ = U (reflectSite L x) i.succ :=
    linkReflect_apply_spatial U x hne0
  have h2 : linkReflect U (x + stepDir L i.succ) j.succ
      = U (reflectSite L x + stepDir L i.succ) j.succ := by
    rw [linkReflect_apply_spatial _ _ hne0j, refl_add_stepDir_spatial x hne0]
  have h3 : linkReflect U (x + stepDir L j.succ) i.succ
      = U (reflectSite L x + stepDir L j.succ) i.succ := by
    rw [linkReflect_apply_spatial _ _ hne0, refl_add_stepDir_spatial x hne0j]
  have h4 : linkReflect U x j.succ = U (reflectSite L x) j.succ :=
    linkReflect_apply_spatial U x hne0j
  simp only [plaquetteHolonomy, h1, h2, h3, h4]

/-- **Part 2 main theorem:** the spatial plaquette density is reflection covariant
    with no half-torus restriction. -/
theorem spatialPlaqDensity_linkReflect (N L : ℕ) [NeZero N] (U : LinkConfig N L)
    (x : Lat4 L) :
    spatialPlaqDensity N L (linkReflect U) x =
      spatialPlaqDensity N L U (reflectSite L x) := by
  unfold spatialPlaqDensity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [plaquetteHolonomy_linkReflect_spatial]

end Part2Density

/-! ### Part 3: Invariance of `wilsonHaarLinkMeasure` under the OS link reflection

`linkReflect` is the composition pattern of the time/spatial-split pipeline in
`CanonicalWilsonHaar4D`: the temporal leg is the bijection
`x ↦ reflectSite L x - stepDir L 0`, the spatial leg is `reflectSite L` itself.
Since product Haar measure is invariant under both legs (the temporal leg also
inverts the time-0 link), the pushforward of `wilsonHaarLinkMeasure` under
`linkReflect` is `wilsonHaarLinkMeasure` itself. -/

section Part3Measure

private lemma lat_add_sub_cancel {L : ℕ} (y s : Lat4 L) : (y + s) - s = y := by
  ext ν; simp

private lemma lat_sub_add_cancel {L : ℕ} (y s : Lat4 L) : (y - s) + s = y := by
  ext ν; simp

/-- The temporal leg of `linkReflect`, `x ↦ reflectSite L x - stepDir L 0`, is a
    bijection of the lattice: it is the composition of the involutive `reflectSite`
    with the translation `y ↦ y - stepDir L 0`. -/
private lemma reflectSite_sub_stepDir_bijective (L : ℕ) :
    Function.Bijective (fun x : Lat4 L => reflectSite L x - stepDir L 0) := by
  have hshift : Function.Bijective (fun y : Lat4 L => y - stepDir L 0) := by
    refine ⟨fun y₁ y₂ hy => ?_, fun y => ⟨y + stepDir L 0, lat_add_sub_cancel _ _⟩⟩
    have hy' : y₁ - stepDir L 0 = y₂ - stepDir L 0 := hy
    rw [← lat_sub_add_cancel y₁ (stepDir L 0), ← lat_sub_add_cancel y₂ (stepDir L 0), hy']
  exact hshift.comp (reflectSite_bijective L)

/-- **Part 3 main theorem:** `wilsonHaarLinkMeasure` is invariant under the Osterwalder–Seiler
    link reflection `linkReflect`. -/
theorem wilsonHaarLinkMeasure_linkReflect (N L : ℕ) [NeZero L] :
    letI := borel (GaugeGroup N)
    Measure.map (linkReflect (N := N) (L := L)) (wilsonHaarLinkMeasure N L)
      = wilsonHaarLinkMeasure N L := by
  letI := borel (GaugeGroup N)
  let e₀ : Lat4 L ≃ Lat4 L :=
    Equiv.ofBijective (fun x : Lat4 L => reflectSite L x - stepDir L 0)
      (reflectSite_sub_stepDir_bijective L)
  let ρ : Lat4 L ≃ Lat4 L :=
    Equiv.ofBijective (reflectSite L) (reflectSite_bijective L)
  have h := wilsonHaar_map_timeInvSpatial_eq N L e₀ ρ
  have hfun : (fun (U : LinkConfig N L) (x : Lat4 L) (μ : Fin 4) =>
      if μ = 0 then (U (⇑e₀ x) 0)⁻¹ else U (⇑ρ x) μ)
      = linkReflect (N := N) (L := L) := rfl
  rwa [hfun] at h

end Part3Measure


end Imscribing.YangMills.BorchersCanonicalBridge
