module

import Mathlib

/-!
  Judge/BSDBridge.lean
  Comparator-clean Mathlib 4 BSD bridge, ported from p4ramill
  (Imscribing/BSD/BSDBridge.lean + the Hasse-Weil carrier of
  Imscribing/Millennium/BSD_AnalyticVanishingOrder.lean).
  Zero sorrys; axioms strictly [propext, Classical.choice, Quot.sound].
-/

namespace ParaconsistentBSD

/-- Hasse-Weil L-function package for an elliptic curve `W / ℚ`:
    Dirichlet coefficients `a_n`, an entire continuation `L` of
    `∑ a_n n^{-s}` from `Re s > 3/2` to all of `ℂ` (modularity), and the
    agreement witness on the right half-plane. -/
structure HasseWeilLFunction where
  /-- The Dirichlet coefficients `a_n` of `L(W, s)` -/
  aCoeff           : ℕ → ℂ
  /-- Entire analytic continuation of `L(W, s)` across all of `ℂ` -/
  L                : ℂ → ℂ
  /-- Entirety witness: `L` is complex-differentiable everywhere -/
  entire           : Differentiable ℂ L
  /-- Agreement with the Dirichlet series in the right half-plane `Re(s) > 3/2` -/
  agrees_on_halfplane : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L s = LSeries (fun n => aCoeff n) s

end ParaconsistentBSD

namespace Judge.BSDBridge

open Complex Filter

/-- `HasOrderAndLeading L z₀ r c` certifies that `L` has a zero of exact order `r`
    at `z₀` with nonzero leading Taylor coefficient `c = L^{(r)}(z₀) / r!`. -/
def HasOrderAndLeading (L : ℂ → ℂ) (z₀ : ℂ) (r : ℕ) (c : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = c ∧ c ≠ 0 ∧
    ∀ᶠ z in nhds z₀, L z = (z - z₀) ^ r * g z

/-- Analytic continuation of a Hasse–Weil Dirichlet series from `Re s > 3/2`
    to all of `ℂ` is unique. -/
theorem lseries_continuation_unique (hw : ParaconsistentBSD.HasseWeilLFunction)
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : Differentiable ℂ L₁)
    (hL₂ : Differentiable ℂ L₂)
    (heq₁ : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L₁ s = LSeries (fun n => hw.aCoeff n) s)
    (heq₂ : ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L₂ s = LSeries (fun n => hw.aCoeff n) s) :
    L₁ = L₂ := by
  have ha₁ : AnalyticOnNhd ℂ L₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hL₁
  have ha₂ : AnalyticOnNhd ℂ L₂ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hL₂
  have hU_open : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : {s : ℂ | (3 / 2 : ℝ) < s.re} ∈ nhds (2 : ℂ) :=
    hU_open.mem_nhds (by norm_num)
  have hev : ∀ᶠ s in nhds (2 : ℂ), L₁ s = L₂ s :=
    Filter.mem_of_superset hU_nhds (fun s hs => (heq₁ s hs).trans (heq₂ s hs).symm)
  exact ha₁.eq_of_frequently_eq ha₂ (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- The order of vanishing `r` in `HasOrderAndLeading` is uniquely determined. -/
theorem analyticOrder_unique {L : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ : ℕ} {c₁ c₂ : ℂ}
    (h₁ : HasOrderAndLeading L z₀ r₁ c₁)
    (h₂ : HasOrderAndLeading L z₀ r₂ c₂) :
    r₁ = r₂ := by
  rcases h₁ with ⟨g₁, hg₁, hval₁, hne₁, hev₁⟩
  rcases h₂ with ⟨g₂, hg₂, hval₂, hne₂, hev₂⟩
  have hm : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in nhds z₀, L z = (z - z₀) ^ r₁ • g z :=
    ⟨g₁, hg₁, by rw [hval₁]; exact hne₁, by simpa [smul_eq_mul] using hev₁⟩
  have hn : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in nhds z₀, L z = (z - z₀) ^ r₂ • g z :=
    ⟨g₂, hg₂, by rw [hval₂]; exact hne₂, by simpa [smul_eq_mul] using hev₂⟩
  exact AnalyticAt.unique_eventuallyEq_pow_smul_nonzero hm hn

/-- Once `r` is fixed, the nonzero leading Taylor coefficient `c` is unique. -/
theorem leadingCoeff_unique {L : ℂ → ℂ} {z₀ : ℂ} {r : ℕ} {c₁ c₂ : ℂ}
    (h₁ : HasOrderAndLeading L z₀ r c₁)
    (h₂ : HasOrderAndLeading L z₀ r c₂) :
    c₁ = c₂ := by
  rcases h₁ with ⟨g₁, hg₁, hval₁, _, hev₁⟩
  rcases h₂ with ⟨g₂, hg₂, hval₂, _, hev₂⟩
  have hev_eq : ∀ᶠ z in nhds z₀, (z - z₀) ^ r * g₁ z = (z - z₀) ^ r * g₂ z := by
    filter_upwards [hev₁, hev₂] with z hz₁ hz₂
    exact hz₁.symm.trans hz₂
  have heq_g : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, g₁ z = g₂ z := by
    have hmem : {z₀}ᶜ ∈ nhdsWithin z₀ {z₀}ᶜ := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds hev_eq, hmem] with z hmul hz
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    exact mul_left_cancel₀ (pow_ne_zero r hsub) hmul
  have hg_eq_at : g₁ z₀ = g₂ z₀ :=
    tendsto_nhds_unique hg₁.continuousAt.continuousWithinAt
      (Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq_g) hg₂.continuousAt.continuousWithinAt)
  exact hval₁.symm.trans (hg_eq_at.trans hval₂)

/-- Rank-0 equivalence: `r = 0 ↔ L 1 ≠ 0` whenever `HasOrderAndLeading L 1 r c`. -/
theorem order_zero_iff_central_ne_zero {L : ℂ → ℂ} {r : ℕ} {c : ℂ}
    (h : HasOrderAndLeading L 1 r c) :
    r = 0 ↔ L 1 ≠ 0 := by
  rcases h with ⟨g, _, hval, hne, hev⟩
  have h1 : L 1 = (0 : ℂ) ^ r * c := by
    have hs := hev.self_of_nhds
    simpa [sub_self, hval] using hs
  constructor
  · intro hr
    subst hr
    rw [pow_zero, one_mul] at h1
    rw [h1]
    exact hne
  · intro hL1
    by_contra hr
    rw [zero_pow hr, zero_mul] at h1
    exact hL1 h1

/-- Weak BSD contract for an elliptic curve `W` with Hasse–Weil data `hw`. -/
structure WeakBSDContract (W : WeierstrassCurve ℚ) (hw : ParaconsistentBSD.HasseWeilLFunction)
    [W.IsElliptic] where
  mordellWeilRank : ℕ
  rank_matches_finrank : mordellWeilRank = Module.finrank ℤ W.toAffine.Point
  rank_zero_iff_finite : mordellWeilRank = 0 ↔ Finite W.toAffine.Point
  leadingCoeff : ℂ
  order_equals_rank : HasOrderAndLeading hw.L 1 mordellWeilRank leadingCoeff

/-- Strong BSD contract packaging the exact leading Taylor coefficient invariants. -/
structure StrongBSDContract (W : WeierstrassCurve ℚ) (hw : ParaconsistentBSD.HasseWeilLFunction)
    [W.IsElliptic] where
  mordellWeilRank : ℕ
  rank_matches_finrank : mordellWeilRank = Module.finrank ℤ W.toAffine.Point
  rank_zero_iff_finite : mordellWeilRank = 0 ↔ Finite W.toAffine.Point
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  regulator : ℝ
  regulator_pos : 0 < regulator
  tamagawaProduct : ℕ
  tamagawaProduct_pos : 0 < tamagawaProduct
  shaOrder : ℕ
  shaOrder_pos : 0 < shaOrder
  torsionOrder : ℕ
  torsionOrder_pos : 0 < torsionOrder
  taylor_leading_formula :
    HasOrderAndLeading hw.L 1 mordellWeilRank
      (((realPeriod * regulator * (tamagawaProduct : ℝ) * (shaOrder : ℝ)) /
        ((torsionOrder : ℝ) ^ 2) : ℝ) : ℂ)

/-- Strong BSD implies Weak BSD (contract projection). -/
noncomputable def weakBSDOfStrong {W : WeierstrassCurve ℚ} {hw : ParaconsistentBSD.HasseWeilLFunction}
    [W.IsElliptic] (S : StrongBSDContract W hw) : WeakBSDContract W hw where
  mordellWeilRank := S.mordellWeilRank
  rank_matches_finrank := S.rank_matches_finrank
  rank_zero_iff_finite := S.rank_zero_iff_finite
  leadingCoeff :=
    (((S.realPeriod * S.regulator * (S.tamagawaProduct : ℝ) * (S.shaOrder : ℝ)) /
      ((S.torsionOrder : ℝ) ^ 2) : ℝ) : ℂ)
  order_equals_rank := S.taylor_leading_formula

/-- Any weak BSD contract closes the central-nonvanishing ↔ finite-Mordell–Weil
    equivalence for every entire continuation of the Dirichlet series. -/
theorem weakBSD_central_ne_zero_iff_finite {W : WeierstrassCurve ℚ}
    (hw : ParaconsistentBSD.HasseWeilLFunction) [W.IsElliptic]
    (C : WeakBSDContract W hw) :
    (∀ L' : ℂ → ℂ,
      (Differentiable ℂ L' ∧ ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L' s = LSeries (fun n => hw.aCoeff n) s) →
      L' 1 ≠ 0) ↔ Finite W.toAffine.Point := by
  have hord : C.mordellWeilRank = 0 ↔ hw.L 1 ≠ 0 :=
    order_zero_iff_central_ne_zero C.order_equals_rank
  have hfin : hw.L 1 ≠ 0 ↔ Finite W.toAffine.Point :=
    hord.symm.trans C.rank_zero_iff_finite
  constructor
  · intro hall
    exact hfin.mp (hall hw.L ⟨hw.entire, hw.agrees_on_halfplane⟩)
  · intro hpt L' ⟨hL'diff, hL'eq⟩
    have hEq : L' = hw.L :=
      lseries_continuation_unique hw hL'diff hw.entire hL'eq hw.agrees_on_halfplane
    rw [hEq]
    exact hfin.mpr hpt

end Judge.BSDBridge
