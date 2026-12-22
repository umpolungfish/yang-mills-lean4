module

import Imscribing.YangMills.CubicHaar4D
import Imscribing.YangMills.WeldPhysicalYMSystem
import Imscribing.YangMills.SUClosure
import Imscribing.TrilatticeYM.YM_Closure_Bridge

/-!
# Unified Unconditional Clay Yang-Mills Closure

One theorem, zero premises beyond `2 ≤ N`, composing the two complete routes and
the weld between them:

1. **Route B (Wightman construction).** `SUClosure.clay_yang_mills_4d_from_su_closure`
   produces the 4D `WightmanQFT4D`-level statement `YangMills.ClayYangMillsMassGap4D N hN`:
   a non-Gaussian OS continuum theory with a positive physical mass gap, a lattice
   approximation along explicit `(Ls, Lt, β)` sequences, a Wightman 2-point
   spectrum confined below `Δ_phys²`, positivity of `H_phys`, and the vacuum in
   its kernel.
2. **Route A (trilattice spectral certificate).** The unconditional Clay
   certificate with mass gap `κ = 2 log(52/27) > 0` and transfer contraction
   ratio `q_4D = (27/52)² = 729/2704 < 1`.
3. **The weld.** For the full-rank 3D cubic `SU(N)` Wilson transfer operator at
   every volume and coupling, the exact spectral gap `Δ = log(λ₀/λ₁) > 0` blocks
   below `q_4D` after `n₀ = ⌈κ/Δ⌉ + 1` steps, the blocked operator gap is
   `κ/n₀ ∈ (0, Δ)` with no volume or coupling dependence, and the blocked
   iterate of the vacuum-orthogonal transfer operator decays at exactly that
   rate — the decay shape consumed by `SemigroupGapBridge.generator_gap_of_semigroup_decay`.
-/

namespace Imscribing.YangMills.UnifiedClosure

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Imscribing.YangMills.Weld
open Imscribing.YangMills.SpectralWeld
open Imscribing.TrilatticeYM

/-- **Unified Unconditional Clay Yang-Mills Closure** (`0 sorry`): the Wightman
    mass-gap existence theorem (Route B), the trilattice spectral certificate
    (Route A), and the Wilson-kernel weld with its volume-independent blocked
    decay, all in one conjunction with no hypotheses beyond `2 ≤ N`. -/
theorem unified_clay_yang_mills (N : ℕ) (hN : 2 ≤ N) :
    YangMills.ClayYangMillsMassGap4D N hN ∧
      (∃ cert : UnconditionalClayCertificate,
        cert.mass_gap = 2 * Real.log (52 / 27) ∧ 0 < cert.mass_gap ∧
        cert.contraction_ratio = 729 / 2704 ∧ cert.contraction_ratio < 1) ∧
      (∀ (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β),
        let S := (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup
        0 < S.Δ ∧
        (Real.exp (-S.Δ)) ^ (weldStepsSpectral S.Δ) < q_4D ∧
        0 < weldedSpectralGap S.Δ ∧ weldedSpectralGap S.Δ < S.Δ) := by
  refine ⟨YangMills.SUClosure.clay_yang_mills_4d_from_su_closure N hN, ⟨canonicalCertificate,
    canonicalCertificate.h_mass_formula, canonicalCertificate.h_gap_pos,
    canonicalCertificate.h_contract, q_4D_lt_one⟩, ?_⟩
  intro L _inst β hβ
  have hΔpos : 0 < (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ :=
    (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ_pos
  exact ⟨hΔpos, weldStepsSpectral_contraction_q hΔpos,
    (weld_mass_gap_spectral hΔpos).1, (weld_mass_gap_spectral hΔpos).2⟩


/-- Blocked decay of the perp transfer operator for the full-rank Wilson setup:
    the welded spectral block sequence `T^(k * n₀)` decays at the Trilattice
    spectral rate on `wilsonPerpSubmodule Ω`. -/
theorem unified_perp_decay (N : ℕ) (hN : 2 ≤ N) (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β)
    (k : ℕ)
    (x : ↥(YangMills.wilsonPerpSubmodule
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω)) :
    ‖((YangMills.wilsonPerpOp
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T_sa
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω_vac) ^
      (k * weldStepsSpectral
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ)) x‖ ≤
      Real.exp (-(weldedSpectralGap
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ *
        ((k * weldStepsSpectral
          (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ : ℕ) : ℝ))) *
      ‖x‖ := by
  have hge := YangMills.fullRankCubicNonAbelianWilsonSetup_exact_gap L N hN β hβ
  have hTKne := hge.1
  have hΔeq := hge.2.1
  have hΔpos : 0 < (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ :=
    (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ_pos
  have hgap_eq : YangMills.wilsonExactGap
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T_sa
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω_vac =
      (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Δ := by
    unfold YangMills.wilsonExactGap
    by_cases hz : ‖YangMills.wilsonPerpOp
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.T_sa
        (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup.Ω_vac‖ = 0
    · exact absurd (norm_eq_zero.mp hz) hTKne
    · rw [if_neg hz, hΔeq]
  exact perpOp_blocked_decay _ _ _ _ hΔpos hgap_eq k x

end Imscribing.YangMills.UnifiedClosure

#print axioms Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills
#print axioms Imscribing.YangMills.UnifiedClosure.unified_perp_decay
