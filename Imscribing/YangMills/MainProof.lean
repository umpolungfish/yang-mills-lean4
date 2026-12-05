-- Stage 1: lattice foundation, Haar measure, Wilson action, reflection positivity,
-- and Feynman–Kac time-slice equivalence.
import Imscribing.YangMills.Core
import Imscribing.YangMills.SUNHaar
import Imscribing.YangMills.CubicHaar4D
import Imscribing.YangMills.FeynmanKac
import Imscribing.YangMills.LatticeOSReflectionPositivity4D

-- Stage 2: abstract Feshbach–Schur gap, contraction-to-gap, Wilson transfer gap,
-- Dobrushin strong-coupling rate, and Z_N slice symmetry.
import Imscribing.TrilatticeYM.Feshbach
import Imscribing.TrilatticeYM.MassGapBridge
import Imscribing.TrilatticeYM.YM_MassGap_Engine
import Imscribing.YangMills.Wilson4DOp
import Imscribing.YangMills.StrongCouplingDobrushin
import Imscribing.YangMills.SUClosure

-- Stage 3: temporal coarse-graining into PhysicalYMSystem.
import Imscribing.YangMills.WeldSpectralBlock
import Imscribing.YangMills.WeldPhysicalYMSystem

-- Stage 4: infinite-volume loop limit and smeared Schwartz continuum limit.
import Imscribing.YangMills.StrongCouplingInfVol
import Imscribing.YangMills.CanonicalBalabanSubsequentialBridge
import Imscribing.YangMills.BalabanRGToClayMaster
import Imscribing.YangMills.BalabanCoreReduction
import Imscribing.YangMills.BoostGeneratorBridge
import Imscribing.YangMills.UnifiedClosure

-- Stage 5: semigroup coercivity, OS analytic core, and the main discharge.
import Imscribing.YangMills.SemigroupGapBridge
import Imscribing.YangMills.OSPoincareMasterDischarge

/-!
# The single 4D Yang–Mills proof: canonical reading and build entry point

This module is a linear table of contents for one derivation. It adds aliases to
existing declarations; it does not rename, delete, or weaken any theorem.

    Stage 1  ·  4D SU(N) Wilson measure and reflection positivity
    Stage 2  ·  Algebraic spectral engine and the Wilson transfer gap
    Stage 3  ·  Temporal coarse-graining (blocking) lemma
    Stage 4  ·  Thermodynamic and smeared continuum limit
    Stage 5  ·  OS completion, generator coercivity, Wightman main theorem

The headline is `Imscribing.YangMills.BalabanRGMaster.clay_yang_mills_master_discharge`:
a smeared `TestFn4` Wightman QFT with `HasYangMillsUVScaling`, `HasStrictMassGap`,
and a non-vanishing separated two-point function.

Exact realizations, auxiliary closures, and counterexamples are kept separate in
`Imscribing.YangMills.ValidationAppendix`. They are verified results, not stages
of this proof and not alternate headline theorems.
-/

namespace Imscribing.YangMills.Main

/-- Stage 2a. Three-parameter Feshbach–Schur gap: the Schur complement is positive
    below the explicit gap `λ_min(h0, δ, v)`. -/
abbrev feshbach_schur_gap := @Imscribing.TrilatticeYM.three_param_gap

/-- Stage 2a. Completion-of-squares identity behind the Feshbach–Schur lemma. -/
abbrev feshbach_completion_of_squares := @Imscribing.TrilatticeYM.feshbach_completion_of_squares

/-- Stage 2a. Positive-semidefinite Schur-complement equivalence. -/
abbrev feshbach_posSemidef_iff := @Imscribing.TrilatticeYM.feshbach_posSemidef_iff

/-- Stage 2b. Contraction-to-gap: a uniform bound `exp(-m_eff ℓ) ≤ q` gives
    `(-log q)/ℓ ≤ m_eff` and `0 < (-log q)/ℓ`. -/
abbrev contraction_to_gap := @Imscribing.TrilatticeYM.blocked_transfer_gap_bound

/-- Stage 2b. Coercivity of the Feshbach floor `feshbach_gap h0 δ v`. -/
abbrev feshbach_coercivity := @Imscribing.TrilatticeYM.YMMassGap.feshbach_coercive

/-- Stage 2c. Exact full-rank 4D SU(N) Wilson transfer gap `Δ = -log ‖T⊥‖ > 0`. -/
abbrev wilson_transfer_gap := @YangMills.fullRankCubicNonAbelianWilsonSetup_exact_gap

/-- Stage 2c. Abstract spectral gap of a compact positive transfer operator fixed by Ω. -/
abbrev wilson_exact_gap_spec := @YangMills.wilsonExactGap_spec

/-- Stage 2c. Weak-coupling Dobrushin cluster rate below one. -/
abbrev dobrushin_rate_below_one := @Imscribing.YangMills.SpectralWeld.dobrushinAlpha_lt_one_of_bound

/-- Stage 3 alias: Temporal coarse-graining lemma (formerly "the Weld").
    `n₀(Δ) = ⌈κ/Δ⌉ + 1` contracts below `q_4D = (27/52)²` with
    `Δ/(1 + 2Δ/κ) < Δ_weld < Δ`, hence `Δ_weld/Δ → 1` as `Δ → 0⁺`. -/
abbrev temporal_blocking_contraction := @Imscribing.YangMills.SpectralWeld.volume_independent_spectral_weld

/-- Stage 3. Blocking count `n₀(Δ) = ⌈κ/Δ⌉ + 1`. -/
noncomputable abbrev temporal_blocking_steps := @Imscribing.YangMills.SpectralWeld.spectralBlockSteps

/-- Stage 3. Universal contraction threshold `q_4D = (27/52)²`. -/
noncomputable abbrev q_4D := Imscribing.YangMills.SpectralWeld.q4D

/-- Stage 3. Blocked gap `κ/n₀` with zero asymptotic gap loss. -/
noncomputable abbrev temporal_blocking_gap := @Imscribing.YangMills.SpectralWeld.weldedSpectralGap

/-- Stage 3. Construction of `PhysicalYMSystem` from the same Wilson kernel. -/
noncomputable abbrev temporal_blocking_system := @Imscribing.YangMills.Weld.weldPhysicalYMSystem

/-- Stage 4a. Strong-coupling infinite-volume loop limit and positive cluster rate. -/
abbrev infinite_volume_loop_limit := @YangMills.strongCoupling_infinite_volume_lattice_os

/-- Stage 4b. Continuous smeared CLM limit `S_inf n : EuclideanSchwartz n →L[ℂ] ℂ`. -/
noncomputable abbrev smeared_clm_limit := @Imscribing.YangMills.CanonicalBalabanBridge.canonical_schwinger_clm_subseq

/-- Stage 5a. Semigroup decay implies generator coercivity `Δ‖ψ‖² ≤ Re⟨ψ, Hψ⟩`. -/
abbrev generator_gap_of_semigroup_decay := @Imscribing.YangMills.SemigroupGapBridge.generator_gap_of_semigroup_decay

/-- Stage 5b. Master OS-to-Wightman discharge on the same carried state. -/
abbrev os_continuation_master_discharge := @Imscribing.YangMills.OSMasterDischarge.os_continuation_master_discharge

/-- Stage 4c. Canonical asymptotic-freedom chain: dense family + analytic
    estimates bundle ⇒ end-to-end Clay Yang–Mills closure along the canonical
    magnetic trajectory (`M_vol = canonM ∘ φ`, `Z_ren ≡ 1`, `a_m = ymSpacing`,
    `β_m = ymBetaAF`). -/
abbrev canonical_clay_chain :=
  @Imscribing.YangMills.BalabanCoreReduction.clayYangMills_canonical_unconditional

/-- Stage 5c. Euclidean skew generator ⇒ global Minkowski boost unitary group
    fixing the vacuum (Wick rotation bridge for the Poincaré generators). -/
noncomputable abbrev boost_generator_bridge :=
  @Imscribing.YangMills.BoostGeneratorBridge.boostUnitaryOfEuclideanSkew

/-- Stage 6 Unified Closure: single unconditional theorem welding the TrilatticeYM
    spectral certificate with the SUClosure strong-coupling Clay route, plus the
    blocked decay of the perp transfer operator at the welded spectral rate. -/
abbrev unified_closure := @Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills

noncomputable abbrev unified_perp_decay :=
  @Imscribing.YangMills.UnifiedClosure.unified_perp_decay

/-- Stage 5 Headline Theorem: unconditional 4D SU(N) Yang–Mills existence and
    strict mass gap at the smeared Clay specification. The two core arguments are
    the Stage 4 Balaban core and the Stage 5 OS analytic core. -/
abbrev yang_mills_existence_and_mass_gap :=
  @Imscribing.YangMills.BalabanRGMaster.clay_yang_mills_master_discharge

end Imscribing.YangMills.Main
