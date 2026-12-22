module

import Imscribing.YangMills.GappedGaugeSystem
import Imscribing.YangMills.MassGapInstances
import Imscribing.YangMills.GlobalAxioms
import Imscribing.YangMills.SUClosure
import Imscribing.YangMills.IIDOS
import Imscribing.YangMills.IIDPoincareContinuation
import Imscribing.YangMills.SemigroupGapBridge
import Imscribing.YangMills.Core
import Imscribing.YangMills.OSCompletion
import Imscribing.TrilatticeYM.FourCubeIntertwiner
import Imscribing.TrilatticeYM.SICChannel
import Imscribing.TrilatticeYM.UnconditionalMassGap

/-!
# Appendix to the single Yang–Mills proof

Verified exact realizations, solvable benchmarks, auxiliary closures, and
counterexamples. Nothing here is a stage of `Imscribing.YangMills.MainProof.lean`
and nothing here is an alternate headline theorem.
-/

namespace Imscribing.YangMills.Appendix

/-- A.4. Non-vacuity of `GappedGaugeSystem` on a two-level system, Δ = 2. -/
abbrev two_level_gauge_gap := @MassGapInstances.two_level_gauge_gap

/-- A.4. Finite `GappedSpectrum (Fin 2)` witness. -/
abbrev two_level_clay_witness := @MassGapInstances.clay_yang_mills_strict

/-- A.2. Rank-1 equality-class OS benchmark: `S₄ᶜ = -1/8`, full n-point RP. -/
abbrev strict_os_completion_benchmark := @GlobalAxioms.clay_yang_mills_strict_on_os_completion_unconditional

/-- A.2. The OS completion map collapses to rank one. -/
abbrev rank_one_os_completion := @YangMills.iid_osCompletionMap_rank_one

/-- A.2. Diagonal kernels vanish on disjoint supports. -/
abbrev disjoint_support_kernel_vanishing :=
  @Imscribing.YangMills.SemigroupGapBridge.diagonal_kernel_vanishes_on_disjoint_supports

/-- A.3. Auxiliary weak-coupling closure `ClayYangMillsMassGap4D N hN`. -/
abbrev auxiliary_su_closure := @YangMills.SUClosure.clay_yang_mills_4d_from_su_closure

/-- A.3. Separated-witness alias at the Clay Wightman specification. -/
abbrev master_separated_witness := @GlobalAxioms.clay_yang_mills_master_discharge_separated_witness

/-- A.1. Algebraic trilattice matrix certificate. -/
abbrev trilattice_G6 := Imscribing.TrilatticeYM.G6

/-- A.1. Exact determinant of the trilattice certificate. -/
abbrev trilattice_G6_det := @Imscribing.TrilatticeYM.G6_det

/-- A.1. Depolarizing channel with eigenvalue `1/7`. -/
noncomputable abbrev depolarizing_channel := Imscribing.TrilatticeYM.phiD

/-- A.1. Exact value `q_4D = (27/52)²` on the algebraic carrier. -/
noncomputable abbrev algebraic_q_4D := Imscribing.TrilatticeYM.q_4D

/-- A.5. Radial translation-breaking counterexample. -/
abbrev radial_translation_counterexample := @YangMills.isingSchwinger_not_time_trans_inv

end Imscribing.YangMills.Appendix
