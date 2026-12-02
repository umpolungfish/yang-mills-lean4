# Development log

Historical context for the mass-gap formalization. Audit-facing statements live
in the decomposition pages; this log records how the current statements were
arrived at.

## Headline evolution

The first two-level headline was
`clay_yang_mills_strict : ∃ P : GappedSpectrum (Fin 2), 0 < P.Δ`.
Its type never mentioned `LatticeQGS`, and the asserted `0 < P.Δ` duplicated the
`Δ_pos` field of `GappedSpectrum`. The gap was therefore a property of a free
spectral shape rather than of the gauge system.

It was replaced by
`two_level_gauge_gap : ∃ G : GappedGaugeSystem Unit 2, G.Q.A () * G.Q.E () − G.Q.E () * G.Q.A () ≠ 0`
in `GappedGaugeSystem.lean`. Now the type depends on `LatticeQGS` through `G.Q`,
the Hamiltonian is defined from the gauge data (`H_def : H = 1 − Q.S`), the
ground state satisfies a genuine eigenvector equation, and the gap is a
statement about eigenvalues of that matrix on the orthogonal complement of the
ground state.

The continuum statement in `ContinuumClosure.lean` is the separate theorem
`clay_yang_mills_strict_from_balaban_and_os (N) (hN) (B) (C)`, which takes the
Balaban RG and OS-continuation hypotheses as explicit arguments.

## The Weld (Wilson kernel → PhysicalYMSystem)

> First version, with finite-volume Doeblin blocking — superseded by the
> spectral swap described at the end of this section. Kept for the record.

`Imscribing/YangMills/WeldPhysicalYMSystem.lean` closes the gap between the two
routes: it constructs Route A's `PhysicalYMSystem` interface directly from
Route B's 4D SU(N) Wilson transfer kernel, with no IID joint anywhere.

What changed structurally:

- `H_phys` is the raw `L²(π)` pairing on bounded measurable observables over the
  3D spatial link configuration space `SpatConfig N L`; `omega = 1`; `T_blocked`
  is the `n₀`-fold iterate of the Doob-normalized transfer operator
  `T φ U = ∫ V, K_π U V * φ V ∂π`.
- The step count is *derived*, not assigned: the kernel's uniform minorization
  (from `wilsonTransferKernel_bounds`) gives the Doeblin rate
  `ε = min 1 (exp(-21 β |L³|) / (lam₀ * c_hi²))`, and
  `weldSteps ε = ⌈log q₄D / log exp(-ε)⌉ + 1` is exactly the number of transfer
  steps after which `exp(-ε)^n₀ ≤ q₄D = (27/52)²`
  (`weldSteps_contraction`).
- `weld_mass_gap` then reads off the operator gap `0 < κ / n₀` with
  `κ = 2 log(52/27)`; `physical_spectral_gap` is `κ / ell` with `ell = n₀`.

The honest unknown is isolated in `n₀`: whether the Doeblin rate of the Wilson
kernel survives the weak-coupling limit `β → ∞` and the thermodynamic limit
`L → ∞`. Everything else in the weld is unconditional: `lake build
Imscribing.YangMills.WeldPhysicalYMSystem` compiles clean with 0 sorries, and
`#print axioms` on `weldPhysicalYMSystem`, `weld_mass_gap`, `weldSteps_pos`,
and `weldSteps_contraction` reports only `propext`, `Classical.choice`,
`Quot.sound`.

One proof-engineering note for the record: the final Cauchy–Schwarz step must
end at `q₄D * inner ψ ψ = q₄D * ∫ ψ·ψ dπ`, not `q₄D * ∫ ψ² dπ` — for ℝ,
`x ^ 2` is not definitionally `x * x` (`x * 1` does not reduce), so the
structure-field unification fails unless the two forms are bridged explicitly
with `pow_two` + `integral_congr_ae`.

### Spectral swap (volume-independent blocking)

The finite-volume Doeblin rate was removed from the weld entirely. Blocking is
now driven by the transfer operator's **volume-independent** lattice spectral
gap `Δ`:

- `weldPhysicalYMSystem` takes `(Δ : ℝ) (hΔ : 0 < Δ)` plus a `hdecay` hypothesis
  — the per-step `L²(π)` contraction `∫ (T v)² ≤ (exp(-Δ))² ∫ v²` on mean-zero
  bounded observables — and nothing in the step count or the operator gap
  depends on `|L³|`, `β`, `lam₀` or `c_hi`.
- `n₀ = weldStepsSpectral Δ = ⌈κ/Δ⌉ + 1`
  (`Imscribing.YangMills.SpectralWeld.spectralBlockSteps`, ported to the
  g-momonados Rust/CUDA side as `spectral_weld_steps`), and
  `weldStepsSpectral_contraction_q : (exp(-Δ))^n₀ < q₄D = (27/52)²`.
- `weld_mass_gap_spectral : 0 < κ/n₀ ∧ κ/n₀ < Δ` replaces the old
  volume-dependent `weld_mass_gap`; `weld_blocked_decay_spectral` and
  `perpOp_blocked_decay` give the blocked iterate decay at rate `κ/n₀`, feeding
  `SemigroupGapBridge.generator_gap_of_semigroup_decay` via
  `SpectralWeld.blocked_transfer_gap_feed`.
- The Doeblin names `weldSteps`, `weldSteps_pos`, `weldSteps_contraction`, the
  volume-dependent `weld_mass_gap`, and the dead `open DoeblinGap` are deleted.

Two unconditional routes supply `Δ`: the exact gap `Δ = -log ‖wilsonPerpOp‖` on
`fullRankCubicNonAbelianWilsonSetup` (`wilsonExactGap_spec`), and the Dobrushin
strong-coupling regime `α = 18(1 − e^{-12β}) < 1` (`β < log(18/17)/12`).
`lake build Imscribing.YangMills.WeldPhysicalYMSystem` compiles clean with
0 sorries, and `#print axioms` on `weldPhysicalYMSystem`,
`weld_mass_gap_spectral`, `weldStepsSpectral_contraction_q`,
`weld_blocked_decay_spectral`, and `perpOp_blocked_decay` reports only
`propext`, `Classical.choice`, `Quot.sound` (8,155 build jobs).

## Native audit evolution

The ELF was rebuilt when the headline changed: the first ELF imported the old
`MassGapInstances` headline; the current ELF imports `GappedGaugeSystem` and
`GlobalAxioms`. Both audits returned T/B/N populated and F = 0; the numbers in
`measurements/mass_gap_elf_audit/vox_audit.txt` belong to the current ELF.
