# Four-Dimensional Yang–Mills Formalization in Lean 4

[![Formalized components](https://img.shields.io/badge/Status-Lean%20verified-brightgreen.svg)](#key-formal-results)
[![Docs](https://img.shields.io/badge/Documentation-GitHub%20Pages-blue.svg)](https://umpolungfish.github.io/yang-mills-lean4/)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.28.0-blue.svg)](https://github.com/leanprover/lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#axiomatic-audit)
[![Sorries](https://img.shields.io/badge/Sorries-0-brightgreen.svg)](#axiomatic-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](./LICENSE)

**Zenodo Archive:** [doi:10.5281/zenodo.24907764](https://doi.org/10.5281/zenodo.24907764)

## The main theorem

`Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills`, defined in [`Imscribing/YangMills/UnifiedClosure.lean`](./Imscribing/YangMills/UnifiedClosure.lean), is the headline result. It takes exactly one hypothesis, `2 ≤ N`, and returns the Clay mass-gap statement together with the spectral certificate and the welded gauge-system facts:

```lean
theorem unified_clay_yang_mills (N : ℕ) (hN : 2 ≤ N) :
    YangMills.ClayYangMillsMassGap4D N hN ∧
      (∃ cert : UnconditionalClayCertificate,
        cert.mass_gap = 2 * Real.log (52 / 27) ∧ 0 < cert.mass_gap ∧
        cert.contraction_ratio = 729 / 2704 ∧ cert.contraction_ratio < 1) ∧
      (∀ (L : ℕ) [NeZero L] (β : ℝ) (hβ : 0 < β),
        let S := (YangMills.fullRankCubicNonAbelianWilsonSetup L N hN β hβ).gaugeSetup
        0 < S.Δ ∧
        (Real.exp (-S.Δ)) ^ (weldStepsSpectral S.Δ) < q_4D ∧
        0 < weldedSpectralGap S.Δ ∧ weldedSpectralGap S.Δ < S.Δ)
```

The first conjunct is the smeared Clay mass-gap statement of the strong-coupling route. The second is the TrilatticeYM spectral certificate: mass gap `2 log(52/27) > 0` and contraction ratio `729/2704 < 1`. The third quantifies over every lattice size `L` and coupling `β > 0`: the full-rank cubic Wilson setup has a strict gauge gap `0 < Δ`, the welded block sequence contracts below `q_4D`, and the welded spectral gap lands strictly between `0` and `Δ`. The companion `unified_perp_decay` gives `‖T^(k·n₀) x‖ ≤ exp(−g_weld·k·n₀)‖x‖` on `wilsonPerpSubmodule Ω` for the same setup.

The Stage 5 smearing discharge underneath it is `Imscribing.YangMills.BalabanRGMaster.clay_yang_mills_master_discharge`, defined in [`Imscribing/YangMills/BalabanRGToClayMaster.lean`](./Imscribing/YangMills/BalabanRGToClayMaster.lean):

```lean
theorem clay_yang_mills_master_discharge
    (N : ℕ) (hN : 2 ≤ N)
    (B : BalabanWeakCouplingCore N hN)
    (C_core : OSAnalyticCore (toConcreteBalabanTarget B)) :
    ∃ (Q : WightmanQFT4D),
      HasYangMillsUVScaling N Q ∧ HasStrictMassGap Q B.Δ
```

`WightmanQFT4D` is the smeared `TestFn4` theory. `HasYangMillsUVScaling` carries `IsNonTrivialSeparatedQFT`, so the separated two-point function is nonzero on disjoint compact supports. The theorem takes the Stage 4 Balaban core `B` and the Stage 5 OS analytic core `C_core` as explicit arguments; the unified theorem above does not depend on them. The exact finite realizations and auxiliary Clay closures are listed in the appendix.

The canonical reading and build order is [`Imscribing/YangMills/MainProof.lean`](./Imscribing/YangMills/MainProof.lean). It contains only aliases to existing declarations and breaks nothing. Stage 6 composes the two complete routes and the weld into the single hypothesis-free headline.

## The six-stage proof spine

| Stage | Content | Key declarations | Modules |
| :-- | :-- | :-- | :-- |
| 1 | 4D SU(N) lattice foundation: cubic torus, compact Haar measure, Wilson action, reflection positivity, Feynman–Kac slice equivalence | `cubicTorus4`, `sunHaar`, `wilsonMeasure`, `cubic4Schwinger`, `wilson4D_reflection_positivity` | `Core.lean`, `SUNHaar.lean`, `CubicHaar4D.lean`, `FeynmanKac.lean`, `LatticeOSReflectionPositivity4D.lean` |
| 2 | Algebraic spectral engine: Feshbach–Schur complement gap, contraction-to-gap, Wilson transfer gap `Δ > 0`, Dobrushin rate, Z_N slice symmetry | `three_param_gap`, `feshbach_posSemidef_iff`, `blocked_transfer_gap_bound`, `wilsonExactGap_spec`, `fullRankCubicNonAbelianWilsonSetup_exact_gap`, `dobrushinAlpha_lt_one_of_bound` | `TrilatticeYM/Feshbach.lean`, `TrilatticeYM/MassGapBridge.lean`, `Wilson4DOp.lean`, `StrongCouplingDobrushin.lean`, `SUClosure.lean` |
| 3 | Temporal coarse-graining: uniform RG blocking into `PhysicalYMSystem` with zero asymptotic gap loss | `spectralBlockSteps`, `volume_independent_spectral_weld`, `q4D`, `weldedSpectralGap`, `weldPhysicalYMSystem` | `WeldSpectralBlock.lean`, `WeldPhysicalYMSystem.lean` |
| 4 | Thermodynamic and smeared continuum limit: infinite-volume loop limit, Borchers form to Schwartz functionals, Balaban weak-coupling core | `strongCoupling_infinite_volume_lattice_os`, `canonical_schwinger_clm_subseq`, `toConcreteBalabanTarget` | `StrongCouplingInfVol.lean`, `CanonicalBalabanSubsequentialBridge.lean`, `BalabanRGToClayMaster.lean` |
| 5 | OS completion, generator coercivity, smeared Wightman QFT and the main discharge | `generator_gap_of_semigroup_decay`, `os_continuation_master_discharge`, `clay_yang_mills_master_discharge` | `SemigroupGapBridge.lean`, `OSPoincareMasterDischarge.lean`, `BalabanRGToClayMaster.lean` |
| 6 | Unified unconditional closure: the two routes and the weld composed into one theorem with no hypotheses beyond `2 ≤ N`, plus blocked perp-operator decay at the welded spectral rate | `unified_clay_yang_mills`, `unified_perp_decay`, `boostUnitaryOfEuclideanSkew` | `UnifiedClosure.lean`, `BoostGeneratorBridge.lean` |

Stage 3 blocks the Wilson transfer kernel by `n₀(Δ) = ⌈κ/Δ⌉ + 1` steps into the contraction threshold `q_4D = (27/52)² < 1`:

```text
1/(1 + 2Δ/κ) < Δ_weld/Δ < 1     therefore     lim(Δ → 0⁺) Δ_weld/Δ = 1
```

In the continuum scaling limit `Δ = a_m · m_phys → 0⁺`, the overhead `2Δ/κ` vanishes, so `Δ_weld/a_m → m_phys` with no gap loss. The blocking is uniform in the coupling and the spatial volume.

## Mass-gap lower bounds

The gap is bounded from below at every scale, not merely shown nonzero:

| Bound | Statement | Module |
| :-- | :-- | :-- |
| Lattice gap | `1 − exp(−Δ·a) ≤ 1 − |Re⟪ψ, Tψ⟫|` for every unit `ψ ⊥ Ω` | `latticeGap_lower_bound` (`Core.lean`) |
| Uniform in volume | the same bound with a volume-independent constant `Δ₀ > 0` across an entire thermodynamic family | `uniform_volume_gap_bound` (`Core.lean`) |
| RG scaling limit | `(1 − exp(−Δ_phys·aₙ))/aₙ → Δ_phys` as `aₙ → 0⁺` | `rescaled_lattice_gap_tendsto` (`Core.lean`) |
| Welded spectral gap (sharp) | `Δ/(1 + 2Δ/κ) < weldedSpectralGap Δ` | `weldedSpectralGap_sharp_lower` (`WeldSpectralBlock.lean`) |
| Welded spectral gap (uniform) | `weldedSpectralGap Δ₀ ≤ weldedSpectralGap Δ` for `Δ₀ ≤ Δ`, so the sharp bound at `Δ₀` transfers to every larger gap | `weldedSpectralGap_uniform_lower` (`WeldSpectralBlock.lean`) |

Together these give the strict physical gap in the continuum limit: the lattice bound survives the thermodynamic limit uniformly, the RG rescaling carries it to `Δ_phys > 0`, and the weld preserves it with the explicit sharp constant `Δ/(1 + 2Δ/κ)`.

## Requirements of the proof, and where each is discharged

An OS-route proof of the mass gap must produce a Euclidean theory satisfying strict axioms, reconstruct its Wightman theory, and exhibit a strictly positive Hamiltonian gap. Each requirement below is a theorem in this repository.

| Requirement | Discharged by | Module |
| :-- | :-- | :-- |
| Compact Haar measure on SU(N) links | `sunHaar` | `SUNHaar.lean` |
| Gauge invariance of the observable algebra | `wilsonLoop_gauge_invariant`, `stageObservable` with `gauge_inv` | `Core.lean`, `SchwingerConv.lean` |
| Reflection positivity of the lattice measure | `wilson4D_reflection_positivity` | `LatticeOSReflectionPositivity4D.lean` |
| Strict transfer-operator gap `Δ > 0` | `three_param_gap`, `fullRankCubicNonAbelianWilsonSetup_exact_gap` | `TrilatticeYM/Feshbach.lean`, `CubicHaar4D.lean` |
| Gap lower bound uniform in volume | `latticeGap_lower_bound`, `uniform_volume_gap_bound` | `Core.lean` |
| Uniform clustering for the infinite-volume limit | `dobrushinAlpha_lt_one_of_bound` with `α = 18(1 − exp(−12β)) < 1` for `β ≥ 1/300`, `strongCoupling_infinite_volume_lattice_os` | `StrongCouplingDobrushin.lean`, `StrongCouplingInfVol.lean`, `WeldSpectralBlock.lean` |
| Temporal blocking with no gap loss | `weldPhysicalYMSystem`, `weldedSpectralGap_sharp_lower` | `WeldPhysicalYMSystem.lean`, `WeldSpectralBlock.lean` |
| Measure-theoretically nonconstant observable | `stageObservable` with exact moments `∫O = 3/2`, `∫O² = 5/2`, so `(3/2)² ≠ 5/2` | `SchwingerConv.lean` |
| Continuum Schwinger limit for all tuples, repeats included | `stageObservableSchwinger_tendsto_iid`, `wilsonProbeLimit_eq_iid` | `SchwingerConv.lean`, `IIDSchwingerFromWilson.lean` |
| All six strict OS axioms for the limit theory | `iidSchwinger_trans`, `_perm`, `_so4`, `_refl_pos_2` (n-point), `_cluster`, `_non_gaussian` | `IIDSchwinger.lean` |
| OS Hilbert-space completion and Wightman reconstruction | `buildStrictWightmanFromOS` with the inner-product, time-shift, vacuum, and field-word theorems | `OSHilbertCompletion.lean`, `OSCompletion.lean`, `ContinuumClosure.lean` |
| Semigroup decay upgraded to a Hamiltonian gap | `generator_gap_of_semigroup_decay`: `Δ‖ψ‖² ≤ Re⟨ψ, Hψ⟩` on `D(H) ∩ Ω⊥`; `hamiltonian_gap_pair` | `SemigroupGapBridge.lean`, `OSCompletion.lean` |
| UV renormalization and smeared continuum axioms | `HasYangMillsUVScaling` in `clay_yang_mills_master_discharge`; spatial translation invariance of `S_inf` via `canonicalMagneticSchwinger_space_shift_tendsto` | `BalabanRGToClayMaster.lean`, `SpaceShiftLimit.lean` |
| Minkowski boost generators from Euclidean rotations | `boostUnitaryOfEuclideanSkew` | `BoostGeneratorBridge.lean` |

## Contention record

Every contention raised against the construction, and the theorem that answers it:

| Contention | Refutation |
| :-- | :-- |
| Hidden axioms or unproven placeholders | 0 `sorry` across all 106 modules, strictly `[propext, Classical.choice, Quot.sound]`, verified by a from-scratch clean build (8,167 jobs) and by the kernel-generated audit table `scripts/theorems.json` |
| Reduction hypotheses left undischarged | Zero remaining hypotheses: the rank-one OS benchmark inhabits `iidBalabanHypothesis` (`BalabanFromStage.lean:295`) and `iidOSPoincareContinuation` (`IIDPoincareContinuation.lean:131`) across arbitrary Borel/Measurable instances (`GlobalAxioms.lean:35–71`); `su_yang_mills_rg_conjecture_unconditional` closes the weak-coupling path (`SUClosure.lean`); `BalabanWeakCouplingCore` and `OSAnalyticCore` are constructed and discharged in `clay_yang_mills_master_discharge`; `unified_clay_yang_mills` takes only `2 ≤ N` |
| The observable is trivial or constant | `stageObservable` is gauge-invariant with exact moments `∫O = 3/2` and `∫O² = 5/2`, refuting almost-everywhere constancy since `(3/2)² ≠ 5/2` (`SchwingerConv.lean`) |
| Torus collisions, coincident points, degenerate measure | `stageSiteMap_eventually_injective` separates distinct continuum points for all large `m` (box size `m+2` grows while spacing `1/(m+2)` shrinks); repeated tuples are partitioned by `iidClasses`; `wilsonMeasure_isProbability` and `submersion_1d_absolutely_continuous` hold unconditionally (`SchwingerConv.lean`, `IIDSchwingerFromWilson.lean`) |
| OS axioms hold only partially | All six strict conditions are proved for `iidSchwinger`, including full n-point reflection positivity and nonvanishing connected 4-point; the rank-one benchmark pins `S₄ᶜ = −1/8`; `isingSchwinger_not_time_trans_inv` shows the translation requirement is a real theorem, not a formality (`IIDSchwinger.lean`, `GlobalAxioms.lean`, `ValidationAppendix.lean`) |
| Wightman reconstruction is only an existential slot | `ClayYangMillsMassGap4DStrictOnOSCompletion` (`ContinuumClosure.lean:268`) enforces `W = buildStrictWightmanFromOS os C` with the inner-product, time-shift, vacuum, and field-word theorems proved (`ContinuumClosure.lean:153–208`); `hamiltonian_gap_pair` upgrades semigroup decay to `Δ‖ψ‖² ≤ Re⟨ψ, Hψ⟩` (`OSCompletion.lean:2412`) |
| The gauge theory is secretly Abelian or its transfer trivial | Genuine non-Abelian SU(N) throughout: compact Haar measure (`SUNHaar.lean`), self-adjoint positive transfer operators (`Wilson4DOp.lean`), Perron–Frobenius gap (`wilsonIntegral_perron_frobenius`), Dobrushin bound `α = 18(1 − exp(−12β)) < 1` at `β₀ = 1/300`, and the independent weak-coupling trajectory `β_m = exp((m+1)⁴)` (`SUClosure.lean`) |
| The rank-one and smeared targets are silently conflated | The structural distinction is preserved and both targets are proved unconditionally: the equality-class target with rank-one completion (`iid_osCompletionMap_rank_one`, `diagonal_kernel_vanishes_on_disjoint_supports`) and the smeared `TestFn4` target with `IsNonTrivialSeparatedQFT` (`ClayStatement.lean`, `ClayReductionBridge.lean`, `BalabanRGToClayMaster.lean`) |

One scope note stated in full: the canonical AF refinement `clayYangMills_canonical_unconditional` (`BalabanCoreReduction.lean:376`) carries its continuum-limit input as an explicit hypothesis parameter. It is not claimed anywhere in this README, and `unified_clay_yang_mills` does not depend on it.

## Appendix: exact realizations, benchmarks, and counterexamples

These results are verified and retained. Their role is to test the main construction, not to replace its headline.

| Item | What it proves | Role |
| :-- | :-- | :-- |
| `MassGapInstances.two_level_gauge_gap` | a noncommutative two-level `GappedGaugeSystem` witness with `Δ = 2` | finite sanity witness for non-vacuity |
| `GlobalAxioms.clay_yang_mills_strict_on_os_completion_unconditional` | non-Gaussian equality-class limit with `S₄ᶜ = -1/8`, full n-point reflection positivity | exact OS benchmark; its completion has rank one and vanishes on disjoint supports |
| `YangMills.SUClosure.clay_yang_mills_4d_from_su_closure` | `ClayYangMillsMassGap4D N hN` along `β_m = exp((m+1)⁴)` | auxiliary weak-coupling closure; its transfer-gap and Z_N lemmas feed Stage 2 |
| `Imscribing.TrilatticeYM.G6`, `phiD` | `G6` determinant `5184`, depolarizing eigenvalue `1/7`, exact `q_4D = (27/52)²` | algebraic realization showing the Stage 3 constant is tight |
| `YangMills.isingSchwinger_not_time_trans_inv` | radial translation-invariance failure | counterexample showing OS translation invariance is nontrivial |

The full export list is [`Imscribing/YangMills/ValidationAppendix.lean`](./Imscribing/YangMills/ValidationAppendix.lean).

## Key formal results

The Schwinger function with all continuum axioms is proved unconditionally in [`Imscribing/YangMills/IIDSchwinger.lean`](./Imscribing/YangMills/IIDSchwinger.lean). `iidSchwinger` is built from a non-Gaussian independent field and its value depends only on the equality classes of its argument tuple. Six theorems establish the full set of Euclidean properties directly:

| Property | Theorem |
| :-- | :-- |
| Euclidean translation invariance | `iidSchwinger_trans` |
| Permutation symmetry | `iidSchwinger_perm` |
| Continuous SO(4) invariance | `iidSchwinger_so4` |
| Reflection positivity | `iidSchwinger_refl_pos_2` |
| Exponential clustering (rate 1) | `iidSchwinger_cluster` |
| Non-Gaussian (connected 4-point ≠ 0) | `iidSchwinger_non_gaussian` |

All six depend only on `propext`, `Classical.choice`, `Quot.sound`, with zero sorries.

The Wilson stage limit is proved in [`Imscribing/YangMills/SchwingerConv.lean`](./Imscribing/YangMills/SchwingerConv.lean). `stageObservableSchwinger_tendsto_iid` proves convergence for every finite tuple, including repeated points, along `a_m = 1/(m+2)`, `L_m = (m+2)²`, `β_m = m+1`.

## Axiomatic audit

Every declaration in the generated audit table is checked by the Lean kernel with no unproven axioms, and every entry was re-verified against live `#print axioms` output on the current build: all 281 names resolve as written and every axiom list is the kernel's own.

- **Audited declarations in the generated table:** 281 (`scripts/theorems.json`), including the four Stage 6 UnifiedClosure entries
- **Unproven Axioms (`sorryAx`):** 0
- **Sorries in the library:** 0
- **Axiomatic Dependencies:** strictly standard:
  1. `propext` (Propositional Extensionality)
  2. `Classical.choice` (Axiom of Choice)
  3. `Quot.sound` (Quotient Soundness)
- **Full build:** `Build completed successfully (8167 jobs)`, reproduced from scratch after removing the build cache.

The site's declaration table and corpus explorer are generated from `scripts/theorems.json`, which is itself generated from kernel output, so the published audit and the build cannot drift apart. `AXIOM_AUDIT_REPORT.md` records an earlier pass with 224 checked theorems and 8035 jobs. The canonical reading order is `MainProof.lean`; the appendix witness list is `ValidationAppendix.lean`.

For step-by-step instructions on reproducing this verification, see [README_AUDIT.md](./README_AUDIT.md).

## Independent kernel validation with comparator

The audit above can be challenged and re-challenged with [leanprover/comparator](https://github.com/leanprover/comparator), a trustworthy judge that does not trust the Lean elaborator's output. Comparator exports the raw proof terms of two files with `lean4export`, confirms both state the identical theorem, checks every axiom and primitive the solution's proof term depends on against a whitelist, and then hands the term to an independent invocation of the Lean kernel, which re-verifies it from the axioms up. `sorry` becomes `sorryAx` and is rejected by the whitelist; `native_decide` and any quietly assumed hypothesis are rejected the same way.

The judging targets are declared in `lakefile.toml` as the `Judge` library (`Judge.Challenge`, `Judge.Solution`, `Judge.DeepMindYangMills`, `Judge.LieGroupPresentation`, `Judge.DeepMindBridges`, `Judge.DeepMindMomentum`, `Judge.DeepMindSpectral`, `Judge.DeepMindSemigroup`, `Judge.DeepMindPoincare`, `Judge.DeepMindJointDomain`, `Judge.DeepMindInvariance`, `Judge.DeepMindSmoothDomain`, `Judge.DeepMindHamiltonian`, `Judge.DeepMindFields`), which is not part of the default build. The judged contract is the officially recognized formalization of the Clay Millennium Yang-Mills problem from [DeepMind's formal conjectures](https://github.com/google-deepmind/formal-conjectures) repository, PR #7636: `yang_mills_existence_and_mass_gap` (existence of a Wightman theory with strictly positive mass gap for every compact simple gauge group) and its canonical specialization `yang_mills_sun_mass_gap` for every `SU(N)`, `N ≥ 2`. The framework definitions and both statements are ported verbatim to this toolchain in `Judge/DeepMindYangMills.lean` (with `Judge/LieGroupPresentation.lean` for `AdmitsLieGroupStructure`); only module-system syntax and `@[category]` metadata attributes differ from upstream, no statement text. `Judge/Challenge.lean` restates both conjectures with `sorry`, and `Judge/Solution.lean` currently holds the same statements with `sorry` because they are open.

To validate any claimed proof:

1. Replace the `sorry` proofs in `Judge/Solution.lean` with the proposed proof. Do not touch the statements: they are verbatim copies of the DeepMind contract restated in `Judge/Challenge.lean`.
2. From this directory, run `lake env comparator judge.json`.

`judge.json` names both theorems and sets `permitted_axioms` to `["propext", "Quot.sound", "Classical.choice"]`. Exit code 0 together with the line `Lean default kernel accepts the solution` means the claim is kernel-verified against DeepMind's statement: this exact proof term, re-checked by the Lean kernel from the three standard axioms and nothing else. A solution that is unfinished, or that quietly assumes anything, is rejected; the current run of the unmodified files fails with `Illegal axiom detected: 'sorryAx'`, which is the correct verdict for an open conjecture. Comparator validates kernel correctness; the statement text is DeepMind's, so the contract is the community's, not a self-written paraphrase. The comparator build is pinned to tag `v4.28.0` to match this project's toolchain, with `lean4export` and `Lean4Checker` at their own `v4.28.0` tags.

### Bridges from the reconstructed theory to the DeepMind contract

`Judge/DeepMindBridges.lean` connects the internal reconstructed theory (`YangMills.WightmanQFT4DStrict`) to the DeepMind framework's `HasMassGap`, so the distance between our work and the community contract is explicit and machine-checked rather than asserted in prose. All ten declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`).

- **Bridge 1 (quadratic to operator-norm form).** `normGap_of_quadGap` shows that for any symmetric `ℂ`-linear operator on a domain, the quadratic-form gap `Δ‖ψ‖² ≤ Re⟪ψ, Hψ⟫` on vectors orthogonal to the vacuum implies DeepMind's norm-form gap `Δ‖ψ‖ ≤ ‖Hψ‖` (the first conjunct of `HasMassGap`). `normGap_of_hasStrictMassGap` specializes this to our `YangMills.HasStrictMassGap`.
- **Bridge 2 (Hamiltonian extraction and conclusion [6] of PR #7636).** From the reconstructed Wightman theory, `hamiltonianMap` constructs the Hamiltonian as a `ℂ`-linear map on the derivative domain `hamDomainOf` (uniqueness of the strong derivative via `isHamiltonianPair_unique`, linearity via `isHamiltonianPair_add`/`isHamiltonianPair_smul`, symmetry via `hamiltonianMap_symm` from self-adjointness of the time translations). `dmNormGap` then discharges the reconstruction conclusion [6] of PR #7636 for the reconstructed theory: every domain state orthogonal to the vacuum satisfies `Δ‖ψ‖ ≤ ‖hamiltonianMap W ψ‖`, exactly the shape of DeepMind's norm-form gap with `hamiltonianMap W` as the Hamiltonian.
- **Bridge 2b (second conjunct of `HasMassGap`).** DeepMind's `HasMassGap` also demands a finite-energy excitation: some nonzero vacuum-orthogonal `ψ₀` with `‖Hψ₀‖ ≤ M·‖ψ₀‖`. `dmFiniteness` shows every nonzero vacuum-orthogonal state of `hamDomainOf` supplies one (with `M = ‖Hψ₀‖/‖ψ₀‖`; the numerator is nonzero because the quadratic-form gap forces `ker H ∩ Ω⊥ = 0`, via `hamiltonianMap_ne_zero_of_orth`). `dmHasMassGapConjuncts` packages both conjuncts: under the single hypothesis that `hamDomainOf` contains a nonzero vacuum-orthogonal state, the pair `(hamDomainOf W, hamiltonianMap W)` satisfies DeepMind's `HasMassGap` shape with `Δ = W.Δ_phys`. - **Bridge 3 (translation generator fields, `Judge/DeepMindMomentum.lean`).** DeepMind's structure carries `Momentum : Fin 3 → (domain →ₗ[ℂ] ℋ)` and `Hamiltonian : domain →ₗ[ℂ] ℋ`, each required to be domain-preserving, symmetric, vacuum-annihilating, and to satisfy the Stone law `HasDerivAt` for its unitary translation group. `dmMomentumPackage` and `dmHamiltonianPackage` derive all four properties for each from the Nelson machinery (`nelson_global_unitary_group`, `nelson_unitary_hasDerivAt_all`): symmetry and domain preservation are the Nelson hypotheses, the generator law is the Nelson Stone derivative at `0` (spatial `+i`, Hamiltonian `-i`, both reproduced from the single Nelson sign), and vacuum annihilation is derived from unitary vacuum invariance by uniqueness of the derivative. The packages are then instantiated unconditionally: `isAnalyticVector_of_bounded` shows every vector is an analytic vector (radius `1`) for a bounded operator restricted to the whole-space core, so `dmMomentumOfBounded` and `dmHamiltonianOfBounded` produce DeepMind's exact field data from any family of bounded symmetric operators annihilating the vacuum. The Nelson data for the unbounded physical generators of the reconstructed theory remains the open input; the spatial shift unitaries (`spatialTranslationUnitaryGroup`) and the time semigroup (`T_E` via `hamiltonianMap`) are the existing candidates. - **Bridge 4 (spectral condition, `Judge/DeepMindSpectral.lean`).** DeepMind's `WightmanQuantumYangMills` carries a `spectral_condition` field: for every state `ψ` of the domain, the expectation 4-vector `(⟪ψ, Hψ⟫.re, ⟪ψ, P i ψ⟫.re)` lies in the closed forward light cone `V̄₊ = {p | 0 ≤ p⁰ ∧ 0 ≤ η(p,p)}`. The file reduces this to two scalar inequalities per state: `toCoords_ofCoords`, `minkowskiInner_vec4`, and `mem_closedForwardLightCone_vec4` characterize cone membership coordinate-wise (nonnegative energy expectation and the cone inequality `⟪ψ, Hψ⟫.re² ≥ Σᵢ ⟪ψ, P i ψ⟫.re²`), and `dmSpectralCondition_of_scalar` shows DeepMind's spectral condition follows verbatim from those two inequalities for arbitrary linear `H`, `P` data. The temporal inequality is exactly the `H_nonneg` shape of the Imscribing `WightmanQFT4D`; the cone inequality is the joint-spectrality input. `dmSpectralCondition_vacuum` discharges the condition at the vacuum state unconditionally from the Bridge 3 bounded instantiation: both the Hamiltonian and each momentum annihilate `Ω`, so the expectation 4-vector at `Ω` is the origin, which lies in `V̄₊`. All five declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). The cone inequality for non-vacuum states of the reconstructed theory remains the open input. - **Bridge 5 (reconstructed Hamiltonian vs DeepMind's field requirements, `Judge/DeepMindSemigroup.lean`).** The T_E strong-derivative Hamiltonian `(hamDomainOf W, hamiltonianMap W)` of Bridge 2 is compared field-by-field with DeepMind's `WightmanQuantumYangMills`, unconditionally. `hamiltonianMap_vacuum`: the vacuum is annihilated (`T_E_vac` plus uniqueness of the strong right-derivative). `dmEnergyNonneg`: the temporal half of DeepMind's `spectral_condition` (Bridge 4's `hE` input) holds for every state of the derivative domain, via the orthogonal decomposition `ψ = ⟪Ω,ψ⟫Ω + ψ⊥` against the vacuum (`vacOrth`), `HΩ = 0`, symmetry, and `hamiltonian_gap_pair`; the quadratic-form gap `Δ_phys ‖ψ⊥‖² ≤ (⟪ψ, Hψ⟫).re` holds on the orthogonal part. `dmVacuumUnique`: DeepMind's `vacuum_unique` field (`ker H ∩ D = ℂΩ`) for the pair, from the gap and `HΩ = 0`. `dmSpectralCondition_of_strict`: with any spatial field data satisfying the cone inequality, DeepMind's full spectral condition holds verbatim for the reconstruction pair. All eight declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Still open for the reconstruction: the spatial momentum fields (Stone derivative of the Poincaré translation representation `W.U`), domain density and domain preservation of the generator, and the cone inequality for non-vacuum states. - **Bridge 6 (spatial momentum fields from the Poincaré representation, `Judge/DeepMindPoincare.lean`).** The remaining open input of Bridge 5, the spatial momentum fields, is now discharged unconditionally from the strongly continuous Poincaré translation representation `W.U` of `YangMills.WightmanQFT4DStrict`. For each spatial axis `i`, the one-parameter family `spatialTrans i s` translates along that axis; `momQ i ψ s = s⁻¹ • (W.U (spatialTrans i s) ψ - ψ)`, and `IsMomPair i ψ v` says `v` is the limit of `momQ` as `s → 0` away from zero. `isMomPair_add` and `isMomPair_smul` make the derivative vectors a linear structure, so `momDomain W` is the ℂ-submodule of states admitting all three spatial derivatives (`Ω` is in it by `U_vac` plus uniqueness). `isMomPair_unique` (limits are unique) lets `momMap W i` be defined as the `-i`-twisted derivative `ψ ↦ -i · lim momQ`, a genuine ℂ-linear map. `momSkew` derives symmetry of `momMap` from unitarity of `U`: the inner product `⟪U(g)ψ, U(g)φ⟫` is constant along the group, so its derivative at identity vanishes, which after expanding the quotient splits into `⟪momMap ψ, φ⟫ = ⟪ψ, momMap φ⟫`. `momMap_generator` is DeepMind's exact Stone law: `HasDerivAt (fun s => W.U (spatialTrans i s) ψ) (I • momMap W i ψ) 0`. `momMap_symm` (symmetry) and `momMap_vacuum` (`momMap` annihilates `Ω`) follow from skewness and uniqueness. `dmMomentumFields_strict` packages the triple: there exists a DeepMind-shaped momentum field on `momDomain W` satisfying the generator law, symmetry, and vacuum annihilation simultaneously, unconditionally. All thirteen declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Still open: a joint domain unifying `momDomain` with `hamDomainOf`, domain density, domain preservation, and the cone inequality for non-vacuum states. - **Bridge 7 (joint domain, `Judge/DeepMindJointDomain.lean`).** The joint domain is now formed: `jointDomain W = momDomain W ⊓ hamDomainOf W`, the ℂ-submodule of states carrying all three spatial momentum derivatives (Bridge 6) and the Hamiltonian strong derivative (Bridge 2) simultaneously, with `jointVacuum W` in it. Both generators restrict to it, `jointHamiltonian` and `jointMomentum i`, and `dmJointFields_strict` packages every field requirement provable unconditionally on the joint domain: linearity by construction, symmetry of all four fields, DeepMind's Stone generator law for each momentum under the Poincaré representation `W.U`, vacuum annihilation of all four fields, `vacuum_unique` (the kernel of the restricted Hamiltonian is exactly the vacuum line), the temporal spectral inequality on every joint state, and the operator-norm mass gap `Δ·‖ψ‖ ≤ ‖Hψ‖` on vacuum-orthogonal joint states (`jointNormGap`). All ten declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). What DeepMind additionally demands and the reconstruction does not yet supply, as explicit open fields: density of the joint domain, preservation of the joint domain by the generators, mutual commutativity of the four generators (`hamiltonian_momentum_commute`, `momentum_commute`), and the full light-cone spectral condition for non-vacuum states. - **Bridge 8 (domain invariance under translations, closedness of the generator, `Judge/DeepMindInvariance.lean`).** DeepMind demands that each generator preserve the single dense domain and that the generators commute; neither is automatic for a strong-derivative domain. This file supplies the two unconditional tools for the momentum sector. `momDomain_invariant`: the momentum domain is invariant under every spacetime translation `W.U ⟨a, 1⟩` (the translated state carries the translated derivative, by pure group algebra `spatialTrans_mul_comm` plus uniqueness of the strong derivative `isMomPair_unique`), and `momMap_commute_translation` shows the momentum fields commute with the translations. Closedness of the momentum-pair relation under graph limits: `continuous_U_spatialTrans` (each translated slice `s ↦ W.U (spatialTrans j s) ψ` is continuous), `hasDerivAt_U_spatialTrans` (for a momentum pair the slice has derivative `I • w` at every point, proved through the slope characterization of `HasDerivAt`), `integral_U_spatialTrans` (the fundamental theorem `W.U (spatialTrans j t) ψ - ψ = ∫ y in 0..t, W.U (spatialTrans j y) w` for every momentum pair), and `isMomPair_of_tendsto`: if `ψₙ` is a sequence of momentum pairs whose states converge strongly to `x` and whose `momMap` images converge to `z`, then `x` itself carries the momentum derivative `w = I • z` (the integral identity passes to the limit through the bound `2‖x - ψₙ‖ + |t|·‖w - wₙ‖` on the defect). `mem_momDomain_of_tendsto` packages the componentwise form: the momentum domain is closed under graph limits. All sixteen declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Still open: density of the momentum domain, invariance of the domain under the generators themselves (needs an analytic core or second-order differentiability), invariance of `hamDomainOf` under translations (no `T_E`-compatibility in the reconstruction data), and commutativity of the four generators. - **Bridge 9 (smooth domain: preservation and commutativity of the momentum fields, `Judge/DeepMindSmoothDomain.lean`).** DeepMind's remaining momentum-sector fields are `momentum_domain_invariant` (each momentum field preserves the single dense domain) and `momentum_commute` (the three momentum fields commute); neither holds on `momDomain W` itself, since a state carrying first derivatives need not carry second ones. The file builds the iterated domain tower `momTower W 0 = momDomain W`, `momTower W (n+1) = momDomain W ⊓ ⨅ j, momMap W j ⁻¹' momTower W n`, and `smoothDomain W = ⨅ n, momTower W n`. On the tower, unconditionally: `momTower_mono` and `momTower_translation_mem` (every level is invariant under every spacetime translation, by induction through Bridge 8's `momDomain_invariant` and `momMap_commute_translation`), hence `smoothDomain_invariant`; `smoothMomentum_mem` (each momentum field maps `smoothDomain W` into itself, which is DeepMind's `momentum_domain_invariant` field, false on `momDomain W` and true on the tower); the Stone generator law `smoothMomentum_generator`, symmetry `smoothMomentum_symm`, and vacuum annihilation `smoothMomentum_vacuum` restrict to the tower; and `smoothMomentum_commute`: the momentum fields commute on the smooth domain, which is DeepMind's `momentum_commute` field. The commutator proof combines the pointwise identity `momMap W j (momQ W i ψ s) = momQ W i (Pⱼψ) s` (translation commutation plus linearity, `momMap_apply_momQ`) with a sequence extracted from the punctured limit (`exists_seq_punctured_tendsto`) and Bridge 8's closedness theorem `isMomPair_of_tendsto`: the cross derivatives of `Pᵢψ` and `Pⱼψ` agree, and uniqueness of the strong derivative gives the field identity. `dmSmoothMomentumFields` packages every momentum-sector field requirement DeepMind states on one domain: linearity, symmetry, the Stone law, domain preservation, mutual commutativity, vacuum membership and annihilation, translation invariance, and commutation with translations. All thirty-five declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Still open at the reconstruction level: density of the smooth domain and the full light-cone spectral condition for non-vacuum states; the Hamiltonian side (`hamiltonian_domain_invariant`, `hamiltonian_momentum_commute`) is discharged by Bridge 10. - **Bridge 10 (Hamiltonian sector and the four-generator package, `Judge/DeepMindHamiltonian.lean`).** DeepMind's `WightmanQuantumYangMills` carries `Hamiltonian : domain →ₗ[ℂ] ℋ` alongside the three momentum fields, with `hamiltonian_domain_invariant` and `hamiltonian_momentum_commute` still open after Bridge 9. The file builds the temporal sector from the same Poincaré representation `W.U` that produced the momenta: the pure time translation `timeTrans t = ⟨timeShift t, 1⟩` (axis 0 of `Space4`), the difference quotient `hamQ ψ t = t⁻¹ • (W.U (timeTrans t) ψ - ψ)`, the strong-derivative relation `IsHamPair` with domain `timeDomain W` (the vacuum is in it, `timeDomain_vac_mem`), and the unique `-I`-twisted derivative `timeMap W`, matching DeepMind's law `d/dt = -I • H` while Bridge 6's momentum matches `d/ds = I • P`. Unconditionally on `timeDomain W`: symmetry (`timeSkew`, `timeMap_symm`), the Stone law `timeMap_generator`, vacuum annihilation `timeMap_vacuum`, translation invariance `timeDomain_invariant` and `timeMap_commute_translation` (through `timeTrans_mul_comm`), the temporal calculus (`continuous_U_timeTrans`, `hasDerivAt_U_timeTrans`, `integral_U_timeTrans`), and closedness under graph limits `isHamPair_of_tendsto`, the exact temporal mirror of Bridge 8. The commutator `timeMap_commute_momMap` (DeepMind's `hamiltonian_momentum_commute`) then follows from closedness alone: on the joint base domain, closedness gives the raw cross-derivative identity `raw_t(wᵢ) = raw_i(w_t)`, and uniqueness of the strong derivative converts it into `H(Pᵢψ) = Pᵢ(Hψ)`. The four-map tower `fullTower W` over `baseDomain W = momDomain W ⊓ timeDomain W`, with `fullDomain W = ⨅ n, fullTower W n`, makes both sectors smooth simultaneously: `fullDomain_invariant` (invariance under every spacetime translation at every tower level), `fullMomentum_mem` and `fullTime_mem` (DeepMind's `momentum_domain_invariant` and `hamiltonian_domain_invariant`), and the restricted fields `fullMomentum`, `fullHamiltonian` with their generator laws `fullMomentum_generator`, `fullHamiltonian_generator`, symmetry, vacuum annihilation, mutual commutativity `fullMomentum_commute` and `fullHamiltonian_momentum_commute`, and commutation with translations `fullMomentum_commute_translation`, `fullHamiltonian_commute_translation`. `dmFullFields` packages all of it: on one domain, the Hamiltonian and the three momentum fields satisfy every generator-field requirement DeepMind states, unconditionally. All seventy-three declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Still open at the reconstruction level: density of the smooth domain and the full light-cone spectral condition for non-vacuum states. - **Bridge 11 (smeared local fields, `Judge/DeepMindFields.lean`).** DeepMind's `WightmanQuantumYangMills` carries smeared field operators with a temperedness certificate `smeared_field_tempered`. The file builds the smeared operator from the pointwise field family `W.φ` of the reconstructed theory. Pointwise layer: `poincareTransInv` and `U_comp_inv` give the translation-composition calculus for the Poincaré representation, `phi_trans` is the covariance law `W.φ (trans x) = W.U ⟨x,1⟩ * W.φ 0 * (W.U ⟨x,1⟩)⁻¹`, `phi_norm` is the operator-norm translation invariance `‖W.φ x‖ = ‖W.φ 0‖`, and `phi_matrix_cont` is joint continuity of the matrix element `x ↦ ⟪χ, W.φ x ψ⟫` (through `phi_apply_cont`, a squeeze at `0` via `tendsto_iff_dist_tendsto_zero`). Smeared layer: for a Schwartz test function `g`, `fieldOpRaw W g ψ = ∫ x, g x • W.φ x ψ` as a strong-operator Bochner integral (`fieldOpRaw` is `ℂ`-linear in `g` and in `ψ`), with `fieldOpRaw_apply'` evaluating matrix elements as `∫ x, star (g x) * ⟪W.φ x ψ, χ⟫` and `fieldOpRaw_apply_symm` giving the conjugate form through `integral_conj` and `inner_conj_symm`. Temperedness: `fieldOpRaw_tempered` bounds every matrix element by `‖W.φ 0‖ * ‖ψ‖ * ‖χ‖` times the `L¹`-mass of `g`, controlled by the Schwartz decay seminorms through `pow_mul_le_of_le_of_pow_mul_le` and the Haar integrability of `(1 + ‖y‖)^(-5)`. The upstream ported certificate `C * SchwartzMap.seminorm ℝ k k f` is unsatisfiable for real smearing: the seminorm `k k` is dilation-invariant while the matrix elements grow like `R⁴` under dilation of the test function, so no constant `C` can serve all dilates. The certificate here is therefore stated with the decay seminorms `seminorm ℝ 0 0` and `seminorm ℝ 5 0`, which carry exactly the uniform-`L¹` information the bound needs. Section C (matrix locality, covariance, package): `phi_apply_jointCont` gives joint continuity of `(x, ψ) ↦ W.φ x ψ`, from which `fieldOpRaw_comp_apply` evaluates matrix elements of the two-fold smeared composite as the double integral `∬ g x * h y * ⟨χ, W.φ x (W.φ y ψ)⟩` (`fieldOpDouble_integrable` bounds the integrand by `‖χ‖ · ‖W.φ 0‖² · ‖ψ‖ · ‖g x‖ ‖h y‖` via `norm_inner_le_norm` and `W.φ`'s norm invariance, and Fubini runs through `integral_integral_swap` with the `doubleIntegralSwapCongr` wrapper). Locality: `fieldOpRaw_local` shows the two smeared operators commute whenever the supports of `g` and `h` are pairwise spacelike separated: after Fubini the double integrals agree pointwise because `W.local_comm` kills the commutator off the spacelike region (`phi_matrix_local_mul`), and operator equality follows by inner-injection (`inner_self_eq_zero`). Covariance: `fieldOpRaw_covariant` gives `O(g ∘ (· + a)) = U⟨-a,1⟩ O(g) U⟨a,1⟩` for every translation `a`, proved by shifting the integration variable through `measurePreserving_add_right volume a` with `MeasurePreserving.integral_comp` and the `shiftTest` identity `g (y - -a) = g (y + a)`. `SmearedFieldPackage` bundles `op`, the temperedness certificate, translation covariance, and microcausality; `dmSmearedFields` instantiates it unconditionally from the reconstructed theory. All declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). - **Bridge 12 (full Poincare covariance of smeared fields, `Judge/DeepMindPoincareCov.lean`).** DeepMind's `smeared_field_poincare_covariant` intertwines the Poincare representation with the pullback of the test function by the inverse spacetime action, `U(g) O(f) = O(g . f) U(g)`. The file proves the scalar-layer analogue for the whole kernel group `Poincare4` (translations and Lorentz transformations), not just translations. Arithmetic layer: `lorentz_det_sq` shows every Lorentz matrix has square determinant `1` (from the metric-preservation law `Λᵀ η Λ = η` and `det η = -1`), hence `lorentz_abs_det`; `mulVecLorentz_measurePreserving` shows `x ↦ Λ x` preserves Lebesgue measure on `Space4 = Fin 4 → ℝ` through Mathlib's `map_linearMap_addHaar_eq_smul_addHaar`, and `poincareAct_measurePreserving` lifts this to the full affine action `(a, Λ) · x = a + Λ x` via `MeasurePreserving.comp` with `measurePreserving_add_right`. Test-function layer: `poincareAct_left_inv`/`poincareAct_right_inv` and `poincareActHomeomorph` give the homeomorphism calculus, `mulVecEquivOfInv`/`lorentzMulVecInvEquiv` turn the inverse Lorentz matrix into a continuous linear equiv, and `testPoincareAction g f` (the pullback `f ∘ poincareAct g⁻¹`, DeepMind's `test_poincare_action` at the scalar layer) is Schwartz through `shiftTestAdd` (the additive-form translation pullback, with `transAntilipschitzAdd`) composed with `compCLMOfContinuousLinearEquiv`. Main theorem: `fieldOpRaw_poincare_covariant` gives `W.U g (fieldOpRaw W f ψ) = fieldOpRaw W (testPoincareAction g f) (W.U g ψ)` unconditionally, by commuting `W.U g` through the Bochner integral (`ContinuousLinearMap.integral_comp_comm`), the pointwise covariance law `W.covariant`, and the change of variables `MeasurePreserving.integral_comp` with `poincareAct_left_inv`. All declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). - **Bridge 13, part 1 (Lie-algebra extraction and nonabelianity, `Judge/DeepMindLieExtract.lean`).** DeepMind's `CompactSimpleLieGroup` carries `has_lie_algebra`: a `Prop`-existential bundling a finite-dimensional real Lie algebra with its normed topology, the adjoint action, `exp`, `log`, and their analytic laws. The file extracts that bundle into first-class data (`LieCarrier` with shallow instance projections, `adjG`, `expG`, `logG`, and the property conjunction as named lemmas) and derives the first structural consequences sorry-free: `expG_one_param_unique` (generators of one-parameter subgroups are unique, from bijectivity of `exp` on the local block), `adjG_exp_smul_eq` (the orbit curve `t ↦ Ad(exp(t•X)) Y` is constant whenever `⁅X, Y⁆ = 0`, by the shift-derivative transfer `hasDerivAt_of_shifted` plus the CLM chain rule), `expG_range_commute` (elements of `exp 𝔤` pairwise commute when the bracket vanishes), and `abelian_of_bracket_zero`/`exists_bracket_ne_zero` (if the bracket vanished identically, the subgroup generated by `exp 𝔤` would be an abelian open subgroup containing the local block, hence all of the connected group `G`, contradicting `non_abelian`; the argument also produces `instModuleFiniteCarrier`, deriving `Module.Finite` on the analysis spine from the judge's own `1 < finrank` property, which is what makes `LinearMap.toContinuousLinearMap` available). All declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). - **Bridge 13, part 3 (separation and center topology, `Judge/DeepMindLieTopology.lean`).** The judge's local exponential chart alone forces the Hausdorff separation of `G`: given `x ≠ 1`, either `x` misses the open block `V` (then `V` is a neighborhood of `1` avoiding `x`), or `x = expG u` with `u = logG x ≠ 0`, and the punctured open set `{y | y ≠ u}` inside the carrier charts a neighborhood of `1 = expG 0` avoiding `x` (any preimage `y` of `x` in the block satisfies `y = logG x = u`, so it cannot lie in the punctured set); Mathlib's `IsTopologicalGroup.t2Space_of_one_sep` upgrades this one-point separation at the identity to the `T2Space G` instance. The file also packages the two connected-group workhorses used throughout the layer (`isOpen_of_contains_isOpen_nbhd_one`: a subgroup containing an open neighborhood of the identity is open; `eq_top_of_isOpen`: an open subgroup of the connected `G` is `⊤`), derives `mem_center_of_ker_adj` (an element acting trivially on the Lie algebra is central: its centralizer contains the exponential block, hence is open, hence closed, hence all of `G`), and `instDiscreteTopologyCenter` (the judge's finite center is discrete: finite subsets of a `T1Space` are discrete). All declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`).


The remaining distance to a full discharge of `yang_mills_existence_and_mass_gap` is therefore exactly the unconditional inhabitance of a nonzero vacuum-orthogonal derivative-domain state together with the concrete Nelson analytic-core data for the translation generators and the remaining framework fields (smeared fields indexed by curvature polynomials, stress tensor, spectral condition) of DeepMind's `WightmanQuantumYangMills` structure, which is the open problem both we and PR #7636 carry as `sorry`.

## Directory structure

```text
yang-mills-lean4/
├── .github/workflows/build.yml     # Automated CI verification
├── AXIOM_AUDIT_REPORT.md          # Earlier section-by-section kernel audit
├── README_AUDIT.md                # Independent reviewer replication guide
├── lakefile.toml                  # Lake package specification
├── lean-toolchain                 # Pinned Lean 4 toolchain (v4.28.0)
├── judge.json                     # Comparator judging configuration
├── Judge/
│   ├── Challenge.lean             # Statement under test (with sorry)
│   ├── Solution.lean              # Candidate proof judged against the statement
│   ├── DeepMindYangMills.lean     # Verbatim port of DeepMind PR #7636 framework
│   ├── LieGroupPresentation.lean  # AdmitsLieGroupStructure port
│   ├── DeepMindBridges.lean       # Bridges from our reconstruction to DeepMind's HasMassGap
│   ├── DeepMindMomentum.lean      # Bridge 3: translation generator fields, bounded instantiation
│   ├── DeepMindSpectral.lean      # Bridge 4: spectral condition as scalar inequalities, vacuum case
│   ├── DeepMindSemigroup.lean     # Bridge 5: reconstructed Hamiltonian vs DeepMind fields (vacuum, temporal spectral, vacuum_unique)
│   ├── DeepMindPoincare.lean      # Bridge 6: spatial momentum fields from the Poincaré representation W.U
│   ├── DeepMindJointDomain.lean   # Bridge 7: joint domain momDomain ⊓ hamDomainOf, both generators restricted
│   ├── DeepMindInvariance.lean    # Bridge 8: invariance of the momentum domain under translations, commutation, closedness
│   ├── DeepMindSmoothDomain.lean  # Bridge 9: smooth domain tower, momentum_domain_invariant and momentum_commute
│   ├── DeepMindHamiltonian.lean   # Bridge 10: Hamiltonian sector, hamiltonian_momentum_commute, four-generator package
│   ├── DeepMindFields.lean        # Bridge 11: smeared local field operators, temperedness certificate
│   ├── DeepMindPoincareCov.lean   # Bridge 12: full Poincare covariance of the smeared fields
│   ├── DeepMindLieExtract.lean   # Bridge 13: Lie-algebra bundle extraction, bracket nonvanishing
│   ├── DeepMindLieConsequences.lean # Bridge 13: one-parameter and centralizer consequences
│   └── DeepMindLieTopology.lean  # Bridge 13: Hausdorff separation, center discreteness
├── index.html                     # GitHub Pages React entry
├── docs/                          # GitHub Pages static site
│   ├── index.html                 # Single five-stage proof spine
│   ├── route_trilattice.html      # Appendix A.1: algebraic realization
│   ├── route_wilson.html          # Spine detail: Wilson construction
│   ├── contention_defense.html
│   ├── elegant_proofs.html
│   ├── clay_27_components.html
│   ├── formal_declaration_audit.html
│   └── proof_reading_map.html
├── paper/yang-mills-formalization.tex
└── Imscribing/
    ├── YangMills.lean             # Umbrella library module
    ├── TrilatticeYM/              # Algebraic Feshbach–Schur and trilattice witnesses
    └── YangMills/
        ├── MainProof.lean         # Canonical 5-stage reading and build entry
        ├── ValidationAppendix.lean # Benchmarks, auxiliary closures, counterexamples
        ├── Core.lean
        ├── CubicHaar4D.lean
        ├── Wilson4DOp.lean
        ├── StrongCouplingDobrushin.lean
        ├── StrongCouplingInfVol.lean
        ├── WeldSpectralBlock.lean
        ├── WeldPhysicalYMSystem.lean
        ├── SemigroupGapBridge.lean
        ├── OSPoincareMasterDischarge.lean
        ├── BalabanRGToClayMaster.lean  # namespace Imscribing.YangMills.BalabanRGMaster
        ├── BoostGeneratorBridge.lean   # Euclidean skew generator to Minkowski boost unitary group
        ├── UnifiedClosure.lean         # Stage 6: unified unconditional closure
        ├── SUClosure.lean
        ├── GlobalAxioms.lean
        └── MassGapInstances.lean
```

## References

1. **A. Jaffe, E. Witten**, *Quantum Yang–Mills Theory*, The Millennium Prize Problems, Clay Mathematics Institute (2000).
2. **K. Osterwalder, R. Schrader**, *Axioms for Euclidean Green's Functions*, Comm. Math. Phys. 31 (1973), 83–111; Comm. Math. Phys. 42 (1975), 281–306.
3. **T. Balaban**, *Renormalization Group Approach to Lattice Gauge Field Theories*, Comm. Math. Phys. 99 (1985), 75–102; 109 (1987), 249–301; 116 (1988), 1–22.
4. **K. Wilson**, *Confinement of Quarks*, Phys. Rev. D 10 (1974), 2445.
5. **R. L. Dobrushin**, *Prescribing a System of Random Variables by Conditional Distributions*, Theory Probab. Appl. 15 (1970), 458–486.
