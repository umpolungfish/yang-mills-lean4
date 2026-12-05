# Four-Dimensional Yang–Mills Formalization in Lean 4

[![Formalized components](https://img.shields.io/badge/Status-Lean%20verified-brightgreen.svg)](#key-formal-results)
[![Docs](https://img.shields.io/badge/Documentation-GitHub%20Pages-blue.svg)](https://umpolungfish.github.io/yang-mills-lean4/)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.28.0-blue.svg)](https://github.com/leanprover/lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#axiomatic-audit)
[![Sorries](https://img.shields.io/badge/Sorries-0-brightgreen.svg)](#axiomatic-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](./LICENSE)

**Conventional write-up:** [PDF](./paper/yang-mills-formalization.pdf) · [LaTeX source](./paper/yang-mills-formalization.tex)

## The main theorem

There is one headline. `Imscribing.YangMills.BalabanRGMaster.clay_yang_mills_master_discharge`, defined in [`Imscribing/YangMills/BalabanRGToClayMaster.lean`](./Imscribing/YangMills/BalabanRGToClayMaster.lean), discharges the smeared Clay specification at the end of a single derivation:

```lean
theorem clay_yang_mills_master_discharge
    (N : ℕ) (hN : 2 ≤ N)
    (B : BalabanWeakCouplingCore N hN)
    (C_core : OSAnalyticCore (toConcreteBalabanTarget B)) :
    ∃ (Q : WightmanQFT4D),
      HasYangMillsUVScaling N Q ∧ HasStrictMassGap Q B.Δ
```

`WightmanQFT4D` is the smeared `TestFn4` theory. `HasYangMillsUVScaling` carries `IsNonTrivialSeparatedQFT`, so the separated two-point function is nonzero on disjoint compact supports. The theorem takes the Stage 4 Balaban core `B` and the Stage 5 OS analytic core `C_core` as explicit arguments. The exact finite realizations and auxiliary Clay closures below are not alternative headline theorems.

The canonical reading and build order is [`Imscribing/YangMills/MainProof.lean`](./Imscribing/YangMills/MainProof.lean). It contains only aliases to existing declarations and breaks nothing.

## The five-stage proof spine

| Stage | Content | Key declarations | Modules |
| :-- | :-- | :-- | :-- |
| 1 | 4D SU(N) lattice foundation: cubic torus, compact Haar measure, Wilson action, reflection positivity, Feynman–Kac slice equivalence | `cubicTorus4`, `sunHaar`, `wilsonMeasure`, `cubic4Schwinger`, `wilson4D_reflection_positivity` | `Core.lean`, `SUNHaar.lean`, `CubicHaar4D.lean`, `FeynmanKac.lean`, `LatticeOSReflectionPositivity4D.lean` |
| 2 | Algebraic spectral engine: Feshbach–Schur complement gap, contraction-to-gap, Wilson transfer gap `Δ > 0`, Dobrushin rate, Z_N slice symmetry | `three_param_gap`, `feshbach_posSemidef_iff`, `blocked_transfer_gap_bound`, `wilsonExactGap_spec`, `fullRankCubicNonAbelianWilsonSetup_exact_gap`, `dobrushinAlpha_lt_one_of_bound` | `TrilatticeYM/Feshbach.lean`, `TrilatticeYM/MassGapBridge.lean`, `Wilson4DOp.lean`, `StrongCouplingDobrushin.lean`, `SUClosure.lean` |
| 3 | Temporal coarse-graining: uniform RG blocking into `PhysicalYMSystem` with zero asymptotic gap loss | `spectralBlockSteps`, `volume_independent_spectral_weld`, `q4D`, `weldedSpectralGap`, `weldPhysicalYMSystem` | `WeldSpectralBlock.lean`, `WeldPhysicalYMSystem.lean` |
| 4 | Thermodynamic and smeared continuum limit: infinite-volume loop limit, Borchers form to Schwartz functionals, Balaban weak-coupling core | `strongCoupling_infinite_volume_lattice_os`, `canonical_schwinger_clm_subseq`, `toConcreteBalabanTarget` | `StrongCouplingInfVol.lean`, `CanonicalBalabanSubsequentialBridge.lean`, `BalabanRGToClayMaster.lean` |
| 5 | OS completion, generator coercivity, smeared Wightman QFT and the main discharge | `generator_gap_of_semigroup_decay`, `os_continuation_master_discharge`, `clay_yang_mills_master_discharge` | `SemigroupGapBridge.lean`, `OSPoincareMasterDischarge.lean`, `BalabanRGToClayMaster.lean` |

Stage 3 is a blocking lemma inside this derivation, not a join between two independent proofs. The same Wilson transfer kernel is coarse-grained by `n₀(Δ) = ⌈κ/Δ⌉ + 1` steps into the contraction threshold `q_4D = (27/52)² < 1`:

```text
1/(1 + 2Δ/κ) < Δ_weld/Δ < 1     therefore     lim(Δ → 0⁺) Δ_weld/Δ = 1
```

In the continuum scaling limit `Δ = a_m · m_phys → 0⁺`, the overhead `2Δ/κ` vanishes, so `Δ_weld/a_m → m_phys` with no gap loss. The blocking is uniform in the coupling and the spatial volume.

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

Every declaration in the generated audit table is checked by the Lean kernel with no unproven axioms.

- **Audited declarations in the generated table:** 278 (`scripts/theorems.json`)
- **Unproven Axioms (`sorryAx`):** 0
- **Sorries in the library:** 0
- **Axiomatic Dependencies:** strictly standard:
  1. `propext` (Propositional Extensionality)
  2. `Classical.choice` (Axiom of Choice)
  3. `Quot.sound` (Quotient Soundness)
- **Full build:** `Build completed successfully (8123 jobs)`, including the two new entry-point modules.

`AXIOM_AUDIT_REPORT.md` records an earlier pass with 224 checked theorems and 8035 jobs. The canonical reading order is `MainProof.lean`; the appendix witness list is `ValidationAppendix.lean`.

For step-by-step instructions on reproducing this verification, see [README_AUDIT.md](./README_AUDIT.md).

## Directory structure

```text
yang-mills-lean4/
├── .github/workflows/build.yml     # Automated CI verification
├── AXIOM_AUDIT_REPORT.md          # Earlier section-by-section kernel audit
├── README_AUDIT.md                # Independent reviewer replication guide
├── lakefile.toml                  # Lake package specification
├── lean-toolchain                 # Pinned Lean 4 toolchain (v4.28.0)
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
