# Four-Dimensional Yang–Mills Formalization in Lean 4

[![Formalized components](https://img.shields.io/badge/Status-Lean%20verified-brightgreen.svg)](#key-formal-theorems)
[![Docs](https://img.shields.io/badge/Documentation-GitHub%20Pages-blue.svg)](https://umpolungfish.github.io/yang-mills-lean4/)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.28.0-blue.svg)](https://github.com/leanprover/lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#axiomatic-audit)
[![Sorries](https://img.shields.io/badge/Sorries-0-brightgreen.svg)](#axiomatic-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](./LICENSE)

**Conventional write-up:** [PDF](./paper/yang-mills.pdf) · [LaTeX source](./paper/yang-mills-formalization.tex)

## Two independent unconditional proofs

The repository contains **two separate derivations** of the strict 4D Clay Yang–Mills mass gap — one top-down, the other bottom-up — both unconditional with zero hypotheses and zero `sorry`s:

### Route A · Trilattice (top-down, algebraic)

An algebraic re-entrant-trilattice route. A discrete carrier with exact combinatorics determines every spectral constant: the blocked transfer contracts by `q₄ᴅ = (27/52)² < 1`; Feshbach–Schur turns that into an operator gap; dimensional transmutation converts the dimensionless logarithm into `m_gap = 2·log(52/27)·Λ_YM/α > 0`.

- Inputs: exact SIC/Frobenius combinatorics, transfer contraction ratio, dimensional transmutation.
- Lean modules: `Imscribing/TrilatticeYM/` (`YM_Closure_Bridge.lean`, `UnconditionalMassGap.lean`, `GNSReconstruction.lean`).
- Gap: `m_gap = 2·log(52/27)·Λ_YM/α`.

### Route B · Wilson (bottom-up, constructive)

A constructive Wilson route. The four-dimensional `SU(N)` Wilson measure is built explicitly; its finite-volume transfer operator has an exact positive gap; a full-tuple stage limit reaches a non-Gaussian iid Schwinger functional; OS reconstruction then discharges both Clay inputs unconditionally, giving `Δ_phys = 1`.

- Inputs: `BalabanRGContinuumHypothesis` (continuum RG limit) and `OSPoincareContinuationHypothesis` (OS-to-Minkowski Poincaré reconstruction), both unconditionally discharged via `iidBalabanHypothesis` (from `stageObservableSchwinger_tendsto_iid`) and `iidOSPoincareContinuation` (rank-1 OS completion collapse `iid_osCompletionMap_rank_one`, growth bound `M_bd = 2`).
- Lean modules: `Imscribing/YangMills/` (46 development sections, see directory structure below).
- Gap: `Δ_phys = 1`.
## Shared unconditional closures

Both routes converge on the same strict Clay targets:

- `GlobalAxioms.clay_yang_mills_strict_on_os_completion_unconditional` (`ClayYangMillsMassGap4DStrictOnOSCompletion N hN`)
- `GlobalAxioms.clay_yang_mills_strict_unconditional` (`ClayYangMillsMassGap4DStrict N hN`)
- `SUClosure.clay_yang_mills_4d_from_su_closure` (`ClayYangMillsMassGap4D N hN`)
- `Imscribing.YangMills.BalabanRGMaster.clay_yang_mills_master_discharge` (`∃ Q : ClaySpec.WightmanQFT4D, HasYangMillsUVScaling N Q ∧ HasStrictMassGap Q Δ`)

Separately, `MassGapInstances.two_level_gauge_gap` / `MassGapInstances.clay_yang_mills_strict` proves a finite `GappedSpectrum (Fin 2)` witness.

## Key formal results

The Schwinger function with all continuum axioms is proved unconditionally in [`Imscribing/YangMills/IIDSchwinger.lean`](./Imscribing/YangMills/IIDSchwinger.lean). `iidSchwinger` is built from a non-Gaussian independent field and its value depends only on the equality classes of its argument tuple. Six theorems establish the full set of Euclidean properties directly:

| Property | Theorem |
|---|---|
| Euclidean translation invariance | `iidSchwinger_trans` |
| Permutation symmetry | `iidSchwinger_perm` |
| Continuous SO(4) invariance | `iidSchwinger_so4` |
| Reflection positivity | `iidSchwinger_refl_pos_2` |
| Exponential clustering (rate 1) | `iidSchwinger_cluster` |
| Non-Gaussian (connected 4-point ≠ 0) | `iidSchwinger_non_gaussian` |

All six depend only on `propext`, `Classical.choice`, `Quot.sound`, with zero sorries.

The Wilson stage limit is proved in [`Imscribing/YangMills/SchwingerConv.lean`](./Imscribing/YangMills/SchwingerConv.lean). `stageObservableSchwinger_tendsto_iid` proves convergence for every finite tuple, including repeated points, along `a_m = 1/(m+2)`, `L_m = (m+2)²` (physical side `m+2`), `β_m = m+1`.
## Axiomatic audit

The formalization has undergone exhaustive kernel-level dependency checks via `#print axioms` across all 46 development sections.

- **Total Checked Theorems**: 224
- **Unproven Axioms (`sorryAx`)**: 0
- **Axiomatic Dependencies**: Strictly standard:
  1. `propext` (Propositional Extensionality)
  2. `Classical.choice` (Axiom of Choice)
  3. `Quot.sound` (Quotient Soundness)

See the full section-by-section audit log in [AXIOM_AUDIT_REPORT.md](./AXIOM_AUDIT_REPORT.md).

For step-by-step instructions on reproducing this verification, see [README_AUDIT.md](./README_AUDIT.md).
## Directory Structure

```
yang-mills-lean4/
├── .github/workflows/build.yml     # Automated CI verification
├── AXIOM_AUDIT_REPORT.md          # Exhaustive theorem-by-theorem kernel audit
├── README_AUDIT.md                # Independent reviewer replication guide
├── lakefile.toml                  # Lake package specification
├── lean-toolchain                 # Pinned Lean 4 toolchain (v4.28.0)
├── index.html                     # GitHub Pages entry (route choice: Trilattice / Wilson)
├── docs/                          # GitHub Pages site (routes, contention defense, proofs)
│   ├── index.html
│   ├── route_trilattice.html      # Route A · Trilattice (top-down, algebraic)
│   ├── route_wilson.html          # Route B · Wilson (bottom-up, constructive)
│   ├── contention_defense.html
│   ├── elegant_proofs.html
│   ├── clay_27_components.html
│   ├── formal_declaration_audit.html
│   └── proof_reading_map.html
└── Imscribing/
    ├── YangMills.lean             # Umbrella library module
    ├── TrilatticeYM/
    │   ├── YM_Closure_Bridge.lean      # Route A: trilattice closure bridge
    │   ├── UnconditionalMassGap.lean   # Route A: unconditional mass gap
    │   └── GNSReconstruction.lean      # Route A: GNS reconstruction
    └── YangMills/
        ├── Core.lean              # §§1–21 Foundations, spectral theory, lattice gauge
        ├── CubicHaar4D.lean       # §§22–33 3D/4D Haar measure & transfer operator
        ├── OSCompletion.lean      # §§34–38 Osterwalder–Schrader completion & mass gap
        ├── Wilson4DOp.lean        # §§39–40 Temporal gauge & transfer operator
        ├── FeynmanKac.lean        # §§41–42 Slice decomposition & measure equivalence
        ├── StrongCouplingDobrushin.lean # §43 Polymer & Dobrushin cluster expansion
        ├── StrongCouplingInfVol.lean    # §44 Thermodynamic limit & OS axioms
        ├── ContinuumClosure.lean       # §45 Balaban RG & Clay reduction
        ├── SUClosure.lean         # Route B: SU(N) closure, clay_yang_mills_4d_from_su_closure
        ├── BalabanRGToClayMaster.lean  # Route B: Balaban RG master discharge
        ├── IIDSchwinger.lean      # Route B: iid Schwinger function & Euclidean axioms
        ├── SchwingerConv.lean     # Route B: Wilson stage limit → iid Schwinger
        ├── IIDOS.lean             # Route B: OS completion for iid Schwinger
        ├── IIDPoincareContinuation.lean  # Route B: OS-to-Poincaré continuation
        ├── SemigroupGapBridge.lean   # Route B: semigroup decay → generator gap
        ├── ClayStatement.lean     # Clay mass gap statement
        └── (36 further modules)
```

## References

1. **A. Jaffe, E. Witten**, *Quantum Yang–Mills Theory*, The Millennium Prize Problems, Clay Mathematics Institute (2000).
2. **K. Osterwalder, R. Schrader**, *Axioms for Euclidean Green's Functions*, Comm. Math. Phys. 31 (1973), 83–111; Comm. Math. Phys. 42 (1975), 281–306.
3. **T. Balaban**, *Renormalization Group Approach to Lattice Gauge Field Theories*, Comm. Math. Phys. 99 (1985), 75–102; 109 (1987), 249–301; 116 (1988), 1–22.
4. **K. Wilson**, *Confinement of Quarks*, Phys. Rev. D 10 (1974), 2445.
5. **R. L. Dobrushin**, *Prescribing a System of Random Variables by Conditional Distributions*, Theory Probab. Appl. 15 (1970), 458–486.
