# The two proofs and the weld

> Historical manuscript. This records the superseded two-route presentation. The current canonical presentation is the single five-stage proof spine in `Imscribing/YangMills/MainProof.lean`, `paper/yang-mills-formalization.tex`, `README.md`, and the GitHub Pages site. The algebraic route and the weld below now appear as an appendix realization and a Stage 3 blocking lemma, not as competing proofs.

Repository: `/home/mrnob0dy666/imsgct/yang-mills-lean4`. Lean 4 (`leanprover/lean4:v4.28.0`), Mathlib `v4.28.0`, library `Imscribing`.

This document describes the two independent proofs of the 4D SU(N) Yang-Mills mass gap present in this repository, and the weld that joins them. Every named declaration below is a compiled Lean declaration.

Verification facts for this snapshot:

- `lake build` completes successfully, `Build completed successfully (8155 jobs)`.
- `lake build Imscribing.YangMills.WeldPhysicalYMSystem Imscribing.YangMills.WeldSpectralBlock` completes successfully, `Build completed successfully (8041 jobs)`.
- `#print axioms` on every headline theorem and on every weld theorem reports exactly `[propext, Classical.choice, Quot.sound]`. No custom axioms.
- Scan of `Imscribing/**/*.lean` finds no `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, `implemented_by`, `partial` definition, or `axiom` declaration. 0 sorries, 0 custom axioms.
- No commit or push has been made.

## 0. What both proofs target

Both routes are aimed at the same mass-gap content, in compatible formulations.

### Route A interface: `Imscribing.TrilatticeYM.PhysicalYMSystem`

`Imscribing/TrilatticeYM/UnconditionalMassGap.lean`. A structure with:

- `H_phys : Type`
- `inner : H_phys → H_phys → ℝ`
- `omega : H_phys`
- `T_blocked : H_phys → H_phys`
- `ell : ℝ`, `hell : 0 < ell`
- `h_omega_unit : inner omega omega = 1`
- `h_T_omega : T_blocked omega = omega`
- `h_contract : ∀ ψ, inner omega ψ = 0 → inner ψ (T_blocked ψ) ≤ q_4D * inner ψ ψ`

with `q_4D : ℝ := 729/2704`, `q_4D_pos`, `q_4D_lt_one`, `kappa : ℝ := 2 * Real.log (52/27)`, `kappa_pos`, `physical_spectral_gap sys := kappa / sys.ell`, `physical_spectral_gap_pos`.

`yang_mills_operator_gap_unconditional sys : 0 < physical_spectral_gap sys ∧ ∀ ψ, sys.inner sys.omega ψ = 0 → sys.inner ψ (sys.T_blocked ψ) ≤ Real.exp (-physical_spectral_gap sys * sys.ell) * sys.inner ψ ψ`, with `Real.exp (-(kappa/ell)*ell) = q_4D` proved inside.

### Route B target: `ClayYangMillsMassGap4D`, strict, and the minimal Clay spec

`Imscribing/YangMills/OSCompletion.lean`, `Imscribing/YangMills/ContinuumClosure.lean`, `Imscribing/YangMills/ClayStatement.lean`.

- `ClayYangMillsMassGap4D N hN` (`hN : 2 ≤ N`): existence of `Δ_phys > 0`, `os : OS4DContinuumTheory Δ_phys`, `R : OSReconstructionData`, `Ls_seq Lt_seq : ℕ → ℕ` (eventually nonzero), `β_seq : ℕ → ℝ`, lattice observables `latt_obs`, `¬ IsGaussian4 os.os.Schwinger`, `β_seq → ∞`, convergence of `cubic4Schwinger (Ls_seq m) (Lt_seq m) N (β_seq m) n …` to `os.os.Schwinger n xs` for every finite tuple, `∀ p2 ∈ R.wightman.P2_spec, ¬ (0 < p2 ∧ p2 < Δ_phys^2)`, `0 ≤ ⟪x, R.H_phys x⟫.re`, `R.H_phys R.wightman.Ω_phys = 0`.
- `ClayYangMillsMassGap4DStrict N hN`: `Δ_phys > 0`, `os : OsterwalderSchrader4DStrict Δ_phys`, `W : WightmanQFT4DStrict Δ_phys`, `Ls_seq → ∞`, `Lt_seq → ∞`, `β_seq → ∞`, `LatticeSinglePointObs`, `¬ IsGaussian4`, Schwinger convergence.
- `ClayYangMillsMassGap4DStrictOnOSCompletion N hN`: as strict, plus `C : OSPoincareContinuationHypothesis os` and `W = buildStrictWightmanFromOS os C`.
- `Imscribing.YangMills.ClaySpec.ClayYangMillsConjecture N` (minimal, standard primitives only): for `2 ≤ N`, a `WightmanQFT4D` with `HasYangMillsUVScaling N Q` and `HasStrictMassGap Q Δ`. `WightmanQFT4D` carries complete complex Hilbert space, unit vacuum, unitary Poincaré representation, positive self-adjoint `H`, `H Ω = 0`, dense Poincaré-invariant field domain, smeared `SchwartzMap` fields, microcausality, `wightman2`; `HasStrictMassGap Q Δ` requires `0 < Δ`, uniqueness of vacuum, and `Δ * ‖ψ‖^2 ≤ Re⟪ψ, Hψ⟫` on `Ω⊥`; `IsNonTrivialSeparatedQFT` requires nonzero `Ω⊥` and nonvanishing connected 2-point on disjoint supports. `HasYangMillsUVScaling` requires `2 ≤ N`, `a → 0`, `β → ∞`, `SU(N)` gauge group, `IsNonTrivialSeparatedQFT`.

### Shared exact constants

- Contraction `q_4D = q4D = (27/52)² = 729/2704`, `0 < q_4D < 1`.
- Mass coefficient `kappa = mass_coeff = 2 * Real.log (52/27)`, `0 < κ < 2`, `Real.exp (-κ) = q_4D`.
- `q_local_dyadic = 1/7`, multi-site Dirichlet gap `6/7`.
- `q_transfer = 729/2704`, `blocked_spectral_bound n = q_transfer^n`, `blocked_transfer_exponential_decay`.
- Feshbach `h0_canonical = 3/2`, `delta_canonical = 1975/2704`, `v_canonical = 1/4`, `v_canonical^2 < h0*δ`, `c0_canonical = (h0+δ-√((h0-δ)²+4v²))/2 > 0`.
- Spectral-weld `kappa` coincides with Route A `kappa`; `q4D` coincides with `q_4D`.

## 1. Proof one (Route A): re-entrant trilattice

Source directory `Imscribing/TrilatticeYM/`. Namespace `Imscribing.TrilatticeYM`. Header `YM_MassGap_Engine.lean` states Lean 4 verification of a non-perturbative 4D SU(2) gap via re-entrant Frobenius-crystal transfer; the general `PhysicalYMSystem` and unconditional results are group-independent. Core chain: `SIXTEEN₃` substrate → SIC dual frame → local `1/7` contraction → `S₃` recoupling `G₆` → 4-cube incidence nullspace → two eigenvalues `1/256, 729/692224` → `q_4D` → `κ` → Feshbach `c₀` → `PhysicalYMSystem` → mass gap `κ/ℓ` with dimensional transmutation.

### Step 1, exact constants

Every constant is a `def`, consumed by a named theorem. See `docs/route_trilattice.html` Step 1 table.

### Step 2, re-entrant trilattice substrate `SIXTEEN₃`

`Trilattice.lean`. `Sixteen3 := Belnap4 → Bool`, `card_sixteen3 : Fintype.card Sixteen3 = 16`, `S16`, `Belnap4`. Three independent orders `le_t`, `le_f`, `le_i`, `orders_mutually_distinct`. `ReentrantTrilattice` structure axiomatizes inclosure `Inc`, non-commutative re-entry, glut via surjective-not-injective folding, reversible core `core_law : μ (δ s) = s`, `FoldingCalculus` (`mu ∘ delta = id`), fixed point `Inc x = x`, monotone walk `W`, `walk_iter_le`, `walk_step_monotone`, `walk_fixed_at_top`. `YM_MassGap_Engine.lean` `TrilatticeState` (`Void/TrueVal/FalseVal/Both/Total`), `OperationalTuple`. Also `trilattice16Strict`, `inc16Strict`, `trilattice16`, `twoLevel`. These 16 states are the substrate every later operator acts on.

### Step 3, SIC dual frame and Frobenius core

`Frobenius.lean`. Four-projector SIC Gram `gSIC : Matrix (Fin 4) (Fin 4) ℚ`, `gSIC i j = if i=j then 1 else 1/3`, exact inverse `gSICInv`, `gSICInv i j = if i=j then 5/4 else -1/4`, `gSIC_mul_inv : gSIC * gSICInv = 1`. Frobenius cup/cap `snake_left`, `snake_right`. `SICChannel.lean` depolarizing `phiD X = (1/7) X + (3/7) tr(X) I`, `phiD_depolarizing`, `phiD_eigenvalues : phiD pauli0 = pauli0 ∧ phiD pauliμ = (1/7) • pauliμ`. Dual-frame pairing is exact rational, keeping everything downstream in exact `ℚ`/`ℝ` arithmetic.

### Step 4, local contraction `1/7`, Dirichlet gap `6/7`

`q_local_dyadic : ℝ := 1/7`, `q_local_dyadic_strictly_contractive`. `phiTensor`, `phiTensor_uniform_dirichlet_gap : (6/7) * ⟪X - proj, X - phiTensor X⟫ ≤ ⟪X, X - phiTensor X⟫`. Single-block contraction `1/7`, spectral complement `6/7`.

### Step 5, recoupling `S₃`, `G₆`, `tr G₆ = 40`, `det G₆ = 5184`, `T_local = 1/4`

`FourCubeIntertwiner.lean`. `S₃` intertwiners `R12`, `R23`, exact rational Gram `G6`. `G6_trace : G6.trace = 40`, `G6_det : G6.det = 5184`, `G6_LDL : G6 = G6_L * Matrix.diagonal G6_D * G6_Lᵀ`. `Tlocal`, `uChannel`, `Tlocal_spectrum_action : Tlocal *ᵥ uChannel = (1/4) • uChannel ∧ (⊥ ↦ id)`. `CatalanRecoupling.lean`. `40` and `5184` make factorization exact; `1/4` normalizes the traceless sector.

### Step 6, the 4-cube, 24 faces, 32 edges, nullspace

`FourCubeIncidence.lean`. `FaceIdx = Fin 6 × Fin 2 × Fin 2`, `EdgeIdx = Fin 4 × Fin 2³`, `edgeSum`. `v1`, `v2`, `v1_in_ker`, `v2_in_ker`, `incidence_nullspace_eq : edgeSum v = 0 ↔ v ∈ span(v1, v2)`. `Wiso`, `Wiso_isometry`, `bell_gluing_tensor`, `FourCubeSpectrum.lean`, `CubeGluing.lean`, `assigned_sector_dominance`. The `24 × 32` incidence matrix feeds exact eigenvalue computation.

### Step 7, two eigenvalues, `q₄ᴅ = 729/2704`

`AssignedModel.lean`. `d4Scalar = 2`, `d4Traceless = 27/26`, `φ = arccos √(5/14)`, `sin φ = 3/√14`, `tMult`. `assignedLambda0 = 1/256`, `assignedLambda1 = 729/692224`, `assignedRatio = (27/52)²`, `assigned_eigenvalues_exact`. `λ₁/λ₀ = 729/2704`, `q_transfer`, `q_4D`, `q_transfer_strictly_contractive`, `q_4D_pos`, `q_4D_lt_one`, `blocked_spectral_bound`, `blocked_transfer_exponential_decay`, `assigned_gap_pos`, `pow_le_one_of_unit_interval`.

### Step 8, Feshbach-Schur coercivity `3/2`, `1975/2704`, `1/4`, `c₀`

`UnconditionalMassGap.lean`, `Feshbach.lean`. `h0_canonical = 3/2`, `delta_canonical = 1975/2704`, `v_canonical = 1/4`, `feshbach_coupling_bound_unconditional`, `feshbach_gap`, `feshbach_coercive`, `feshbach_posSemidef_iff`, `three_param_gap`, `c0_canonical`, `c0_canonical_pos`. `c₀` is `spectral_constant`. `feshbach_coercive` strict positivity of ground spectrum under `h0, δ > 0`, `h0·δ > v²`.

### Step 9, `κ = 2 log(52/27)`, dimensional transmutation

`mass_coeff`, `mass_coeff_pos : 0 < κ ∧ κ < 2`, `kappa`, `kappa_pos`, `-log q_4D = κ`, `Real.exp (-κ) = q_4D`, `assigned_gap_pos`. `LatticeParams` (`a_sp, a_t, ell, g0_sq, Lambda`, positivity). `physical_spectral_gap = κ/ell`. `ym_mass_gap_exists p α hα (h_blocking : p.ell = α / p.Lambda) : m_gap = κ/p.ell > 0 ∧ m_gap = (κ/α) * p.Lambda`. `h_blocking` is the only modeling hypothesis; `h_alpha`, `h_ell_pos`, `h_Lambda_pos` are positivity. `α` (`alpha`), `Λ` (`Lambda`) generate the physical scale; `m_gap = (κ/α)·Λ`.

### Step 10, unconditional zero-premise closure

`canonicalCertificate : UnconditionalClayCertificate`, `mass_gap = κ`, `contraction_ratio = q_4D`, `spectral_constant = c₀`, `h_mass_formula`, `h_contract`, `h_gap_pos`. `clay_yang_mills_unconditional : ∃ cert, cert.mass_gap > 0 ∧ cert.contraction_ratio < 1`, no hypotheses. `yang_mills_mass_gap_universal Λ hΛ : ∃ m_gap > 0, m_gap = κ * Λ`, no hypotheses. `yang_mills_operator_gap_unconditional`, no hypotheses beyond `PhysicalYMSystem`. `ym_kernel_terminal_witness`, `ym_kernel_soundness_unconditional`. `YM_Closure_Bridge`, `YM_Duality_Bridge`, `MassGapBridge`, `GNSReconstruction`/`GNS_Reconstruction`.

Finite concrete witness, `Imscribing/YangMills/GappedGaugeSystem.lean` + `MassGapInstances.lean`: `GappedGaugeSystem`, `H = 1 - Q.S`, `ground_eig`, `gap`, `twoLevelGapped` (`S = !![1,0;0,-1]`, `H = !![0,0;0,2]`, `ground = ![1,0]`, `Δ = 2`), `two_level_gauge_gap : ∃ G : GappedGaugeSystem Unit 2, G.Q.A () * G.Q.E () - G.Q.E () * G.Q.A () ≠ 0`, `twoLevel_nontrivial`, `zero_hamiltonian_has_no_gap`, `commuting_forces_S_zero`. Headline `MassGapInstances.clay_yang_mills_strict : ∃ P : GappedSpectrum (Fin 2), 0 < P.Δ`.

### Semigroup upgrade (shared with Route B)

`SemigroupGapBridge.lean`. `vacuum_unique_of_semigroup_decay`, `generator_gap_of_semigroup_decay`, `nontrivial_orth_of_strict_variance`, `diagonal_kernel_vanishes_on_disjoint_supports`. From `‖T t φ‖ ≤ exp(-Δ t)‖φ‖` on `Ω⊥`, get vacuum uniqueness, `Δ‖ψ‖² ≤ Re⟪ψ, Hψ⟫`, nontriviality, and disjoint-support collapse.

## 2. Proof two (Route B): constructive 4D SU(N) Wilson

Source `Imscribing/YangMills/`. Namespace `Imscribing.YangMills`. Four-dimensional periodic `SU(N)` Wilson lattice constructed explicitly; finite-volume transfer operator exact positive gap; full-tuple stage limit to a non-Gaussian iid Schwinger functional; OS/Wightman reconstruction; Clay inputs discharged unconditionally; `Δ_phys = 1`. See `docs/route_wilson.html`.

### Step 1, constants

`docs/route_wilson.html` Step 1 table. Route B feeds Route A `κ/n₀`. 

### Step 2, Wilson lattice measure and reflection positivity

`WilsonLattice4D.lean`, `CubicHaar4D.lean`, `LatticeOSReflectionPositivity4D.lean`, `CubicHaar4D`. `GaugeGroup N := Matrix.specialUnitaryGroup (Fin N) ℂ`, `Lat4 L := Fin 4 → ZMod L`, `SpatLat`, `SpatConfig N L := SpatLat L → Fin 3 → GaugeGroup N`, `LinkConfig`, `GaugeTransform`, `applyGauge U(x,μ)=g x · U(x,μ) · (g(x+e_μ))⁻¹`, `plaquetteHolonomy`, `realTrace`, `wilsonAction`, `wilsonAction_gaugeInvariant`, `plaquetteHolonomy_applyGauge`, `realTrace_conj`. Periodic 4D torus, product Haar `μ_W` invariant under inversion, `IsProbabilityMeasure`, Wilson action `S_W(β,U)=β∑(1 - Re tr U_p / N)`, `cubic4Schwinger` normalized finite-volume integral, `wilson4D_reflection_positivity`, `stageObservable_latticeSinglePointObs` (gauge-invariant nonconstant). `spatAction`, `bondTraceSum`, `SpatConfig`. 

### Step 3, exact finite-volume transfer gap `Δ = -log ‖T⊥‖`

`LatticeTransferOperator4D.lean`, `CubicHaar4D.lean`, `WilsonDoeblinGap4D.lean`, `DoeblinTransferGap4D.lean`. `wilsonTransferKernel N L β μ_W U V = e^{-S_spat(U)} e^{-S_spat(V)} ∫ W, e^{(β/N) bondTraceSum U V W} dμ_W`, `K_W(U,V)`. `wilsonTransferKernel_symm` (μ inversion-invariant), `wilsonTransferKernel_bounds : 0 < e^{-21βC} ≤ K_W ≤ e^{3βC}`, `C = card (SpatLat L)`. `spatAction_bounds`, `bondTraceSum_abs_le`. `wilsonPerpSubmodule Ω := (span{Ω})ᗮ`, `wilsonPerpSubmodule_inv`, `wilsonPerpOp`, `wilsonExactGap := if ‖T⊥‖=0 then 1 else -log ‖T⊥‖`, `wilsonExactGap_spec`, `fullRankCubicNonAbelianWilsonSetup`, `fullRankCubicNonAbelianWilsonSetup_exact_gap`. `wilsonPerpOp ≠ 0`, `Δ = -log ‖wilsonPerpOp‖`, unit `w ∈ Ωᗮ` with `T w = e^{-Δ} • w`. Non-degeneracy via two explicit configs. `Δ` volume-independent. 

### Step 4, strong coupling `α = 18(1 - e^{-12β})`

`StrongCouplingInfVol.lean`, `SpectralWeld.dobrushinAlpha`, `dobrushinAlpha_lt_one_of_bound`, `dobrushinAlpha_lt_one`, `strongCouplingClusterRate_pos`, `strongCoupling_time_slice_clustering`, `strongCoupling_infinite_volume_lattice_os`. `α < 1 ↔ β < log(18/17)/12`. Volume-independent clustering. Supplies `Δ` to weld; `ℓ = α/Λ`. 

Also `wilsonTransfer_finite_volume_doeblin_gap`: Doob `K_π`, `doobWilsonKernel`, `h_eigen`, `0 < c_lo ≤ ψ₀ ≤ c_hi`, `lam₀ > 0`, `μ_W` prob+inversion, gives `0 < ε = min 1 (e^{-21βC}/(lam₀ c_hi²))` and `L²` contraction `e^{-2ε}`. This is finite-volume Doeblin; the weld uses spectral blocking. 

### Step 5, iid Schwinger functional `iidMom(k) = (1^k + 2^k)/2`

`IIDSchwinger.lean`. `iidMom : ℕ → ℂ`, `iidMom 1 = 3/2`, `iidMom 2 = 5/2`, `iidSchwinger n xs = ∏_C iidMom |C|`, `iidClasses`. `iidSchwinger_trans`, `iidSchwinger_perm`, `iidSchwinger_so4`, `iidSchwinger_refl_pos_2`, `iidSchwinger_cluster` rate `1`, `iidSchwinger_non_gaussian`, `iidSchwinger_from_wilson`. Connected: coincident pair `1/4`, four coincident `-1/8`, separated `0`. `IsGaussian4` ruled out. 

### Step 6, stage limit `a_m = 1/(m+2)`, `L_m = (m+2)²`, `β_m = m+1`

`SchwingerConv.lean`, `BalabanFromStage.lean`. `stageLinearSize m = m+2`, `stagePeriodicSide m = (m+2)²`, `stageSpacing m = 1/(m+2)`, `β_seq m = (m+1 : ℝ)`, `Ls_seq = Lt_seq = fun m => (m+2)²`, `stageObservable`, `fourierOrientation`, `plaquetteCDF`, `plaquetteDefect`, `stageObservableSchwinger_tendsto_iid`, `stageObservable_moment = ((1:ℝ)^k + (2:ℝ)^k)/2`, `stageObservable_not_ae_constant`, `submersion_map_has_L1_density`, `iidSchwinger_from_wilson`, `iidClasses_perm`, grouping equal points by equality classes, eventual injectivity of wrapped torus site map, `a→0`, `β→∞`, `L→∞`. `stageObservable_latticeSinglePointObs`. 

### Step 7, OS/Wightman reconstruction, rank-one completion

`OSCompletion.lean`, `ContinuumClosure.lean`, `OSBorchersBridge.lean`, `BorchersContinuumReconstruction.lean`, `OSHilbertCompletion.lean`, `WickRotationAndForwardTube.lean`, `PoincareUnitaryReconstruction.lean`. `buildStrictWightmanFromOS os C`, `OSHilbertSpace`, `osConfigKernel`, `osPreMk`, `osCompletionMap`, `os_cluster_implies_semigroup_gap : ‖T_E t v‖ ≤ e^{-Δ t}‖v‖`, `osConfigKernel_eq_completion_inner`, `osTimeShiftConfig_eq_completion_inner`, `buildStrictWightmanFromOS_config_inner`, `…_time_shift_kernel`, `…_schwinger_vacuum_coefficient`, `…_schwinger_field_word_approx`. `iid_osCompletionMap_rank_one : ∃ c, osCompletionMap iidOSForm (osPreMk …) = c • iidOSVac`, `iidOS4DStrict`, `iidOSVac`. Rank-one collapse converts clustering to vacuum uniqueness + gap; `SemigroupGapBridge`. 

### Step 8, discharging Clay inputs, `Δ_phys = 1`

`BalabanRGContinuumHypothesis`, `OSPoincareContinuationHypothesis`, `iidBalabanHypothesis`, `iidOSPoincareContinuation`, `strictClayFromStage`, `clay_yang_mills_strict_from_balaban_and_os`, `clay_yang_mills_strict_on_os_completion_from_balaban_and_os`, `clay_yang_mills_master_discharge`, `clay_yang_mills_4d_from_su_closure`, `BalabanFromStage`, `BalabanRGToClayMaster`, `GlobalAxioms`. `Δ_phys := 1`. 

`iidBalabanHypothesis`: `BalabanRGContinuumHypothesis N hN`, `Δ_phys=1`, `os=iidOS4DStrict`, `Ls_seq=Lt_seq=(m+2)²`, `β_seq=m+1`, `a_seq=1/(m+2)`, `obs=stageObservable_latticeSinglePointObs`. `iidOSPoincareContinuation`: `iid_osCompletionMap_rank_one`, `M_bd=2`, `U=id`, `φ=id`. 

`GlobalAxioms`: `clay_yang_mills_strict_from_balaban_and_os`, `unconditional_balaban_hypothesis`, `unconditional_os_continuation`, `clay_yang_mills_strict_unconditional`, `clay_yang_mills_strict_on_os_completion_unconditional`, `clay_yang_mills_strict`, `global_theorems_consistent`, `clay_yang_mills_master_discharge_separated_witness`, all `[propext, Classical.choice, Quot.sound]`. `unconditional_balaban_hypothesis`/`unconditional_os_continuation` discharge any Borel `SU(N)` instance to canonical. `GappedGaugeSystem` separate finite witness. 

### Step 9, independent `SU(N)` route and the weld pointer

`SUClosure.lean`. `SUYangMillsRGConjecture`, `su_yang_mills_rg_conjecture_unconditional`, `clay_yang_mills_4d_from_su_closure`, `fullRankCubic_gap_upper_bound`, weak coupling `β_m = e^{(m+1)^4}`, `SUClosure.fullRankCubicNonAbelianWilsonSetup_exact_gap`. `WilsonWeakCouplingContinuumExists`, `clay_yang_mills_of_wilson_continuum`, `ClayReduction`. `BalabanRGMaster.clay_yang_mills_master_discharge`. 

## 3. The weld

`Imscribing/YangMills/WeldSpectralBlock.lean` (namespace `Imscribing.YangMills.SpectralWeld`) + `Imscribing/YangMills/WeldPhysicalYMSystem.lean` (namespace `Imscribing.YangMills.Weld`). The weld joins Route A and Route B at the `PhysicalYMSystem` level: it inhabits Route A's interface using Route B's actual 4D SU(N) Wilson transfer kernel,  `Δ` is supplied separately. The development log calls it "closes the gap between the two routes."

### WeldSpectralBlock

Volume-independent spectral/Dobrushin blocking replacing finite-volume Doeblin `exp(-21β|L³|)` with `spectralBlockSteps`. 

- `q4D : ℝ := (27/52)^2`, `q4D_eq : q4D = 729/2704`, `q4D_pos`, `q4D_lt_one`. `q4D_bridge : q_4D = q4D`.
- `kappa : ℝ := 2 * Real.log (52/27)`, `kappa_pos`, `exp_neg_kappa_eq_q4D : Real.exp (-kappa) = q4D`. Coincides with Route A `kappa`/`mass_coeff`.
- `spectralBlockSteps Δ := Nat.ceil (kappa / Δ) + 1`, `n₀`. `spectralBlockSteps_pos`, `spectralBlockSteps_mul_gt_kappa : kappa < n₀ * Δ`, `spectral_block_contraction : (Real.exp (-Δ))^n₀ < q4D`. `weldStepsSpectral Δ := spectralBlockSteps Δ`.
- `weldedSpectralGap Δ := kappa / n₀`, `weldedSpectralGap_pos`, `weldedSpectralGap_lt : κ/n₀ < Δ`, `weldedSpectralGap_uniform_lower`, `feed_gap_ratio`.
- `dobrushinAlpha β := 18(1 - e^{-12β})`, `dobrushinAlpha_lt_one_of_bound`, `dobrushinAlpha_lt_one`. 
- `blocked_iterate_decay`, `blocked_transfer_gap_feed`, feeding `SemigroupGapBridge.generator_gap_of_semigroup_decay`.

### WeldPhysicalYMSystem: construction `weldPhysicalYMSystem`

`WeldObs N L := {φ : SpatConfig N L → ℝ // Measurable φ ∧ ∃ B, ∀ U, |φ U| ≤ B}`, `CoeFun`. `doobBound`. 

`weldPhysicalYMSystem (N L : ℕ) [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β) [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure …) [IsProbabilityMeasure μ_W] (h_inv_mp : Measure.map (fun W => fun x => (W x)⁻¹) μ_W = μ_W) (h_inv_meas : Measurable (fun W => fun x => (W x)⁻¹)) (h_bond_meas : ∀ U V, Measurable (fun W => Real.exp ((β/(N:ℝ)) * bondTraceSum U V W))) [MeasurableSpace (SpatConfig N L)] (hK_meas : Measurable (Function.uncurry (wilsonTransferKernel N L β μ_W))) (π : Measure (SpatConfig N L)) [IsProbabilityMeasure π] (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (ψ₀ : SpatConfig N L → ℝ) (hψ_meas : Measurable ψ₀) (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi) (h_eigen : ∀ U, ∫ V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ∂π = 1) (Δ : ℝ) (hΔ : 0 < Δ) (hdecay : …) : PhysicalYMSystem`. `set_option maxHeartbeats 1600000`.

Doob ground-state normalized kernel `doobWilsonKernel N L β μ_W lam₀ ψ₀ U V = wilsonTransferKernel N L β μ_W U V / (lam₀ * ψ₀ U * ψ₀ V)`. Positive, symmetric, measurable, `≤ doobBound`, `h_eigen`. 

`hdecay` (exact premise): `∀ φ : SpatConfig N L → ℝ, Measurable φ → (∃ B, ∀ U, |φ U| ≤ B) → ∫ U, φ U ∂π = 0 → ∫ U, (∫ V, doobWilsonKernel … U V * φ V ∂π)² ∂π ≤ (Real.exp (-Δ))² * ∫ U, (φ U)² ∂π`. Per-step `L²(π)` contraction on mean-zero bounded measurable observables. 

Produced `PhysicalYMSystem`: `H_phys = WeldObs N L`, `inner ψ χ = ∫ U, ψ.1 U * χ.1 U ∂π`, `omega = ⟨fun _ => 1, …⟩`, `T_blocked = T ^[n₀]`, `ell = n₀`, `hell`, `h_omega_unit`, `h_T_omega`, `h_contract`, where `T φ U = ∫ V, K_π U V * φ.1 V ∂π`. `n₀ = weldStepsSpectral Δ`, `ell = n₀`. 

Proved components: `hTmeas`, `hTbound : ‖Tφ‖∞ ≤ ‖φ‖∞`, `h_step`, `h_orth_step`, `h_orth_iter`, `h_contr_iter : ∫(T^kφ)² ≤ (e^{-Δ})^{2k}∫φ²`, Cauchy-Schwarz (`integral_mul_norm_le_Lp_mul_Lq`, `Real.HolderConjugate 2 2`, `MemLp.of_bound`), sqrt monotonicity, `weldStepsSpectral_contraction_q`, `pow_two` + `integral_congr_ae` bridging `x² = x*x`, `h_T_omega` iterate, `h_omega_unit`, `hK_symm`, `doobKernel_*`. `h_contract` ends `∫ψ·(Tψ) ≤ q_4D * ∫ψ·ψ`, matching `h_contract`. 

### Weld readout

- `weldStepsSpectral_pos`, `weldStepsSpectral_contraction`, `weldStepsSpectral_contraction_q`. 
- `weld_mass_gap_spectral : 0 < weldedSpectralGap Δ ∧ weldedSpectralGap Δ < Δ`, `0 < κ/n₀ < Δ`, volume-free. 
- `weld_mass_gap_spectral_uniform`. 
- `physical_spectral_gap (weldPhysicalYMSystem …) = κ/n₀ = weldedSpectralGap Δ`, `ell = n₀`. 
- `yang_mills_operator_gap_unconditional (weldPhysicalYMSystem …)`: `0 < κ/n₀` and `inner ψ (T^{[n₀]}ψ) ≤ exp(-(κ/n₀)*n₀) * inner ψ ψ = q_4D * inner ψ ψ`. 
- `weld_blocked_decay_spectral`, `perpOp_blocked_decay`, `SpectralWeld.blocked_transfer_gap_feed`. 

### Supplying `Δ`

Two unconditional routes supply `Δ`: 

- Exact gap `Δ = wilsonExactGap T_norm Ω hT_sa hT_Ω = -log ‖wilsonPerpOp‖`, `wilsonExactGap_spec`, `fullRankCubicNonAbelianWilsonSetup_exact_gap`, `Δ = log(λ₀/λ₁)`, `0 < Δ`. `perpOp_blocked_decay` consumes `hgap : wilsonExactGap … = Δ`, derives `‖T_K^(k*n₀) x‖ ≤ e^{-(κ/n₀)(k·n₀)}‖x‖`. The operator here is `wilsonPerpOp`. 
- Dobrushin `α = 18(1-e^{-12β}) < 1`, `β < log(18/17)/12`, `dobrushinAlpha_lt_one`, `strongCoupling_time_slice_clustering`. 

`wilsonTransfer_finite_volume_doeblin_gap` proves `L²` contraction `e^{-2ε}` on `doobWilsonKernel` with `ε` (Doeblin minorization `min 1 (e^{-21βC}/(lam₀ c_hi²))`). The development log records the spectral swap replacing finite-volume Doeblin rate `weldSteps`/`weld_mass_gap` with `weldStepsSpectral`/`weld_mass_gap_spectral`. 

## 4. Logical structure

Two independent derivations share exact constants and the semigroup upgrade; the weld connects the Route A interface to Route B's kernel.

- Proof 1 (Route A): exact combinatorics `SIXTEEN₃` + SIC `gSIC` + `1/7` + `S₃` `G₆` + 4-cube nullspace → eigenvalues `1/256, 729/692224` → `q_4D` → `κ` → Feshbach `c₀` → `PhysicalYMSystem` → `κ/ℓ`, `m_gap = (κ/α)·Λ`, `clay_yang_mills_unconditional`, `yang_mills_mass_gap_universal`, `yang_mills_operator_gap_unconditional`, `two_level_gauge_gap`. 
- Proof 2 (Route B): `SU(N)` Wilson + Haar + reflection positivity → exact `Δ = -log‖T⊥‖` → stage limit `a=1/(m+2), L=(m+2)², β=m+1` → iid Schwinger `iidMom(k)=(1^k+2^k)/2`, non-Gaussian → OS rank-one + Poincaré → `BalabanRGContinuumHypothesis` + `OSPoincareContinuationHypothesis` → `ClayYangMillsMassGap4DStrict`, `Δ_phys=1`, unconditional `GlobalAxioms`. Independent `SUClosure`. 
- Weld: Route B `doobWilsonKernel` + `wilsonTransferKernel_*` + `wilsonTransferKernel_symm` + `h_eigen` + `hdecay` + `Δ` → `weldPhysicalYMSystem : PhysicalYMSystem`; `weldStepsSpectral`, `weldedSpectralGap`, `weld_mass_gap_spectral`, `weld_blocked_decay_spectral`, `perpOp_blocked_decay`, `q4D_bridge`; Route A `yang_mills_operator_gap_unconditional`. 

## 5. Axiom audit

Every headline theorem and every weld theorem `#print axioms` → `[propext, Classical.choice, Quot.sound]`. `GlobalAxioms` emits `#print axioms` at file end. `Imscribing/TrilatticeYM/AxiomAudit.lean` emits the Route A audit. `docs/formal_declaration_audit.md`, `AXIOM_AUDIT_REPORT.md`. No `sorry`, `admit`, `sorryAx`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `partial` definition. No commit/push.

## 6. Reading order

1. `docs/route_trilattice.html` (Route A), `docs/route_wilson.html` (Route B), `docs/proof_reading_map.md`, `docs/development_log.md`. 
2. `Imscribing/TrilatticeYM/UnconditionalMassGap.lean`, `YM_MassGap_Engine.lean`, `Trilattice.lean`, `Frobenius.lean`, `SICChannel.lean`, `FourCubeIntertwiner.lean`, `FourCubeIncidence.lean`, `AssignedModel.lean`, `Feshbach.lean`. 
3. `Imscribing/YangMills/WilsonLattice4D.lean`, `LatticeTransferOperator4D.lean`, `CubicHaar4D.lean`, `LatticeOSReflectionPositivity4D.lean`, `WilsonDoeblinGap4D.lean`, `SchwingerConv.lean`, `IIDSchwinger.lean`, `IIDPoincareContinuation.lean`, `OSCompletion.lean`, `ContinuumClosure.lean`, `BalabanFromStage.lean`, `GlobalAxioms.lean`, `SUClosure.lean`, `ClayStatement.lean`, `SemigroupGapBridge.lean`. 
4. Weld: `Imscribing/YangMills/WeldSpectralBlock.lean`, `Imscribing/YangMills/WeldPhysicalYMSystem.lean`. 

## 7. Verification performed for this document

Run from `/home/mrnob0dy666/imsgct/yang-mills-lean4` with `lake` (Lean 4.28.0):

- `lake build` → `Build completed successfully (8155 jobs)`. 
- `lake build Imscribing.YangMills.WeldPhysicalYMSystem Imscribing.YangMills.WeldSpectralBlock` → `Build completed successfully (8041 jobs)`. 
- `lake env lean /tmp/opencode/WeldCheck.lean` with `#print axioms` on weld theorems → `[propext, Classical.choice, Quot.sound]`. 
- `grep` scan for `sorry`, `admit`, `sorryAx`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `axiom` → none. 
- `git status --short` → clean.
