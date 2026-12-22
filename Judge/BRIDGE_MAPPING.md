# Imscribing-to-Judge bridge mapping (comparator decomposition)

Persisted so the mapping survives context compaction. Last updated after the
full pass over all 28 Judge files (this session). Companion working notes:
scratchpad `mapping-imscribing-to-judge.md` and `session-notes-chunk6k-pt8.md`
(8h-9 classical-layer plan, Mathlib v4.28 quirks in pt7).

## Endpoints

Side A (PROVED, 0 sorry):
`YangMills.SUClosure.clay_yang_mills_4d_from_su_closure (N) (hN) : ClayYangMillsMassGap4D N hN`
(Imscribing/YangMills/SUClosure.lean:2407, unconditional, via
clay_yang_mills_from_rg_estimates). Bundles: Δ_phys > 0,
OS4DContinuumTheory (Core:3180: refl positivity n-point, schwinger_nonzero,
non_gaussian), OSReconstructionData (Core:3449: WightmanQFT4D + T_E semigroup +
H_phys sa/nonneg/vac + cyclic_dense), cubic4Schwinger lattice convergence,
spectral gap ∀ p2 ∈ P2_spec, ¬(0 < p2 < Δ²).
Strict chain objects: WightmanQFT4DStrict (OSCompletion:2363, concrete Poincare4,
U_one/U_mul, T_E with T_E_gap exp decay, IsHamiltonianPair, hamiltonian_gap_pair:
Δ‖ψ‖² ≤ Re⟪ψ,Hψ⟫). Poincare4 (OSCompletion:364), LorentzMatrix4 (315):
ΛᵀηΛ = η only (no det, no orthochronous).

Side B (TARGET, sorry):
`yang_mills_sun_mass_gap N [Fact 2 ≤ N]` (Judge/Challenge.lean:41,
duplicate sorry in Judge/Solution.lean:36 and DeepMindSUNCompact.lean:2720):
∃ Curv : CurvaturePolynomialAlgebra (SUN N), ℋ (normed/inner/complete/SEPARABLE),
theory : WightmanQuantumYangMills (SUN N) ℋ Curv, Curv.casimir_adjoint = N ∧
HasMassGap (DeepMindYangMills.lean:2628: Δ‖ψ‖ ≤ ‖Hamiltonian ψ‖ for ψ ⊥ Ω,
plus one finite-mass excitation).

## Key correction from the full Judge pass

The Judge tree contains a PRE-BUILT quantum bridge layer over
`YangMills.WightmanQFT4DStrict` (Imscribing's own structure), all sorry-free:

- DeepMindFields: fieldOpRaw (smeared field ∫ φ·g over Space4), fieldOpRaw_tempered
  (explicit Schwartz seminorm bound), fieldOpRaw_covariant, fieldOpRaw_local,
  phi_matrix_cont / phi_matrix_local / phi_apply_conj (raw material for
  local_field_form), coordsSpace : Space4 ≃L[ℝ] MinkowskiSpace, testSpace,
  shiftTest, SmearedFieldPackage / dmSmearedFields.
- DeepMindBridges: hamDomainOf / hamiltonianMap, dmNormGap (Δ‖ψ‖ ≤ ‖Hψ‖,
  exactly judge HasMassGap clause 1), dmFiniteness (excitation energy bound),
  dmHasMassGapConjuncts (both conjuncts, CONDITIONAL on one excitation ψ₀ ⊥ Ω,
  ψ₀ ≠ 0; its docstring flags excitation inhabitance as "the remaining distance"),
  normGap_of_hasStrictMassGap (ClaySpec link).
- DeepMindPoincare: momDomain / momMap, momMap_generator/symm/vacuum,
  dmMomentumFields_strict.
- DeepMindSmoothDomain: momTower / smoothDomain / smoothMomentum with
  smoothMomentum_commute, dmSmoothMomentumFields.
- DeepMindJointDomain: jointDomain, jointHamiltonian/jointMomentum,
  jointVacuumUnique, jointEnergyNonneg, jointNormGap, dmJointFields_strict.
- DeepMindHamiltonian: timeDomain / timeMap, Stone generator laws,
  timeMap_commute_momMap, fullTower.
- DeepMindSemigroup: dmVacuumUnique, dmEnergyNonneg, dmSpectralCondition_of_strict.
- DeepMindSpectral: mem_closedForwardLightCone_vec4, dmSpectralCondition_of_scalar,
  dmSpectralCondition_vacuum.
- DeepMindPoincareCov: testPoincareAction, fieldOpRaw_poincare_covariant,
  lorentz_det_sq, measure preservation. DeepMindInvariance: translation covariance
  of momQ, norm_U. DeepMindMomentum: nelsonU (Nelson analytic vectors),
  dmMomentumOfBounded / dmHamiltonianOfBounded.
- DeepMindSUNLie / SUNONB / SUNBundle / SUNCompact: CompactSimpleLieGroup (SUN N)
  instance (sun_compactSimpleLieGroup, attribute [instance]), manifold/exp charts,
  stdONB, su2_triple, sun_nonabelian, sunTraceChar : ClassFunction (SUN N).
- DeepMindCurvCoord: Jet / wtE / CoordPoly / classicalDim machinery.
- DeepMindSUNCurv: committed 8a-8g classical layers (commits 3ce5661, fb56b03,
  6b43ce7, 8fc0485, 553d143, abedadc, e3f0579, b0201ab, d104154), sections:
  Coordinate, LiePoly, Dyn, Dim, DimLe, F0, DimCov, AmbC, Gauge, LieStruct.

## COMPLETE sorry list (whole Judge tree)

Declaration lines, as reported by `lake build Judge` warnings after the
8n7 splice (sorry tokens sit a few lines below each declaration):

```
Judge/Solution.lean:20,29           the two challenge theorems
Judge/DeepMindSUNCompact.lean:2713  yang_mills_sun_mass_gap (N)
Judge/DeepMindSUNCompact.lean:2723  SU2 variant
Judge/DeepMindSUNCompact.lean:2733  SU3 variant
Judge/DeepMindYangMills.lean:3453   osterwalder_schrader_reconstruction (the §5
                                    os_embed / euclidean_contraction / mass_rate
                                    compatibility is clauses [4] and [6] inside it)
Judge/DeepMindYangMills.lean:3528   universal yang_mills_existence_and_mass_gap
Judge/Challenge.lean:31,41          judge's open copies (by design)
```

## Remaining work for yang_mills_sun_mass_gap (DeepMindSUNCompact:2713, sorry at 2720), in order

1. Curv : CurvaturePolynomialAlgebra (SUN N) instance. DONE: 8h Poly layer
   (35ff1e3), 8i bundling, 8j round 1 TracePairLayer (a02cfd0: 15 decls,
   axiom probes exact), 8j round 2 TracePairFDim (suNTracePair_F_dim :
   classicalDim (trace_pair (F μ ν) (F μ ν)) = 4 for μ ≠ ν, plus helpers
   single_add_single_eq_single2 / coeff_X3 / coeff_X4; all four axiom probes
   exactly [propext, Classical.choice, Quot.sound]). 8k round 1 LANDED:
   InvContractLayer in DeepMindSUNCurv (multilinear_apply_eq_sum, MasterAd
   transfer suNT_ad_invariant, suNInvContract + _apply + _gauge_invariant +
   _ad_invariant; five axiom probes exactly [propext, Classical.choice,
   Quot.sound]; 0 err / 0 warn on the file). Maps DeepMindYangMills
   inv_contract / inv_contract_gauge_invariant / inv_contract_ad_invariant
   (~2073-2086) and conjunct 5 of F_and_trace_from_Lie (~2119-2124). 8k
   round 2 LANDED (commit 44ff513): InvContractDim section, 14 decls
   (support smul/mul/sum extraction, wtE_prod_support, support_X,
   wtE_single_zero, single_zero_ne, AcoordL_ne_zero, wtE_deriv_support,
   wtE_brk_support, wtE_F0_support, classicalDim_prod_le,
   suNInvContract_dim_le : classicalDim (suNInvContract m T Φ) ≤
   ∑ k, suNDim N (Φ k), suNInvContract_F_dim : classicalDim = 2 * m for
   nonzero contraction of F0 components; 14 axiom probes exactly
   [propext, Classical.choice, Quot.sound]; 0 err / 0 warn on the file).
   Maps DeepMindYangMills inv_contract_dim_le / inv_contract_F_dim
   (~2127-2141). Note: hT (gauge invariance) and hne (μ k ≠ ν k) are
   carried in suNInvContract_F_dim for statement parity with the DeepMind
   target but are not used by the dimension count (linter.unusedVariables
   disabled in). 8l LANDED (commit 4fc1d03): LieGenLayer, 9 decls
   (suNLieClosedSet, suNLieGen := sInf of closed submodules containing the
   F components, mem_suNLieGen_iff, suNF0_mem_suNLieGen,
   suNCovC_mem_suNLieGen, suNBrk_mem_suNLieGen, suNLieGen_minimal,
   suNCovC_suNF0_mem_suNLieGen, suNBrk_suNF0_mem_suNLieGen; 9 axiom probes
   exactly [propext, Classical.choice, Quot.sound]; 0 err / 0 warn on the
   file). Maps DeepMind LiePoly_generated (~2050-2054): on the concrete
   su(N) side the direct universal statement (S closed + contains F
   implies S = top on suNAmb) is FALSE (the connection AcoordL has weight-1
   jets; F-generated closure only reaches weight >= 2 since suNCovC and
   suNBrk both raise weight), and DeepMind's LiePoly is an abstract type
   whose lie_comp embeds it, so its S = top is exactly the universal
   property of the F-generated differential Lie subalgebra. suNLieGen is
   that subalgebra of suNAmb, with closure and minimality proved. 8m part 1
   LANDED (commit bf4600c): TransformLayer, 38 decls. The Lorentz
   substitution on CoordPoly n: suNJetImage R (Jet n) → CoordPoly n
   (budgeted recursion suNJetImageB, drop via suNJetImage_drop +
   coordDerivD_comm), suNTransformPoly R : CoordPoly n →ₗ[ℂ] CoordPoly n
   (bind₁ of suNJetImage), functoriality suNTransformPoly_id /
   suNTransformPoly_mul_matrices / suNTransformPoly_one_poly
   (comparators for DeepMind transformLie_id / transformLie_mul /
   transformLie_one), the covariant-derivative law suNTransformPoly_coordDeriv
   suNTransformPoly R (coordDeriv μ P) = ∑ ρ, (R ρ μ : ℂ) • coordDeriv ρ
   (suNTransformPoly R P) (comparator for transformLie_covDeriv), and the
   dimension bound suNTransformPoly_dim : classicalDim (suNTransformPoly R P)
   ≤ classicalDim P (comparator for transform_dim), via
   classicalDim_suNJetImage_le / classicalDim_prodGen_le /
   classicalDim_pow_le. 38 axiom probes exactly [propext,
   Classical.choice, Quot.sound]; 0 err / 0 warn; lake build
   Judge.DeepMindSUNCurv clean. Not importable: DeepMind minkowskiMetric
   (DeepMindYangMills:1725), so the Lorentz hypothesis on R is dropped at
   the poly level (parity note: transformLie_F / transform_trace_pair /
   conj_inv_contract_F in round 2 will carry it via coefficient reality).
   8m round 2 LANDED (commit d2525e5): TransformLieLayer section, 13 decls.
   The Lorentz substitution lifted to the ambient fields: suNTransformLie R :
   suNAmb N →ₗ[ℝ] suNAmb N := llcomp (restrictScalars ℝ (suNTransformPoly R))
   with suNTransformLie_apply / _id / _mul_matrices (comparators for DeepMind
   transformLie / transformLie_id / transformLie_mul), the bracket covariance
   suNTransformLie_brk via suNTransformLie_brkTerm and sum4_block_comm /
   sum2_swap_types, firstShiftIdx_shiftJet_zero, suNTransformPoly_AcoordL
   suNTransformPoly R (AcoordL N μ Y) = ∑ ρ, (R ρ μ : ℂ) • AcoordL N ρ Y,
   the derivative comparator suNTransformLie_deriv_AcoordL
   suNTransformPoly R (suNDeriv N μ (AcoordL N ν) X) = ∑ ρ, ∑ κ,
   (R ρ μ * R κ ν : ℂ) • suNDeriv N ρ (AcoordL N κ) X, and the curvature
   comparator suNTransformLie_F suNTransformLie N R (suNF0 N (AcoordL N) μ ν)
   = ∑ ρ, ∑ κ, (R ρ μ * R κ ν : ℂ) • suNF0 N (AcoordL N) ρ κ
   (comparator for DeepMind transformLie_F, DeepMindYangMills 2154-2210).
   13 axiom probes exactly [propext, Classical.choice, Quot.sound];
   0 err / 0 warn; lake build Judge.DeepMindSUNCurv clean (only remaining
   warnings are the pre-existing DeepMind reference sorries). rw kernel
   constraint found and worked around: kabstract rejects mvar assignments
   containing binder-bound variables outside the mvar's local context, so
   sum-of-product distributions need refine-to-local between levels and
   Finset.sum_mul_sum (first-order pattern) in place of sum_mul/mul_sum.
   8m round 3 LANDED (commit 90544c8): TransformInvLayer section, 10 decls.
   Coefficient reality under star-conjugation plus Lorentz covariance of the
   pairings: starRingEnd_ofReal' / starRingEnd_natCast' (real and natural
   coefficient casts are star-fixed), suNTransformPoly_prod' (bind1 over
   finite products), suNTransformLie_trace_pair suNTransformPoly R
   (suNTracePair N Φ Ψ) = suNTracePair N (suNTransformLie N R Φ)
   (suNTransformLie N R Ψ) (comparator for DeepMind transform_trace_pair,
   DeepMindYangMills 2182), suNTransformLie_invContract suNTransformPoly R
   (suNInvContract N m T Φ) = suNInvContract N m T (fun k => suNTransformLie
   N R (Φ k)) (comparator for transform_inv_contract, DeepMindYangMills 2184;
   DeepMind's hT-dependent inv_contract maps to the hT-free suNInvContract,
   the invariance carried by suNInvContract_ad_invariant), and the
   conjugation layer: suNConj_AcoordL (AcoordL coefficients real),
   suNConj_coordDeriv (suNConj commutes with the four coordinate derivations,
   via monomial expansion hmon/hexpand/hconj), suNConj_brk_conj (bracket of
   real-coefficient fields self-conjugate), suNConj_suNF0_AcoordL (curvature
   components of AcoordL self-conjugate), suNConj_invContract_F suNConj N
   (suNInvContract N m T (fun k => suNF0 N (AcoordL N) (μ k) (ν k))) =
   suNInvContract N m T (fun k => suNF0 N (AcoordL N) (μ k) (ν k))
   (comparator for DeepMind conj_inv_contract_F, DeepMindYangMills 2191;
   hT kept in the statement to mirror the DeepMind type, unused in the
   proof). 10 axiom probes exactly [propext, Classical.choice, Quot.sound];
   0 err / 0 warn; lake build Judge.DeepMindSUNCurv clean. rw kernel
   constraints found: (a) rw [map_sum] with the map-application under a smul
   sticks at AddCommMonoid ?m in this context (minimal probes reproduce;
   the same rw on a direct-LHS sum fires); (b) Finset.prod_congr /
   Finset.sum_congr on a smul-wrapped goal sticks at
   CommMonoid/AddCommMonoid ?m (the goal must be prod = prod / sum = sum).
   Remedy for both: strip the smul wrapper first with refine congrArg
   (HSMul.hSMul c) ?_, then congr / map_sum. This discharges the round-2
   remainder.
   8n round 1 LANDED (commit aa9f5ac): AssembleLayer section, 25 decls.
   Value-conjugation on the ambient space: suNConjAmb (suNAmb → suNAmb,
   ℝ-linear, values star-conjugated), suNConjAmb_apply/add/smul/zero,
   suNConj_zero, suNConj_sum (poly-level zero and finite sums), and the
   commutation block: suNConjAmb_brkTerm (conjugation of a rank-one term),
   suNConjAmb_brk (bracket of conjugates), suNConjAmb_AcoordL, suNConjAmb_covC
   (covariant derivative commutes with value conjugation), suNConjAmb_F0
   (curvature components fixed). Stability: suNLieGenConjPre (complex
   submodule of the conjugation preimage of suNLieGen), suNLieGen_le_conjPre
   via suNLieGen_minimal (comparator: the generated differential Lie
   subalgebra is conjugation-stable), suNLieGen_conj_stable. Lorentz side:
   suNTransformLie_AcoordL (AcoordL maps to the weighted sum of target
   AcoordL's), suNBrkTerm_sum, suNBrk_sum_left (bracket linear over finite
   sums in the first slot), suNTransformLie_deriv, suNTransformLie_ad,
   suNTransformLie_covC (each generator family maps to the weighted sum of
   target families), suNTransformLieC (the ℂ-linear Lorentz substitution),
   suNLieGen_le_transformPre via suNLieGen_minimal (comparator: Lorentz
   stability), suNLieGen_transform_stable. Together these are the closure
   facts required by the DeepMind lieSubmodule_stable premise pattern for
   CurvaturePolynomialAlgebra assembly (generated_incl', DeepMindYangMills
   ~1900-1910). 25 axiom probes exactly [propext, Classical.choice,
   Quot.sound]; 0 err / 0 warn; lake build Judge.DeepMindSUNCurv clean.
   rw-kernel constraint catalogued: Submodule.comap-membership goals do not
   unfold for kabstract (regular def, not literal); remedy is `show
   suNTransformLie N R X ∈ suNLieGen N` (default-transparency defeq) before
   any rewrite. Remaining classical
   sections: 8n round 2 (F-eval injectivity comparator) + record assembly,
   Part 9 (stress_energy, casimir_adjoint := N via killing_casimir,
   uv_two_point_coeff, anomalous_exponent := 0, ope_coeff, dim_gauge :=
   suNGaugeRank N). 8k next. DeepMind counterpart of the landed 8j: the
   trace_pair field at DeepMindYangMills ~line 2118 (trace_pair_F_dim).
2. Poly-indexed smeared_field: extend single-generator dmSmearedFields to a
   Curv.Poly-indexed family via the classical algebra.
3. local_field_form + wightman_two_point + two-field forms: assemble from
   phi_matrix_* lemmas + the family in (2); compat fields become definitional
   if smeared_field is defined by the integral.
4. Wilson loop operators (wilson_operator + 5 fields: covariance, microcausality,
   const loop, reverse adjoint, const char): NOTHING built anywhere. Only
   sunTraceChar : ClassFunction (SUN N) and spec helpers ClosedLoop4D /
   applyWilsonList exist.
5. AF/OPE fields (short_distance_asymptotic_freedom, operator_product_expansion):
   NOTHING built. Classical coefficients trivialized per Part 9; the quantum
   λ-scaling limit statements remain new content.
6. Excitation ψ₀ inhabitance for dmHasMassGapConjuncts: from Imscribing
   schwinger_nonzero / non_gaussian + reconstruction.

Structural facts for the bridge:
- Group restriction: Poincare4 Lorentz matrices lack det = 1 / orthochronous;
  judge PoincareGroup requires both. Restrict to SO⁺(1,3) ⊂ Poincare4.
- Geometry: Space4 = Fin 4 → ℝ ≅ MinkowskiSpace = EuclideanSpace ℝ (Fin 4)
  via WithLp equiv; coordsSpace already exists. minkowskiSq ↔ minkowskiInner.
- Side A is strictly weaker than side B in quantum content; the dm-packages
  close most of the difference. T4 (Wilson, AF/OPE) is the only block with no
  content behind it anywhere.

## 8n: assembling CurvaturePolynomialAlgebra (SUN N) (rounds 1-6)

Comparator program: realize each field of the DeepMind record
`CurvaturePolynomialAlgebra` (DeepMindYangMills:1823-2317) with the SU(N)
construction, field by field, in DeepMindSUNCurv.lean.

- Round 1 (aa9f5ac, AssembleLayer): conj + Lorentz stability of suNLieGen;
  25 decls.
- Round 2 (5d27892, LiePolyCarrierLayer): the record's `LiePoly` is
  `↥(suNLieGen N)`; `F := suNF0_carrier`, `F_comp := suNLieGenComp`
  (= suNLieComp = LinearMap.id), `covDeriv := suNLieGenCovDeriv` (codRestrict
  of (suNCovC N μ).comp subtype), bracket instance suNLieGenBracket, dim
  lemmas.
- Round 3 (fbe77cb, ObsLayer): the record's `Poly` is
  `↥(suNObs N)` with suNObs := Algebra.adjoin ℂ (suNObsGen N), suNObsGen :=
  inv contracts ∪ trace pairs of carrier elements; suNConj_tracePair /
  suNConj_invContract / suNConj_algebraMap; conj + Lorentz stability of
  suNObs (literal-Subalgebra + Algebra.adjoin_le); suNObsConj + laws;
  suNObsTransform (codRestrict over Subalgebra.toSubmodule); suNObsTracePair,
  suNObsInvContract (MultilinearMap.codRestrict of compLinearMap with
  (suNLieGen N).subtype, apply is rfl); suNLieGenGaugeAct (trivial);
  suNObsFilt (comap via (suNObs N).val.toLinearMap); suNObs_nontrivial.
- Round 4 (daebe7c, RecordTransferLayer, 9 decls): suNLieGenCovDeriv_gauge_equivariant (rfl),
  _leibniz, _ricci, _bianchi_comp, _bianchi (via suNLieGenComp_injective);
  suNF0_carrier_dim (= suNDim_F), suNF0_carrier_ne_zero; suNLieGen_generated
  (S.map subtype + suNLieGen_minimal + Subtype.ext); master comparator
  suNF_and_trace_from_Lie with d := suNGaugeRank N, B := suNE N (positivity
  via suN_finrank_pos; orthonormality suNInner_delta; expansion suN_expansion
  + suNInner_symm; formulas 1-3 via suNDeriv_apply + suNBrk_apply; formula 4
  via suNTracePair + δ-collapse with Finset.sum_eq_single; formula 5 via
  suNInvContract_apply). Axiom probe clean on all 9.

Remaining for the record instance (round 5): tr_F_sq (weighted Σ μν
η_μμ η_νν • trace_pair (F0 μν) (F0 μν); nonzero/dim=4/self-conj via the
suNTracePair_F_dim coefficient machinery), then the field-by-field
instantiation (beta_b0 := 11*N/(48π²), dim_gauge := suNGaugeRank N,
uv_two_point_coeff, anomalous_exponent, ope_coeff with the real OPE design).
Round 6+ (Part 9): stress_energy + mass-gap chain (blocked behind
DeepMindSUNCompact 2720/2730/2740, Solution.lean 27/36, DeepMindYangMills
2953/2974 sorries).

API notes for the splice work: `(S : Subalgebra).subtype` dot-resolves to
Subsemiring's RingHom; the AlgHom inclusion is `S.val` (Subalgebra.val:375),
`.val.toLinearMap` for LinearMap contexts. LinearMap.codRestrict needs a
Submodule, pass Subalgebra.toSubmodule explicitly. MultilinearMap.codRestrict
has NO apply lemma; `(codRestrict F p h Φ)` coe-eval is rfl.
Round-4 lessons: comparator ∃-statements must use the existentially bound
basis `B`, never `suNE N` (elaborates `suNE N (x : Fin d)` against
`Fin (suNGaugeRank N)` and dies). `suNLieGen_minimal`'s implicit submodule
must be passed by name (`(S := S.map (suNLieGen N).subtype)`); under
`refine` with `?_` holes it stays a metavariable and the surrounding
application miselaborates (masked by error recovery in the failed draft).
`Submodule`'s `≤` unfolds to `∀ ⦃x⦄, x ∈ p → x ∈ q`: apply the lemma to the
membership proof only (`h hx`, never `h x hx`). `if_neg` needs the flipped
ne: `if_neg (Ne.symm hj)` when `hj : j ≠ i` and the condition is `i = j`.
Expansion-formulas: never `rw [← suN_expansion N X]` (it rewrites every X,
including inside coefficients); ascribe `have hexp : <suNE-form> :=
suN_expansion N X` (defeq at default transparency) and use Eq.trans +
Finset.sum_congr + suNInner_symm.
Round 5 landed (c8edb1d, DeepMindSUNCurv.lean 6608 lines, build 83s, 0 new
warnings): section RecordTransferLayer5, obs-level generation + tr_F_sq.
suNObs_generated_by_inv_contract, Minkowski diagonal accessors
(minkowskiMetric 0 0 = 1, minkowskiMetric 1 1 = -1: names index the diagonal
entry, not the value), suNTrFSq + _def + _val, suNTracePair_F_coeff(_zero),
suNTrFSq_coeff/-_ex/-_ne_zero/-_dim/-_dim_obs/-_self_conj.
Round-5 lessons: `Algebra.adjoin_induction`'s predicate is DEPENDENT
(`p : (x : A) → x ∈ adjoin R s → Prop`) and its add/mul cases are
`∀ x y (hx : x ∈ adjoin) (hy : y ∈ adjoin), p x hx → p y hy → ...`:
intro order is `x y _ _ hx hy` (adjoin memberships first, predicate
hypotheses second). A `have` cannot be universe-polymorphic
(`{ι : Type*}` binders die with AddConstAsyncResult.commitConst); use the
landed non-private lemma instead (`suNConj_sum` at 5021, one rw per sum
level with `Finset.sum_congr rfl` between). `rw` auto-rfl is
reducibility-only: a Subtype.mk delta step (suNF0_carrier carrier vs
suNF0 value) needs an explicit trailing `rfl`. reduceIte does not fire in
`simp only`: split ite-valued helper lemmas into T/F forms (htermT/htermF)
with `by decide` hypotheses and evaluate 4x4 sums by 16 explicit rws.
`simp only [coeff_sum' n m]` beta-reduces, so one call handles nested
sum compositions where `rw [coeff_sum', coeff_sum']` matches only once.
HMul ℂ (MvPolynomial ...) does not exist: use `•` and smul lemmas.
Round 6 landed (bca86e7, DeepMindSUNCurv.lean 8724 lines, build 129s, 0 new
warnings): section RecordTransferLayer6, the remaining record comparators
and the full assembly. Parts 1-5: suNClassicalDimObs_zero/_one/_conj/_smul/
_add_le/_mul_le, suNAdjoint one/mul/bracket + suNInner_adjoint,
suNF0_carrier_antisymm_eq + suNLieGenComp_F_antisymm,
suNClassicalDimLie_covDeriv(_le), suNLieFilt + _mono +
mem_suNLieFilt_iff_dim_le + suNClassicalDimLie_bracket_le. Part 6: the exact
product law suNClassicalDimObs_mul (classicalDim_mul, nonzero carriers).
Part 7: observable pairing and contraction laws (suNObs_coe_smul6/_coe_sum6,
suNObsTracePair_add_left/_smul_left/_symm/_ad_invariant/_gauge_invariant,
suNObsInvContract_gauge_invariant/_ad_invariant, suNObsConj_invContract_F),
the Lorentz actions suNLieGenTransform (apply/id/mul/F/covDeriv/brk) and
suNObsTransform (id/mul/one/prod/dim/trace_pair/inv_contract). Part 8: the
coefficient machinery (suNBrk_self6, suNF0_diag_zero6,
suNTracePair_F2_cross_coeff_zero, m := two singletons on the third index).
Part 9: suNTracePair_zero_left/right, suNTrFSq_coeff_gen, suNStressEnergy +
_def/_val/_coeff_diag/_coeff_cross/_dim/_self_conj/_00_nonzero/_symm,
suNUvCoeff(_pos/_tr_F_sq_eq), suNAnomalousExponent(+laws), suNOpeCoeff
(_scaling). Part 10: suNBetaB0(_eq/_pos), the coordinate-algebra universal
property, and the full record `suNCurvRecord : CurvaturePolynomialAlgebra
(SUN N)` with every field bound. The record's `inv_contract` field went
hT-free (hT lives on inv_contract_gauge_invariant /
inv_contract_ad_invariant and the coordinate-identification axioms). Axiom
probe clean on all 9; DeepMindYangMills sorries untouched elsewhere.
Round-6 lessons: rw and nth_rewrite share one matcher and both fail on
higher-order sum patterns (`rw [Finset.sum_mul]` on `(∑ i, f i) * (c • X)`
shaped goals); `simp only [Finset.sum_mul]` succeeds, and
`simp only [sum_mul, mul_sum, coeff_sum' n m]` single-shot normalizes
coeff of nested sum products (binder order is simp's, verify with
trace_state). `intro` on a `Ne` goal unfolds it to an `Eq`, but
`congrArg (fun s => s x) hcon` leaves a beta-redex: `simp only [] at h1`
clears it so `Finsupp.add_apply` matches. `congrFun` cannot apply to a
Finsupp equality (Finsupp is a structure, not a Pi type); use the congrArg
form. `split_ifs` closes branches whose split hypothesis is arithmetically
contradictory on its own, so a trailing `<;> simp at h1` there is dead code
emitting "never executed" / "does nothing" warnings.
Comparator verdict after round 6 (`lake env comparator judge.json`): builds
both modules, exports the two judged theorems, rejects with
`Illegal axiom detected: 'sorryAx'` since Solution.lean's
`yang_mills_existence_and_mass_gap` / `yang_mills_sun_mass_gap` still carry
the open-conjecture sorries. Classical side is complete beneath them:
`Curv := suNCurvRecord N` with `casimir_adjoint := N` bound literally, so
the specialization obligation `Curv.casimir_adjoint = N` is rfl and every
remaining tree sorry (DeepMindYangMills 2889/2964, DeepMindSUNCompact
2720/2730/2740, Solution 20/29) is quantum-side Wightman/OS content.

## The quantum bridge (round 7 program)

The Imscribing suite and the Judge/DeepMind formalizations are disconnected:
`grep -rn "DMYangMills|CurvaturePolynomialAlgebra|WightmanQuantumYangMills"
Imscribing/` returns nothing. The tree holds two parallel quantum formalizations:

- Imscribing OS route (sorry-free): `ClayYangMillsMassGap4D N hN`
  (OSCompletion:2205) proven unconditionally by
  `SUClosure.clay_yang_mills_4d_from_su_closure` (2406) from
  `su_yang_mills_rg_conjecture_unconditional`. Its Wightman object is
  `WightmanQFT4D` (Core:1301), 14 fields: one Hilbert space, one scalar field
  `φ : Space4 → (H →L[ℂ] H)`, an abstract `Poincare : Type` carrying a unitary
  rep, `P2_spec` with spectral + mass-gap clauses.
- Judge Wightman route (the judged statements, sorried):
  `WightmanQuantumYangMills` (DeepMindYangMills:2316), about 40 fields: dense
  domain, the concrete `PoincareGroup` with `IsProduct` law, unbounded
  symmetric H/P generators with `HasDerivAt` Stone generators on the domain,
  spectral condition in `ClosedForwardLightCone`, `smeared_field : Curv.Poly →
  OVD` with temperedness bounds, faithfulness, W4 cyclicity, covariance,
  microcausality, stress-tensor generator laws, and a Wilson-loop block
  (`wilson_operator` on `ClosedLoop4D × ClassFunction` with const-holonomy,
  reverse-adjoint and loop microcausality fields).

Bridge program B1-B4 (each field-level, comparator style):

- B1: labeled continuum Schwinger functions
  `schwinger : ∀ n, (Fin n → ObservableLabel (SUN N) (suNCurvRecord N)) →
  (Fin n → EuclideanSpace4) → ℂ` (Judge OS structure, DeepMindYangMills:2706).
  The Imscribing data is unlabeled (`os.os.Schwinger n xs` in
  ClayYangMillsMassGap4D) and lattice-indexed (`cubic4Schwinger`); the label
  map must send `localCurv P` to the continuum limit of the P-observable and
  `wilsonChar chi` to the character observable, with E1 Euclidean invariance,
  E2 reflection positivity, E3 permutation symmetry on the labeled family.
- B2: the Judge OS instance `OsterwalderSchraderYangMills (SUN N)
  (suNCurvRecord N)`: smeared distributions with multilinearity +
  integral compatibility (regularity), E0' linear growth, E4 clustering at
  `mass_rate` (the Imscribing cluster_rate), asymptotic freedom from
  `suNCurvRecord` b0/uv_two_point data.
- B3: prove `osterwalder_schrader_reconstruction` (DeepMindYangMills:3453,
  the sorried one): Nelson GNS from the OS Gram matrix on strictly
  time-ordered positive configurations, contraction semigroup, concrete
  `PoincareGroup` rep (Imscribing's Poincare type is abstract; the rep must
  be built on the concrete group), generators via the Nelson analytic-vector
  route (pieces exist: PoincareUnitaryReconstruction,
  NelsonStoneGeneratorDerivative, OSCanonicalSemigroupContinuity,
  SpatialISO3UnitariesOnOS, IBPBoundaryToWightman, AnalyticVectorExponential),
  smeared fields via reconstruction clause [5], and the Wilson-loop block as
  the new content (no Imscribing object realizes pointwise loop operators on
  a domain).
- B4: assembly: `yang_mills_sun_mass_gap N := ⟨suNCurvRecord N, ℋ, theory,
  rfl, B3⟩` in Judge/Solution.lean; the comparator verdict flips when both
  judged theorems land (the G-agnostic one additionally needs B1-B3 at
  general G, or a reduction to the SUN case, which the statement's shape does
  not provide).

Blocking mismatches, precisely: (i) single-field vs polynomial-labeled
operator algebra, (ii) abstract Poincare type vs concrete PoincareGroup,
(iii) domain-free bounded field operators vs dense-domain unbounded
generators with Stone derivatives, (iv) the Wilson-loop OVD block has no
Imscribing counterpart. B3 is the load-bearing theorem; B1/B2 are structure
translations; B4 is rfl.

## Stage 8n7: OS GNS foundation (LANDED)

DeepMindYangMills.lean 2892-3435 (section OSGNS, inside namespace
DMYangMills, before `osterwalder_schrader_reconstruction` at 3453):
sorry-free, 0 err / 0 warn, axiom probes exactly
[propext, Classical.choice, Quot.sound] on all seven exported names
(osGNS_gram, osGNS_vacuum_norm, inner_self_eq_zero, osGram_null_apply,
osGram_hermitian, osGram_self_nonneg, suNCurvRecord_casimir). Probe
`/tmp/probe8n7.lean` compiled EXIT:0 before the splice; the splice is
verbatim modulo the header and the two opens, which the file's own
section provides.

Landed content, mapped to the reconstruction clauses:

- `OSConfig` / `OSConfigPos`: labeled Euclidean configurations, the
  strictly positive-time cone.
- `osGram`: the OS I, p. 88 pairing on `(OSConfigPos G Curv →₀ ℂ)`,
  `Q(f, g) = Σ conj(f x) g y S_{deg x + deg y}(Θ ops_x*, ops_y; Θ pts_x, pts_y)`,
  the algebraic form of the Gram matrix.
- Sesquilinearity (`osGram_add_left/right`, `osGram_smul_left/right`,
  `osGram_neg_left/right`, `osGram_zero_left/right`), Hermitian
  (`osGram_hermitian`, via the `os2_hermitian` field amendment:
  `S_{d1+d2}(Θ A*, B) = conj S_{d1+d2}(Θ B*, A)` on mixed degrees),
  PSD (`osGram_self_nonneg`, instantiating the E2 axiom
  `os2_reflection_positivity` on `f.support` with the `equivFin`
  reindexing), and the null lemma (`osGram_null_apply`:
  `Q(f, f) = 0 → Q(f, g) = 0`, E2 applied at
  `c = -t Q(f,g) / (Q(f,g) conj Q(f,g))`, `t > 0`).
- `osNull` and `OSGNS := (OSConfigPos G Curv →₀ ℂ) ⧸ osNull`: the GNS
  pre-Hilbert space; inner product via `PreInnerProductSpace.Core`
  (`osGNSInner`, `osGNSCore`); definiteness `inner_self_eq_zero`
  (the quotient kills exactly the null vectors).
- `osDelta`, `osGram_delta` (Gram on delta-vectors = single Schwinger
  term), `osGNSEmbed` (embedding of strictly time-ordered positive
  configurations), and the two bridge identities:
  - `osGNS_gram`: `⟨embed ops1 X, embed ops2 Y⟩ =
    S_{n+m}(safeReflectConcatLabels ops1 ops2, safeReflectConcatMixed X Y)`,
    clause [1] of `osterwalder_schrader_reconstruction` at the algebraic
    pre-completion level;
  - `osGNS_vacuum_norm`: `‖embed 0 ops₀ X₀‖ = 1`, clause [2] level.
- `Judge.DeepMindSUNCurv.suNCurvRecord_casimir` (after the
  `suNCurvRecord` instance): the record's `casimir_adjoint := N`
  binding made literal, `= N := rfl`.

Remaining for B3 (reconstruction) after 8n7, in order: 8n8
separability/completeness, `UniformSpace.Completion` of `OSGNS`
(`UniformSpace.Completion.innerProductSpace` exists; needs the
`schwinger` continuity amendment and separability of the span of
embedded configurations); then the contraction semigroup on the
completion, the concrete `PoincareGroup` rep, Nelson generators,
clause [5] fields, Wilson-loop block. Line refs elsewhere in this
document predate the 8n7 splice: DeepMindYangMills line numbers below
2892 are unchanged, above shift by +545.

## Stage 8n8: separable OS realization space, clauses [1][2][3] at the ℋ level (LANDED)

DeepMindYangMills.lean, section OSHilbert (opens at 3436, section body
3441-3708, inside namespace DMYangMills, after the OSGNS block, before
`osterwalder_schrader_reconstruction`, now at 3727): sorry-free,
0 err / 0 warn, `lake build Judge` EXIT:0 (8069 jobs), axiom probes
exactly [propext, Classical.choice, Quot.sound] on all nine exported
names (osRealFun_inner, osRealFun_null, osQuotLin_inner,
osQuotLin_injective, osHVec_eq', osH_gram, osH_vacuum,
osH_coe_mem_span, osH_dense). Probe `/tmp/probe8n8.lean` compiled
EXIT:0 before the splice; the splice is verbatim modulo the header and
four opens (`open scoped ComplexConjugate`, `open BigOperators`,
`open TopologicalSpace`, `open OSGNS`).

Landed content, mapped to the reconstruction clauses:

- Input hypothesis (the one structural assumption of this stage):
  `v : OSConfigPos G Curv → ℋ₀` into a separable pre-Hilbert space
  `ℋ₀` with `hreal : inner ℂ (v c) (v c') = osGram os (osDelta c)
  (osDelta c')`. This is the standard OS-reconstruction realization
  input; the OS axioms cannot supply separability because the
  observable-label directions are unconstrained.
- `osRealFun` / `osRealLin`: the linear realization of finitely
  supported functionals, `V(f) = Σ_x f(x) • v(x)`;
  `osRealFun_inner : ⟪V f, V g⟫ = Q(f, g)` (isometry on the free
  module, proved by the `show` + Finset-sum route: `sum_inner` peels
  the first-argument sum, `inner_sum` the second, per-term
  `inner_smul_left/right` + `hreal` + `osGram_delta` + `mul_assoc`);
  `osRealFun_null`: the null space lies in the kernel.
- `osQuotLin` (via `Submodule.liftQ`; apply lemma through
  `Submodule.liftQ_apply` with `exact`, since the statement's
  `@Quotient.mk _ (osNull os).quotientRel f` form is defeq but not
  syntactically equal to the `Submodule.Quotient.mk` pattern):
  the isometric linear embedding `OSGNS os →ₗ[ℂ] ℋ₀`;
  `osQuotLin_inner` (isometry), `osQuotLin_injective` (definiteness).
- `osPreHilbert` (span of strictly-time-ordered configuration
  vectors), `osH := ↥(osPreHilbert v).topologicalClosure`: complete
  by construction, separable as a subspace of separable `ℋ₀`.
- `osHVec` / `osHEmbed` / `osHVacuum` / `osHFamily`: the clause-shaped
  total embedding `os_embed`-analog into `osH`; `osHVec_eq'`,
  `osH_coe_mem_span` (span-membership transfer through the closure
  coercion, via `Submodule.map_span` + `rfl`).
- Clause [1] at the ℋ level: `osH_gram`: `⟪osHEmbed ops1 X,
  osHEmbed ops2 Y⟫ = S_{n+m}(safeReflectConcatLabels ops1 ops2,
  safeReflectConcatMixed X Y)` for strictly time-ordered X Y, matching
  the judged clause-[1] shape `inner ℂ (os_embed n ops1 X : ℋ) ...`.
- Clause [2] at the ℋ level: `osH_vacuum`: `(osHEmbed 0 ops₀ X₀ : ℋ)`
  has norm 1 (empty-configuration embedding is the unit vector).
- Clause [3] at the ℋ level: `osH_dense`: the complex linear span of
  the embedded strictly time-ordered configurations is dense in `osH`.

Remaining for B3 (reconstruction) after 8n8: the contraction semigroup
`euclidean_contraction` on `ℋ` with E(0)=id, semigroup law, and the
HasDerivWithinAt generator condition; the concrete `PoincareGroup`
representation; clauses [4] (Euclidean invariance intertwining), [5]
(local field insertion), [6] (spectral gap / HasMassGap); then the
Wilson-loop block, B1/B2, and the B4 flip in Judge/Solution.lean.
Line refs: DeepMindYangMills lines above the 8n8 splice point shift by
+274 relative to the 8n7 numbering: `osterwalder_schrader_reconstruction`
3453 → 3727, `yang_mills_existence_and_mass_gap` 3528 → 3802; lines
below 3432 (8n7 numbering) unchanged.

## Universal statement (DeepMindYangMills:4200) and the §5 clauses (4125)

Separate from the SU(N) capstone: 4200 needs a G-agnostic Curv construction;
the os_embed / euclidean_contraction / mass_rate compatibility is clauses [4]
and [6] inside `osterwalder_schrader_reconstruction` (4125). Neither blocks
the SUN mass-gap line (DeepMindSUNCompact:2713).

## Owner rules in force

NO sorry in new work; 0 err / 0 warn; axiom bar exactly
[propext, Classical.choice, Quot.sound] (probe with #print axioms after
lake build). NO commit trailers (git log -1 --format=%B must be clean);
commit only when told; NO push. No emdashes, no "honest", no trade-off
framing. Lean identifier quirks: identifiers cannot end in `*`; h∇ invalid
(use hcv); tuple ascription needs double parens. Mathlib v4.28.0.
p4rakernel/organism off-limits.

## 8n9 landed: contraction semigroup layer (section OSShift, 3710-4105)

New splice after `end OSHilbert`: 396 lines, namespace `DMYangMills`, own
`variable {G} [insts] {Curv}` + `variable (os)`, own opens (already in file
scope). Probe: /tmp/probe8n9.lean, 0 err / 0 warn, EXIT:0, all 18 printed
declarations on exactly [propext, Classical.choice, Quot.sound].
`lake build Judge` succeeds; the only DeepMindYangMills warnings remain the
two pre-existing reconstruction sorries (4125, 4200), shifted +337.

Content (all names collision-checked, 0 hits):
- Coordinate layer: `coords_ext`, `toCoords_ofCoords`, `toCoords_vec4`,
  `toCoords_zero`, `timeReflect_coords`, `euclideanTransform_one_coords`,
  `toCoords_vec4_time`, `euclideanShift_zero_coords/_time/_zero/_add`,
  `two_mul_nonneg`, `euclideanShift_zero_zero`, `revShiftCoords_coords`,
  `unshiftOS_shiftOS`, `unshift_shift_val`.
- Configuration shift: `osTimeShiftPos` (pointwise `t ≥ 0` time translation;
  stays in the positive cone), `osTimeShiftPos_sto` (strict time order
  preserved), `osTimeShiftPos_inj` (injective, reconstitution inverse),
  `osTimeShiftPos_add` (composition-order matching: shift `t₂` then `t₁` is
  shift `t₁ + t₂`, so `E(t₁) ∘ E(t₂) = E(t₁ + t₂)` needs no add_comm),
  `osTimeShiftPos_zero`, `osTimeShiftPos_empty` (vacuum config fixed).
- Per-term Schwinger shift: `schwinger_shift_pair`:
  `S(Θ ops*; shift_t X, shift_t Y) = S(Θ ops*; X, shift_{2t} Y)` from Euclidean
  invariance E1 at rotation `1`, translation `-t·e₀` (reflection conjugates the
  translation: reflected block `+t`, unreflected block `2t`); no positivity
  hypothesis; closed by `rw [← hE1]` + `refine congr (congrArg
  (os.schwinger (n+m)) ?_) ?_` so the record field's foreign match-lambda is
  never written syntactically.
- Gram invariance: `osShiftFinsupp` (`Finsupp.mapDomain` of the config shift),
  `osGram_shift_left/right` (double sum reindexed via
  `mapDomain_support_of_injective` + `Finset.sum_image`, STAGED as three
  separate `simp only` passes so `mapDomain_apply` fires before the
  `osTimeShiftPos` unfold), `osGram_shift_shift`:
  `⟨E(t)f, E(t)g⟩ = ⟨f, E(2t)g⟩`.
- Descent: `osShiftQ_mem` (null ideal stable: radical property closes),
  `osShiftQ t : OSGNS os →ₗ[ℂ] OSGNS os` via `Submodule.mapQ`,
  `osShiftQ_apply`, `osShiftQ_zero : E(0) = id`, `osShiftQ_add`:
  `E(t₁ + t₂) = E(t₁) ∘ E(t₂)`, `osGNSInner_shift`:
  `⟨E(t)z, E(t)w⟩ = ⟨z, E(2t)w⟩`, `osShiftQ_vacuum` (vacuum fixed).
This is the algebraic core of DeepMind's `euclidean_contraction t` with
dom-compat, `E(0) = id`, semigroup law, and the vacuum-stationarity input to
the generator condition (clause for `e^{-tH}`, judged clauses at 4085+).

Key elaboration facts for future stages (8n10-8n12): `os`/`Curv` are explicit
first/section binders, so partial applications need them passed
(`osGram_shift_right os t ht`); this Mathlib's `Submodule.mapQ_apply` is
`(p) (q) (f) {h} (x)` (h implicit, `Quotient.mk` not mk''); this toolchain's
`add_lt_add_right (h) (c)` produces `c + a < c + b` (left-addition), so
right-addition strict-monotone steps go through `have hlt := ...; linarith`;
statement-level proof args must be named helpers (`two_mul_nonneg`,
`add_nonneg`) because `by linarith` blocks in lemma statements create
uneliminable side goals when the lemma is used as a rewrite pattern with
unassigned proof mvars.

Line refs after 8n9: `osterwalder_schrader_reconstruction` 3727 → 4125,
`yang_mills_existence_and_mass_gap` 3802 → 4200; section OSShift 3710-4105;
lines above 3708 unchanged.

Remaining after 8n9: 8n10 (Poincare representation + clause [4] intertwining
`os_embed (X + (t,a)) = e^{-tH} U(0,a) os_embed X` via `toCoords a 0 = 0`),
8n11 (spectral gap clause [6] via `os.mass_rate`), 8n12 (clause [5] field
insertion + reconstruction assembly, flipping 4125 and 4200), then
Wilson-loop block, B1/B2, B4 in Judge/Solution.lean.

---

## Stage 8n10: contractivity of the OS time shift (DeepMind clause [4] core,
spatial part, and intertwining)

Landed. Probe: /tmp/probe8n10.lean, 0 err / 0 warn, EXIT:0, headline
`osShiftQ_norm_le` and `osShiftQ_spatial_shift` both on exactly
[propext, Classical.choice, Quot.sound]. Spliced into Judge after
`end OSShift` (new sections `OSUnitary` 4107-4482, `OSSpatial` 4484-4858;
752 lines, all 36 names collision-checked, 0 hits). `lake build
Judge.DeepMindYangMills` succeeds (78s); the only warnings remain the two
pre-existing sorries, now at 4940 (`osterwalder_schrader_reconstruction`)
and 4961 (`yang_mills_existence_and_mass_gap`).

Content:
- Part A, unit time direction: `osUnitTime = vec4 1 0 0 0`,
  `toCoords_osUnitTime`, `norm_osUnitTime`, `toCoords_smul` (rfl),
  `translateConfig_osUnitTime` (translation by `s e0` adds `s` to each time
  coordinate), `osShiftQ_congr` (proof-irrelevance transport of `osShiftQ`
  across its `hs` argument: all args explicit, `Subtype.ext` + `rfl`).
- Part B, clustering: `schwinger_cluster_pair` (E4 used VERBATIM at scale
  `2t` along `osUnitTime`, uniform constant `C` in `t`),
  `double_sum_sub` (private, `Finset.sum_sub_distrib`),
  `osGram_shift_cluster`: uniform-in-`t` additive ceiling `A + C f'` for
  `|⟨f, E(2t) f⟩ - |Ω_f|²|`.
- Part C, contractivity headline: `one_add_pow_ge` (Bernoulli:
  `(1+ε)^(k+1) ≥ 1+(k+1)ε`), `two_pow_ge_succ`, `osGNS_norm_sq`
  (`‖E(t)g‖² = ⟨g, E(2t)g⟩` via C-S recursion `hcs` along the doubling
  orbit), `osShiftQ_norm_le`: `‖E(t) z‖ ≤ ‖z‖` for all `t ≥ 0`, all `z`.
  Mechanism: Cauchy-Schwarz recursion `‖E(s)g‖² ≤ ‖g‖·‖E(2s)g‖`, uniform
  ceiling `A + Cf` from E4 at scale `2s` (`hup`), doubling-orbit growth
  `‖E(2^n t)g‖ ≥ ‖g‖(1+ε)^(2^n)` (`hgrow`), Archimedean contradiction via
  `exists_nat_gt`. The vacuum-pairing route is dead (0+m ≢ m); the ceiling
  value `A := Bx * By` never matters, only its existence.
- Part D, spatial layer: `toCoords_neg`, `toCoords_neg_zero`,
  `euclideanShift_coords`, `euclideanShift_spatial_time` (no `ha` arg: the
  time coordinate is untouched by `euclideanShift 0 a` for ANY `a`),
  `euclideanShift_spatial_point`, `euclideanShift_spatial_inv`,
  `euclideanShift_split` (`t a X = euclideanShift t 0 (euclideanShift 0 a X)`),
  `osSpatialShiftPos` (total in `a`; positivity preserved since the time
  coordinate is fixed), `osSpatialShiftPos_inv` (no `ha`/`hna`), 
  `osSpatialShiftPos_inj` (no `ha`: injectivity is unconditional; the
  inverse is), `schwinger_spatial_pair` (E1 at identity rotation with
  translation `a`, needs `ha`, mirrors `schwinger_shift_pair`),
  `osSpatialFinsupp`, `osGram_spatial` (no `ha`), `osGram_spatial_iso`
  (needs `ha`), `osSpatialQ_mem`, `osSpatialQ` (mapQ descent; needs `ha`),
  `osSpatialQ_apply`, `osSpatialQ_inner`, `osSpatialQ_norm` (spatial unitary:
  `‖U(a)z‖ = ‖z‖`), `osSpatialQ_comp_inv` (`U(-a) = U(a)⁻¹`).
- Part E, intertwining headline: `osShiftQ_GNSEmbed`
  (`embed(shift_t X) = E(t) embed(X)` on embedded positive configs),
  `osSpatialQ_GNSEmbed` (`embed(shift_a X) = U(a) embed(X)`),
  `osShiftQ_spatial_shift`: `embed(X + (t,a)) = e^{-tH} U(0,a) embed(X)`
  with order spatial FIRST then time, via `euclideanShift_split`. This is
  the operator identity demanded by DeepMind clause [4].

Key elaboration facts added: `rw` with a theorem carrying an unassigned
explicit proof-arg leaves that arg as a side goal (`case ha`): instantiate
explicitly (`rw [osGram_spatial_iso os a ha]`); dropping an unused explicit
arg from a DEF is safe when the time-coordinate argument is untouched, but
every downstream `rw` call site must then be updated; `_inv` after dropping
`ha`/`hna` is used as `osSpatialShiftPos_inv a c`.

Line refs after 8n10: `osterwalder_schrader_reconstruction` 4125 → 4879
(sorry at 4940), `yang_mills_existence_and_mass_gap` sorry at 4961; sections
OSUnitary 4107-4482, OSSpatial 4484-4858; lines above 4105 unchanged.

Remaining after 8n10: 8n11 (spectral gap clause [6] via `os.mass_rate`
bound vs `‖theory.Hamiltonian ψ‖`), 8n12 (clause [5] field insertion +
reconstruction assembly, flipping 4879 and 4961; needs this contractivity
plus a continuous-extension mechanism, grep candidates
`ContinuousLinearMap.extend` / `DenseInducing.extend` or manual limit ~80
lines), then Wilson-loop block, B1/B2, B4 in Judge/Solution.lean.

## Stage 8n12: continuous extension of the contraction semigroup and the
spatial unitary to `osH v` (LANDED)

Landed. Probe: /tmp/probe8n12.lean, 0 err / 0 warn, EXIT:0, all 51 audited
names on exactly [propext, Classical.choice, Quot.sound]. Spliced into Judge
after `end OSSelfAdj` (new sections OSHExtA 5250-5513, OSHExtB 5515-5888;
639 lines). `lake build Judge.DeepMindYangMills` succeeds; the only warnings
remain the two pre-existing sorries, now at 5911
(`osterwalder_schrader_reconstruction`) and 5986
(`yang_mills_existence_and_mass_gap`).

Content:
- Part A, embedding layer (OSHExtA): `osSTOSpan` (span of GNS classes of
  strictly time ordered configs), `osShiftQ_mem_stoSpan`,
  `osSpatialQ_mem_stoSpan` (span invariance), `osQuotLin_mem_pre_of_stoSpan`,
  `osHFamily_eq`, `osSTOEmb` (isometric CLM `↥osSTOSpan →L[ℂ] osH v`),
  `osSTOEmb_norm/isometry/isUniformInducing/inner/dense` (density via
  `osH_dense`), `osHext_congr_dense` (CLMs equal on a dense range are equal),
  `osHVacuum_eq_emb` (vacuum = embedding of the empty-config class),
  `osTimeShiftPos_vacCfg`, `OSTOempty`.
- Part B, extension layer (OSHExtB): `osHShiftQ t ht : osH v →L[ℂ] osH v` and
  `osHSpatialQ a ha : osH v →L[ℂ] osH v`, both by `ContinuousLinearMap.extend`
  along `osSTOEmb`; `osHShiftQ_stoEmb`, `osHSpatialQ_stoEmb` (they extend the
  GNS-level `osShiftQ`/`osSpatialQ` on embedded vectors), `osHShiftQ_zero`
  (E(0) = id), `osHShiftQ_add` (semigroup law), `osHShiftQ_norm_le`
  (contractivity: ‖E(t)‖ ≤ 1 on `osH v`), `osHShiftQ_selfadj`,
  `osHShiftQ_gram` (⟨E(t/2)z, E(t/2)w⟩ = ⟨z, E(t)w⟩), `osHShiftQ_inner_sq`,
  `osHShiftQ_vacuum` (E(t)Ω = Ω), `osHShiftQ_vac_pair`, `osHSpatialQ_norm`
  (unitary), `osHSpatialQ_inner`, `osHSpatialQ_comp_inv` (U(-a)U(a) = id),
  `osHShiftQ_spatial_comm` (E(t)U(a) = U(a)E(t)). The clause [4] operator
  algebra now holds on the completed space `osH v`.

Reconstruction assembly status (Part B), clause map for
`osterwalder_schrader_reconstruction`:
- Semigroup clauses (E(0) = id, E(t1+t2) = E(t1)E(t2)): DERIVED
  (`osHShiftQ_zero`, `osHShiftQ_add`).
- [1] Gram identity: DERIVED (`osH_gram`).
- [2] vacuum identification: DERIVED (`osH_vacuum`).
- [3] density/cyclicity: DERIVED (`osH_dense`).
- [4] intertwining at the translation level: DERIVED on `osH v`
  (`osHShiftQ_spatial_comm` plus 8n10 `osShiftQ_spatial_shift`). The full
  `poincare_rep : PoincareGroup → (ℋ →L[ℂ] ℋ)` (W1, rotations and boosts) is
  NOT assembled: boosts have no Euclidean counterpart, E1 gives only ISO(4).
- HasDerivWithinAt generator clause: NOT derivable from the current OS
  axioms. The axiom set (schwinger, schwinger_smeared, multilinearity,
  integral compat, S0 = 1, E0' bounds, E1, E2 + hermitian half, E3, E4,
  asymptotic freedom) contains no continuity of the Schwinger functions in
  the Euclidean time-shift parameter, hence no strong continuity of
  t ↦ `osHShiftQ t` on `osH v`, hence no Hille-Yosida generator and no
  `HasDerivWithinAt` at 0. Missing hypothesis (owner decision): strong
  continuity of t ↦ E(t) on `osH v`, or pointwise continuity of
  c ↦ S_n(Θ X*, T_{t e0} Y) in t ≥ 0 (transfers through the GNS quotient and
  the dense embedding).
- [5] field insertion: NOT assembled; needs the OS II smeared-field
  construction (`local_field_form` from `schwinger_smeared` via E0'
  temperedness, the OS II E'→R' theorem).
- [6] spectral gap and `HasMassGap`: NOT derivable yet; both are stated on
  `theory.Hamiltonian`, which exists only after the generator clause closes.
  The E4 clustering gives the gap at rate `os.mass_rate` heuristically; the
  formal route is strong continuity → Hille-Yosida generator → spectral
  bound from the 8n10 cluster bound `osGram_shift_cluster`.

Key elaboration facts added: rewriting through a subtype witness whose
proof-component's type mentions the rewritten subterm fails ("motive is not
type correct"); route through `congrArg (osSTOEmb ...) (Subtype.ext h)`
instead. `Continuous.ext_on` under a `have` with pinned function-type: pass
`(f := ...)`/`(g := ...)` explicitly, else the callbacks assign the
metavariables in the wrong order; apply the result with `congrFun hfun x`.
The `ext_on` function domain must match the dense set's ambient type (`osH v`
for the emb-range); span-indexed functions need `dense_univ`.
`RCLike.re_ofReal_pow` does not match `(↑‖x‖ : ℂ) ^ 2` (coercion inside the
power); use `← norm_sq_eq_re_inner` plus rfl. The span-membership witness for
`osSTOSpan` is a two-level anonymous constructor `⟨⟨config, sto-proof⟩, rfl⟩`.
`rw [osHVacuum_eq_emb]` without explicit args leaves a `?hreal` metavariable
side goal; write `rw [osHVacuum_eq_emb os v hreal]`.

Line refs after 8n12: sections OSHExtA 5250-5513, OSHExtB 5515-5888;
`osterwalder_schrader_reconstruction` 5911 (sorry), 
`yang_mills_existence_and_mass_gap` 5986 (sorry); lines above 5250 unchanged
except for the 639-line shift.

Remaining after 8n12: owner decision on the missing continuity hypothesis,
then the generator layer (Hille-Yosida), clause [5] (OS II smeared fields),
clause [6] + HasMassGap, then flipping 5911 and 5986; then Wilson-loop block,
B1/B2, B4 in Judge/Solution.lean.

## Stage 8n13: relative-form orthogonal decay and the generator-gap layer
at `osH v` (LANDED)

Landed. Probe: /tmp/probe8n13.lean, 0 err / 0 warn, all four public theorems on
exactly [propext, Classical.choice, Quot.sound]. Spliced into Judge after
`end OSHExtB` (sections OSHRelDecay and OSHGenerator, lines 5891-6388; 500
lines) plus one import (`Imscribing.YangMills.OSContractivityAndGenerator`).
`lake build Judge.DeepMindYangMills` succeeds; the only warnings remain the two
pre-existing sorries, now at 6390 (`osterwalder_schrader_reconstruction`) and
6465 (`yang_mills_existence_and_mass_gap`). All seven new names
(`osGNS_orth_decay_rel`, `osHShiftQ_orth_decay_rel`, `osHVacuum_norm'`,
`osHVacuum_pair_self`, `osHSemigroupLin`, `osHSemigroupLin_of_pos`,
`osHSemigroup_generator`) audited on exactly
[propext, Classical.choice, Quot.sound], no sorryAx.

Content. Part A (GNS level): for vacuum-orthogonal `z : OSGNS os`, the additive
decay of 8n11 upgrades to the relative form
`‖E(t)z‖ ≤ e^(-os.mass_rate*t) * ‖z‖` via the repeated-squaring hierarchy
(`osShiftQ_sq_pair`, `os_mul_sq_eq`, `osShiftQ_sq_hier`) plus a Bernoulli
growth contradiction at `t = k*2^n*s`. Part B (completed level): the same
relative decay for `osHShiftQ` on all of `osH v`, by the closed-set /
dense-projected-range argument (`Kset` closed in `osH v`, the projected STO
range `osSTOEmb - ⟪Ω,·⟫Ω` dense in the vacuum-orthogonal closed hyperplane).
`osHVacuum_norm'` : `‖osHVacuum v‖ = 1` via `osHVacuum_eq_emb` +
`osSTOEmb_norm` + congrArg route through `hemb` (`dif` dispatch is not
defeq-transparent; `rw [dif_pos hSTO.1]; rfl` after `simp only [osGNSEmbed]`).

Generator layer. `osHSemigroupLin os v hreal : ℝ → (osH v) →ₗ[ℂ] (osH v)`
totalizes `E(t)` (Classical dite; `LinearMap.id` at `t < 0`),
`osHSemigroupLin_of_pos` unfolds it on `t ≥ 0`. `osHSemigroup_generator`
instantiates Imscribing's `semigroupGenerator_gap_and_nonneg`
(namespace `Imscribing.YangMills.OSGenerator`) with `Ω := osHVacuum v`
(`osHVacuum_norm'`), `Δ := os.mass_rate` (`os.mass_rate_pos`),
`hT_vac := osHShiftQ_vacuum`, `h_symm := (osHShiftQ_selfadj ...).symm`,
`hT_decay := osHShiftQ_orth_decay_rel`, and adds the norm-form corollary
`Δ*‖ψ‖ ≤ ‖Aψ‖` on the domain's vacuum-orthogonal part (`div_le_iff₀` +
`Complex.re_le_norm` + `norm_inner_le_norm`). This is the 8n13 deliverable:
the conditional generator-gap layer in the mathematically correct form given
the domain-population blocker.

Consumes from Imscribing: `semigroupGeneratorDomain` (def at
OSContractivityAndGenerator.lean:205), `semigroupGenerator` (:231),
`semigroupGenerator_gap_and_nonneg` (:335), all under
`Imscribing.YangMills.OSGenerator` with
`[NormedAddCommGroup H] [InnerProductSpace ℂ H]` and no semigroup-law
hypothesis.

Key elaboration facts added: an rw lemma applied with fewer arguments than it
has explicit section-variable binders elaborates against the wrong slots
(the pattern printed carries metavalued leading args); pass every explicit
argument (`rw [osHSemigroupLin_of_pos os v hreal t ht]`). `le_trans h (mul_comm _ _)`
fails in term mode (Eq where a `≤` is expected); state the reordered `hle`
directly and close with `exact hle` after `rw [div_le_iff₀ hpos]`
(`div_le_iff₀ (hc : 0 < c) : b / c ≤ a ↔ b ≤ a * c` in this Mathlib).
Section-variable auto-binding made the probe's explicit `(os) (v) (hreal)`
theorem binders unnecessary in the splice (the surrounding variable blocks
supply them); `open scoped Classical in` covers the dite in the totalized
semigroup definition. Reuse the repo's private `osGNS_norm_sq` (line 4305,
statement-identical to the probe's `osGNS_norm_sq'`) instead of porting it.

Line refs after 8n13: sections OSHExtA 5250-5513, OSHExtB 5515-5888,
OSHRelDecay + OSHGenerator 5891-6388; `osterwalder_schrader_reconstruction`
6390 (sorry), `yang_mills_existence_and_mass_gap` 6465 (sorry); lines above
5250 shifted by 1 (the new import).

Remaining: owner decision on the strong-continuity hypothesis (the only gap
between this layer and a nonvacuous `semigroupGeneratorDomain` for `E(t)`;
Imscribing gets it from the concrete construction in
OSCanonicalSemigroupContinuity.lean), then clause [4] full poincare_rep
(boosts), clause [5] OS II smeared fields, clause [6] + HasMassGap on
`theory.Hamiltonian` after the Wightman assembly, flipping 6390 and 6465;
then Wilson-loop block, B1/B2, B4 in Judge/Solution.lean.

## Stage 8n14: DeepMind Wightman assembly, stage A: Poincare group bridge
(Judge/DeepMindAssembly.lean, LANDED)

Landed. 0 err / 0 warn; audited names (`poincare4Of_mul`,
`dmPoincareRep_mul`) on exactly [propext, Classical.choice, Quot.sound].

Content. `minkowskiMetric_eq_4`: DeepMind's `minkowskiMetric` matrix equals
Imscribing's `YangMills.minkowskiMetric4` (both `diag ![1,-1,-1,-1]`).
`toCoords_euclideanTransform`: the affine action in coordinates.
`lorentz4Of g : YangMills.LorentzMatrix4` from DeepMind's proper orthochronous
matrix. `poincare4Of : PoincareGroup → YangMills.Poincare4` with
`poincare4Of_id` and `poincare4Of_mul` (a homomorphism on `IsProduct` triples;
`IsProduct` matches `Poincare4.mul` componentwise:
`euclideanTransform` coords = `trans₁ + Λ₁·trans₂`).
`poincareAct_coords`: the Imscribing `poincareAct` of the bridged group acts on
raw coordinates as DeepMind's affine action. `dmPoincareRep W g := W.U (poincare4Of g)`
with `dmPoincareRep_id`, `dmPoincareRep_mul` (DeepMind's `poincare_mul` shape on
`IsProduct`), `dmPoincareRep_unitary`, `dmPoincareRep_vacuum`.

Assembly map established this stage (the remaining stages of the
`WightmanQuantumYangMills` build, all inputs verified present):

- Witness source: `GlobalAxioms.clay_yang_mills_strict_on_os_completion_unconditional`
  (N hN) gives `Δ_phys, os, C, W : WightmanQFT4DStrict Δ_phys` unconditionally
  (no hypothesis bundles; `W = buildStrictWightmanFromOS os C`).
  `yang_mills_sun_mass_gap_of_universal` (DeepMindSUNCompact, already proved)
  derives the SUN/SU2/SU3 specializations from the G-agnostic theorem, so the
  SUN trio needs no separate witness.
- DeepMindBridges Bridge 2 supplies `hamDomainOf W`, `hamiltonianMap W`,
  `dmNormGap` (the operator-norm gap `Δ‖ψ‖ ≤ ‖Hψ‖` on vacuum-orthogonal states),
  from `WightmanQFT4DStrict.IsHamiltonianPair`; Bridge 5 (`DeepMindSemigroup`)
  supplies `vacuumState`, `vacOrth`, `hamiltonianMap_vacuum`, `dmEnergyNonneg`,
  `dmVacuumUnique`, `dmSpectralCondition_of_strict`; Bridge 6 (`DeepMindPoincare`)
  the momentum fields `momDomain/momMap` with generator law and symmetry;
  Bridge 7 (`DeepMindJointDomain`) the joint domain with
  `jointHamiltonian/jointMomentum/jointVacuum`; Bridge 8/9
  (`DeepMindInvariance/SmoothDomain`) the momentum tower
  `momTower/smoothDomain` with translation invariance; Bridge 11
  (`DeepMindFields`) the total smearing operators `fieldOpRaw` (bounded, via
  `phi_norm`: the pointwise field operator norm is translation-invariant) with
  temperedness, covariance, microcausality, packaged as `dmSmearedFields`;
  `testPoincareAction` (`DeepMindPoincareCov`) the test-function pullback.
- Nelson keystone (`Imscribing.YangMills.NelsonStoneGeneratorDerivative`):
  `nelson_global_unitary_group` (dense symmetric domain + analytic vectors) and
  `nelson_unitary_hasDerivAt_all` give the Stone laws on the whole domain;
  `PoincareLieAlgebraAndNelson` extends to the commuting family.

Open items, precisely (the "open for the reconstruction" list of Bridge 7 plus
the field-layer glue):

1. Density + generator preservation of a single domain carrying BOTH the `T_E`
   derivative (Hamiltonian) and the `U` derivatives (momenta). The momentum side
   is closed (tower invariance, Bridge 8/9). The Hamiltonian side needs `T_E`
   strong right-continuity, which the concrete chain proves
   (`osSemigroup_strong_right_continuous_at_zero`,
   `Imscribing.YangMills.OSCanonicalSemigroupContinuation`, discharged from
   `ConcreteBalabanTarget`), but `WightmanQFT4DStrict` does not carry it as a
   field; the assembly must transport it for the concrete witness
   `W = buildStrictWightmanFromOS os C` and run Hille-Yosida (dense generator
   domain) plus the Nelson analytic-vector route to merge both sides.
2. `T_E`-intertwining for the smeared fields (field products preserve the
   merged domain), and the mutual commutativity `[H, P^i]`, `[P^i, P^j]` on the
   merged domain (the tower handles `[P^i, P^j]`; `[H, P^i]` needs the
   intertwining of 1).
3. The `Curv.Poly`-indexed field family: `fieldOpRaw` is a single test-function
   operator; DeepMind wants `smeared_field : Curv.Poly →ₗ[ℂ] (SchwartzMap
   MinkowskiSpace ℂ →ₗ[ℂ] (domain →ₗ[ℂ] domain))` plus
   `smeared_field_non_trivial`, `smeared_field_cyclic`, `stress_tensor_*`,
   `local_field_form` and its four sesquilinear laws. `DeepMindSUNCurv`
   (458 items) carries the SU(N) `Curv` with `casimir_adjoint = N`.
4. The excitation witness `ψ₀ ∈ domain` vacuum-orthogonal and nonzero
   (DeepMind `HasMassGap` second conjunct); `vacOrth` (Bridge 5) is the
   candidate once its membership in the merged domain is established.
5. Boosts: DeepMind's `poincare_rep` is on the full `PoincareGroup`
   (proper orthochronous, includes boosts); `W.U` is on `Poincare4` (full
   `O(1,3)` including boosts), so the bridge `poincare4Of` covers boosts
   provided the concrete `U` is defined on all of `Poincare4`
   (`poincare_from_semigroup_and_iso3` builds it from the ISO(3) spatial part
   plus the semigroup; the Lorentz-extension step `UnitaryGroupExtension` is
   the load-bearing piece to verify).

Elaboration facts added: DeepMind's `EuclideanSpace4 = MinkowskiSpace =
EuclideanSpace ℝ (Fin 4)` (PiLp) while Imscribing's `YangMills.Space4 = Fin 4 → ℝ`
(raw); convert with `toCoords`/`ofCoords` (`WithLp.equiv 2` roundtrip, both
directions proved here as `toCoords_ofCoords`/`ofCoords_toCoords`).
`LorentzMatrix4`/`Poincare4` component equalities: use `LorentzMatrix4.ext` and
`Poincare4.ext` explicitly; the `.val` coercion must be written `.val` (an
ascription `(x : Matrix ...)` does not insert `Subtype.val`). `show` unfolds the
assembly defs to the matrix-level goals; `Matrix.ext` + `fin_cases` then close
numerically with the defining instance unfolded in `simp`
(`simp [PoincareGroup.id]`).

### 8n14 addendum: witness-degeneracy finding (load-bearing for the assembly)

The only inhabitant of `OSPoincareContinuationHypothesis` in the tree is
`YangMills.iidOSPoincareContinuation` (IIDPoincareContinuation.lean:131), and it
carries `U := fun _ => ContinuousLinearMap.id` and `φ := fun _ =>
ContinuousLinearMap.id`. The `os_continuation_master_discharge` route
(OSPoincareMasterDischarge.lean) likewise builds its Poincare package via
`poincare_from_semigroup_and_iso3` (SemigroupToUnitaryGroupCFC.lean:101), whose
returned representation is `U g = U_lor g.lorentz`: the translation part of
`Poincare4` is discarded, so every spacetime translation acts as the identity.

Consequence, precise: a `WightmanQuantumYangMills` assembled from these
witnesses is blocked by two DeepMind fields at once.

1. `hamiltonian_generator` forces `(-Complex.I) • Hamiltonian ψ` to be the
   derivative of `ψ ↦ poincare_rep (ofTranslation (vec4 t 0 0 0)) ψ`; with the
   translation action trivial this derivative is 0, so `Hamiltonian = 0` on the
   domain; `vacuum_unique` then forces `domain ⊆ ℂΩ`.
2. `HasMassGap`'s second conjunct demands a nonzero vacuum-orthogonal vector in
   the domain, impossible inside `ℂΩ`; and `smeared_field_cyclic` demands the
   smeared-field product span of the vacuum to be dense, impossible for the
   identity field on any `ℋ` of dimension > 1. So no degenerate witness
   inhabits the DeepMind structure with `HasMassGap`.

The Schwinger-function layer of the IID branch is genuinely non-Gaussian and
the mass-gap arithmetic (κ = 2 log(52/27), q_4D = (27/52)²,
TrilatticeYM/UnconditionalMassGap) is unconditional; what is missing is a
NON-degenerate continuation witness: a discharged `OSPoincareContinuationHypothesis`
(or a strengthened `WightmanQFT4DStrict` inhabitant) whose `U` acts nontrivially
on spacetime translations and whose `φ` produces a dense cyclic span with
excitations. The building blocks for that branch exist as files
(`PoincareUnitaryReconstruction`, `SpatialISO3UnitariesOnOS`,
`NelsonStoneGeneratorDerivative`, `SemigroupToUnitaryGroupCFC`'s
`unitaryGroup_*`/`euclideanSemigroup_*` pair, `UnitaryGroupExtension`,
`LorentzBoostAndMinkowskiFields`, `Wilson4DOp`, `IBPBoundaryToWightman`); the
remaining build is their welding into one witness bundle plus the five open
items of the stage-A map. This is the successor task to the stage-A bridge.

### 8n14 correction: the load-bearing witness route is the Borchers chain

The degeneracy finding above applies only to the OSCompletion/IID branch
(`OSPoincareContinuationHypothesis`, `WightmanQFT4DStrict` at OSCompletion). The
load-bearing non-degenerate chain is:

`CanonicalSchwingerLimitWitness` + `CanonicalBalabanEstimates` (4D Wilson
lattice data) → `concrete_balaban_target_from_canonical_lattice`
(CanonicalBalabanSubsequentialBridge.lean:157) → `ConcreteBalabanTarget N hN` →
`ContinuumWightmanBridgeData N` (SchwingerToClayMaster.lean:44) →
`clay_yang_mills_from_continuum_schwinger` (SchwingerToClayMaster.lean:91) →
`BorchersOSData` with the FULL `poincare_and_fields` bundle (unitary
`U : ClaySpec.Poincare4 → H →ₗᵢ[ℂ] H` on the whole Poincare group, dense
field domain, field with microcausality, nontrivial 2-point witness) →
`borchers_to_clay_target` (BorchersContinuumReconstruction.lean:257, via
`os_borchers_to_completion` and the universe lift) → `ClayReduction.toWightmanQFT4D`
(ClayReductionBridge.lean:73) with
`hamDomain := semigroupGeneratorDomain T`, `H_op := semigroupGenerator T` →
`clay_target_from_os_input` discharging
`HasYangMillsUVScaling N Q ∧ HasStrictMassGap Q Δ` (kernel-triviality via
`SemigroupGapBridge.nontrivial_orth_of_strict_variance`, gap via
`semigroupGenerator_gap_and_nonneg`, excitation + separated 2-point via
`IsNonTrivialSeparatedQFT`).

So the assembly input for DeepMind's statements is
`ClaySpec.WightmanQFT4D` + `HasStrictMassGap` + `IsNonTrivialSeparatedQFT` from
this chain, NOT the OSCompletion witness. Corrected remaining inventory for the
DeepMind structure, against this input:

- Mechanical: the second group bridge `Judge.PoincareGroup → ClaySpec.Poincare4`
  (ClaySpec's `Lorentz4` demands det = 1 and orthochronous, exactly DeepMind's
  `is_proper`/`is_orthochronous`; `Spacetime4` is `EuclideanSpace ℝ (Fin 4)`,
  the same type as DeepMind's `MinkowskiSpace`).
- Momentum sector: Stone derivatives of the spatial translations of `Q.U`;
  needs the strong continuity of the spatial translation rep of the concrete
  `U` (the construction input comes through
  `poincare_and_fields`; the ISO(3) block is `SpatialISO3UnitariesOnOS`).
- Field family: DeepMind's `smeared_field : Curv.Poly →ₗ[ℂ] (SchwartzMap
  MinkowskiSpace ℂ →ₗ[ℂ] (domain →ₗ[ℂ] domain))` with `smeared_field_cyclic`,
  `stress_tensor_generates_hamiltonian/momentum`, `local_field_form`. A
  scalar-functional degenerate map `P ↦ χ(P) • field f` fails
  `smeared_field_non_trivial` (no injective linear functional on a nontrivial
  ring's underlying module into ℂ), so the Poly family needs the genuine
  curvature-insertion content of the reconstructed fields; this is the
  remaining mathematical core of the mapping (the Wilson/curvature operator
  block).
- Domain: DeepMind's single dense `domain` carrying H and the momenta; the
  candidate merge is `fieldDomain ⊓ hamDomain` with density from the
  analytic-vector machinery.

### 8n14 stage B: the ClaySpec group bridge (Judge/DeepMindAssembly.lean)

New `StageB` section in Judge/DeepMindAssembly.lean, builds clean, all names
audit on exactly [propext, Classical.choice, Quot.sound]:

- `clayInnerRaw` (Clay's Minkowski inner product at raw `Fin 4 → ℝ`
  coordinates) and `bilin4 M x y = Σ_{ij} x i M ij y j`.
- `bilin4_dotProduct : bilin4 M x y = x ⬝ᵥ (M *ᵥ y)` (via `Matrix.mulVec` +
  `dotProduct` unfolding, `Finset.mul_sum`, `mul_assoc`).
- `bilin4_diag : bilin4 minkowskiMetric x y = clayInnerRaw x y` (diagonal
  collapse via `Matrix.diagonal_apply` + `Finset.sum_ite_eq'` +
  `Fin.sum_univ_four`; the four `![1,-1,-1,-1] k` entries are proved by `rfl`,
  NOT `decide`, since ℝ has no DecidableEq).
- `bilin4_mulVec : (Λᵀ η Λ = η) → bilin4 η (Λ *ᵥ x) (Λ *ᵥ y) = bilin4 η x y`,
  chained entirely through Mathlib: `Matrix.mulVec_mulVec`,
  `Matrix.dotProduct_mulVec` (Mul.lean:751), `Matrix.vecMul_mulVec`
  (Mul.lean:1082: `(A *ᵥ x) ᵥ* B = x ᵥ* (Aᵀ * B)`), `mul_assoc`, `hL`.
- `clayInner_mulVec`: the ClaySpec pointwise preservation statement
  (`WithLp.equiv` symm + `mulVec` on `Spacetime4`) is DEFEQ to the raw
  statement, because in this Mathlib `WithLp` is a structure (`toLp`/`ofLp`),
  `CoeFun (PiLp p α) := ofLp`, and `WithLp.equiv`/`.symm` are
  structure-projection-equivalent to the identity. Transport is by `exact`,
  no simp needed.
- `clayLorentzOf g : ClaySpec.Lorentz4` (pointwise preservation from the
  matrix law, `det_one := is_proper`, `orthochronous` by linarith),
  `clayLorentzOne`, `clayPoincareOf g : ClaySpec.Poincare4`.
- `clayPoincareOf_id : clayPoincareOf PoincareGroup.id = poincareTimeTrans 0`
  and `clayPoincareOf_timeTranslation` / `_ofTranslation` /
  `_spatialTranslation` all by `rfl` (data fields definitionally equal, proof
  fields by proof irrelevance).
- `clayPoincareOf_injective` (from `.trans` and `.lorentz.mat` projections).
- Rep packaging on any `ClaySpec.WightmanQFT4D` Q: `clayU Q g := Q.U
  (clayPoincareOf g)` with `clayU_id` (via `U_time_zero`), `clayU_vac`,
  `clayU_inner` (via `LinearIsometry.inner_map_map`, LinearMap.lean:112),
  `clayU_timeAdd` (via `U_time_add`).

Fact carried into the assembly: ClaySpec's `WightmanQFT4D` does NOT require
U to be a group homomorphism on all of `Poincare4` (only `U_time_zero` and
time-translation additivity), while DeepMind's `poincare_mul` demands the full
`IsProduct` law. So the DeepMind poincare_rep layer must be built from the
CONCRETE chain data (BorchersOSData / OSReconstructedInput reconstruction),
not from the ClaySpec record alone. The chain's `poincare_and_fields` bundle
(BorchersContinuumReconstruction.lean:102) carries U_vac, U_time_zero,
U_time_add; full IsProduct multiplicativity and strong continuity of U have to
come from the OS reconstruction machinery (OSBorchers) downstream.

### 8n14 momentum-sector reconnaissance (committed state: a158170)

Precise scope of the translation stub, corrected against the ConcreteBalaban
chain: `poincare_from_semigroup_and_iso3`
(SemigroupToUnitaryGroupCFC.lean:101) returns `U g = U_lor g.lorentz`, so all
translations act trivially. This is SUFFICIENT for the ClaySpec statements
(ClaySpec never demands more of U than U_vac/U_time_zero/U_time_add, and the
mass gap/kernel/excitation/locality/2pt facts are carried by T and the fields,
not by the translation action), and INSUFFICIENT for DeepMind's momentum Stone
laws. The momentum sector is the genuine remaining DeepMind-layer build.

Non-degenerate blocks already proved in the repo, on the same completion
H = Completion(BorchersPos/N0):

- `spatialTranslationUnitaryGroup` (SpatialISO3UnitariesOnOS.lean:159): full
  additive unitary rep U_space : (Fin 3 → ℝ) → H →ₗᵢ[ℂ] H with
  U_space 0 = id, U_space (u+v) x = U_space u (U_space v x), U_space v Ω = Ω,
  and explicit dense-domain action U_space v ⟪F⟫ = ⟪borchersSpaceShift v F⟫.
- `spatialTranslation_commutes_with_os_semigroup`: U_space v (T t x) =
  T t (U_space v x), given θ-commutation of the shifts.
- `unitaryGroup` (SemigroupToUnitaryGroupCFC.lean:37): one-parameter unitary
  group exp(i t H) with zero/add/norm lemmas (time-translation side).
- `nelson_unitary_hasDerivAt_all` (NelsonStoneGeneratorDerivative.lean:126):
  full Stone law `HasDerivAt (fun t => U t ψ) (U s (i • A ψ)) s` from a dense
  submodule D, symmetric invariant A : D →ₗ D, and uniform analytic vectors.
- `operator_eq_of_dense_submodule` (SemigroupToUnitaryGroupCFC.lean:91):
  operator equality from dense agreement.

Stage-C plan (momentum operators): D := the analytic core on the
band-limited positive-type Schwartz subquotient (band-limited data have
geometric derivative growth, hence are analytic vectors with uniform r;
density of band-limited data in Schwartz gives density of D); A_i from the
derivative of the one-parameter shift flow F ↦ borchersSpaceShift
(Pi.single (Fin.succ i) s) F, symmetric by `h_space_inv`; agreement lemma
exp(i s A_i)⟪F⟫ = ⟪shift F⟫ from the Taylor/expseries identity for Schwartz
translations under the B-pairing; then Momentum i := A_i, and DeepMind's
`momentum_generator` follows from `nelson_unitary_hasDerivAt_all` at s = 0.
For the full `IsProduct` multiplicativity of the merged Poincare rep,
U(g) := U_time(g.trans time) ∘ U_space(g.trans space) ∘ U_lor(g.lorentz)
needs: space-time shift commutation, Lorentz covariance of the shift action
(borchersSpaceShift (Λv) intertwining U_lor Λ), and U_lor multiplicativity on
Lorentz products; these are the three sub-lemmas of stage C2.

### 8n14 stage C1: momentum generators from Nelson analytic cores (LANDED)

New `StageC1` section in Judge/DeepMindAssembly.lean, builds clean, audits on
exactly [propext, Classical.choice, Quot.sound]:

- `NelsonMomentumData D hD`: three mutually commuting symmetric generators
  `A : Fin 3 → (D →ₗ[ℂ] H)`, invariant core `hA`, uniform analytic vectors at
  a common radius r (the `hA i` reindexing inside `IsAnalyticVector` matters:
  the predicate takes the single-operator invariance proof).
- `nelsonMomentum data i := data.A i` with `_invariant`, `_symmetric`,
  `_commute` re-packaging.
- `momentum_generator_of_nelson`: DeepMind's `momentum_generator` Stone law,
  from `nelson_unitary_hasDerivAt_all` at s = 0, given that the spatial part
  of the representation agrees with the Nelson group
  (`h_rep_space : rep (ofTranslation (spatialVec i s)) = NelsonU_i s`
  at function level). Proof shape: apply the Nelson derivative law at 0, rw
  `U 0 = LinearIsometry.id` inside it, then transport the function along
  `h_rep_space` via a funext-level `hfun` and `rw [← hfun] at hlaw`
  (DIRECTION: hlaw carries the Nelson form, the goal the rep form).
- `nelsonMomentum_vacuum`: a translation-invariant vacuum has vanishing
  momentum, by uniqueness of the derivative (`HasDerivAt.unique`,
  Deriv/Basic.lean:387) against `hasDerivAt_const`, then
  `smul_eq_zero` + `Complex.I_ne_zero`.

Remaining for the momentum sector (stage C2/C3):
1. The concrete inhabitant of `NelsonMomentumData` on the Borchers quotient:
   D := band-limited positive-type Schwartz subquotient (band-limited data
   have geometric derivative growth, hence uniform analytic vectors;
   density from density of band-limited data in Schwartz), A_i from the
   derivative of the one-parameter shift flow, symmetry from `h_space_inv`,
   commutation from shift commutativity in the coordinates.
2. The agreement lemma `exp(i s A_i)⟪F⟫ = ⟪borchersSpaceShift (Pi.single i s) F⟫`
   (Taylor expansion of Schwartz translations under the B-pairing).
3. Merged Poincare multiplicativity (stage C2 sub-lemmas: space-time shift
   commutation, Lorentz covariance of shifts, U_lor multiplicativity).

### 8n15+8n16: the kinematics module (Imscribing/YangMills/YMKinematics.lean, untracked) (LANDED)

New module `Imscribing.YangMills.YMKinematics` (registered in lakefile.toml),
namespace YM, builds clean (0 errors/0 warnings, 8026 jobs), all declarations
audited on exactly [propext, Classical.choice, Quot.sound]. Contents:

- 8n15 kinematic chain on `Λ : Matrix (Fin 4) (Fin 4) ℝ` with
  `hLor : Λᵀ * eta * Λ = eta`, `hu : IsUnit Λ.det`, `hdet : Λ.det = 1`,
  `ht00 : 0 < Λ 0 0`: quadratic-form lemmas (`quad_eta_apply`, `eta_sq`),
  row law `lorentz_row_law'`, the shell map `Tv Λ p := fun i => (Λ *ᵥ shellVec p) i.succ`
  with `shellVec`, `omega`, `omega_sq`, `omega_ne_zero`, Gram/Jacobian block
  algebra (`AtA_apply`, `Atu_apply`, `invA3`, `Ainv_u`), Schur determinants
  (`det_I_add_outer`: `det(I₃ + w ⊗ v) = 1 + v ⬝ᵥ w`), `detA_eq_t00`,
  `det_Jm` (the Jacobian determinant of `Tv Λ`), `t0_pos`,
  `omega_Tv_eq_t0` (ω(T_Λ p) = Λ₀₀ ω p + r4 Λ ⬝ᵥ p).
- 8n16 mass-shell measure invariance (section ShellMassShell): gradient CLMs
  (`dotGrad`, `omegaGrad`), differentiability of `x ↦ x ⬝ᵥ x` and
  `p ↦ ω p` (`hasFDerivAt_dotSelf`, `hasFDerivAt_omega`), the CLM differential
  `Jc Λ` of `Tv Λ` with `Jc_det : LinearMap.det (Jc Λ) = Λ.det` (route:
  `Matrix.mulVecLin = Matrix.toLin'`, `LinearMap.det_toMatrix'`),
  the Lorentz dual matrix `eta * Λᵀ * eta` (`lorentz_dual_det/00/lorentz`),
  `Tv_injective`/`Tv_surjective` (surjectivity via the dual matrix action),
  `shellDensity_Tv` ((ω(T_Λ p)/ω p) · (2 ω T_Λ p)⁻¹ = (2 ω p)⁻¹), and the
  headline `lintegral_shell_Tv`:
  `∫⁻ q, g q * (2 ω q)⁻¹ ∂volume = ∫⁻ p, g (Tv Λ p) * (2 ω p)⁻¹ ∂volume`
  via `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` with
  `MeasureTheory.isAddHaarMeasure_volume_pi (ι := Fin 3)`; complex corollary
  `lintegral_shell_Tv_complex` (norm-squared weight transports invariantly).

Downstream role: `lintegral_shell_Tv` is exactly the Lorentz-invariance of
d³p/(2ω) needed to prove the Poincare representation on Fock space is unitary
(YMFock.lean carries `omega1`/`shellDensity`/`shellMeasure` on
`Mom3 := EuclideanSpace ℝ (Fin 3)`, no name collisions).

### 8n17: Mom3 mass-shell transport layer (YMFock.lean section ShellTransport) (LANDED)

Bridges the Fock one-particle space (`Mom3 := EuclideanSpace ℝ (Fin 3)`,
`shellMeasure := volume.withDensity shellDensity`) to the YMKinematics CoV.
Key fact: `WithLp` is a structure in this Mathlib, so `Mom3` is not a bare
synonym of `Fin 3 → ℝ`; the bridge goes through `MeasurableEquiv.toLp 2`:
volume on Mom3 is `(PiLp.volume_preserving_toLp).map_eq.symm`, and arbitrary
integrand lintegrals transport via `MeasurableEmbedding.lintegral_map`.

Landed (build clean, 0 errors/0 warnings, all audited on exactly
[propext, Classical.choice, Quot.sound]):

- `omega1_eq_omega` (Fock dispersion = kinematics dispersion under `ofLp`),
  `volumeEuclidean_eq_map`, `lintegral_mom_toLp` (arbitrary-integrand
  transport), `ofLp_inj`.
- `TvM Λ p := toLp 2 (Tv Λ (ofLp p))` with `ofLp_TvM` (rfl), measurability
  (componentwise via `mulVec_shellVec` + `Finset.stronglyMeasurable_fun_sum`),
  `TvM_injective`/`TvM_surjective` (from the Pi-side lemmas).
- `lintegral_shell_Tv_mom`: the raw-weight CoV on `Mom3`
  (`∫⁻ q, g q * (2 ω (ofLp q))⁻¹ ∂volume = ∫⁻ p, g (TvM p) * (2 ω (ofLp p))⁻¹ ∂volume`).
- `shellDensity_eq` and the headline `lintegral_shellMeasure_Tv_mom`:
  `∫⁻ q, F q ∂shellMeasure = ∫⁻ p, F (TvM Λ p) ∂shellMeasure` — the Lorentz
  invariance of `d³p/2ω` in exactly the form the Fock-space Poincare
  unitarity needs (route: withDensity unfolding + `shellDensity_Tv` compensation).

Next: the one-particle unitary `U_Λ f := f ∘ TvM⁻¹` on `SectorL2 1` with
unitarity from `lintegral_shellMeasure_Tv_mom`, then translation phases, the
multiplicativity cocycle, and the CCR layer (a, a† with symmetrized
n+1-embedding; the CCR holds on the FULL Fock space with the symmetrizing
definitions, giving symmetric Wick sums automatically).

### 8n18: one-particle Lorentz operator on the mass shell (YMFock.lean
section LorInv) (LANDED)

The Lorentz-side closure and the one-particle operator `U_Λ f := f ∘ TvM Λ⁻¹`
of the plan paragraph above, all inside `namespace YM`.

Landed (build clean, 0 errors/0 warnings, all 18 audited on exactly
[propext, Classical.choice, Quot.sound]):

- Matrix-inverse helpers: `isUnit_det_inv`, `matrix_mul_inv` ((XY)⁻¹ = Y⁻¹X⁻¹),
  `matrix_inv_inv`, `matrix_inv_transpose`, `eta_inv_self` (η⁻¹ = η).
- Lorentz inverse: `lorentz_step` (Λᵀη = ηΛ⁻¹), `lorentz_inv_eq`
  (Λ⁻¹ = ηΛᵀη), the Gram laws `lorentz_row_sq`/`lorentz_col_sq`
  (Λ00² − ΣΛ0k² = 1, row and column versions via `lorentz_row_law'` and
  `hLor_entry` instantiated at the conjugated matrix), multiplication closure
  `lorentz_good_mul`, strict positivity `lorentz_mul_t00` (route: Lagrange
  identity + Cauchy–Schwarz on the 1-3 block, `nlinarith`; 1 ≤ Λ00 from the
  row law + `Real.sqrt_le_sqrt`), and the package `lorentz_inv_good`
  ((Λ⁻¹)ᵀη(Λ⁻¹) = η ∧ IsUnit (Λ⁻¹).det ∧ (Λ⁻¹).det = 1 ∧ 0 < (Λ⁻¹) 0 0).
- Shell transport: `tvM_shell_measurePreserving`
  (`Measure.ext_of_lintegral` + `lintegral_shellMeasure_Tv_mom`),
  `Tv_comp`/`TvM_comp` (Tv Λ1 ∘ Tv Λ2 = Tv (Λ1Λ2), transported through
  `WithLp.toLp` by `congrArg`), and the operator
  `lorU1mom Λ := Lp.compMeasurePreserving (TvM Λ⁻¹) (measure-preservation of
  TvM Λ⁻¹)` with `lorU1mom_isometry` (`Lp.isometry_compMeasurePreserving`) and
  `lorU1mom_mul` (lorU1mom (Λ1Λ2) g = lorU1mom Λ1 (lorU1mom Λ2 g)).

Technical notes for later stages: this Mathlib's `MeasurePreserving` has
fields `measurable`/`map_eq` (no `map_preserves`), and the a.e.-composition
bridge for the multiplicativity proof goes through
`MeasureTheory.ae_of_ae_map` (needs only `AEMeasurable` of the transport map,
no measurability of the functions); function equalities enter the a.e. chain
as typed `Filter.Eventually.of_forall (congrFun h)` haves so the filter stays
pinned. `lorU1mom_mul` exceeds the default heartbeat budget (the repeated
`↑↑`-coercion elaborations over the Lp/WithLp machinery); the file-wide
`maxHeartbeats 4000000` in YMFock.lean covers it.

Unit block landed (all nine results audit [propext, Classical.choice,
Quot.sound]): `Tv_one`, `TvM_one` (`TvM 1 = id` via `Matrix.one_mulVec` +
`Fin.cons_succ`, not via `TvM_comp`), `lorU1mom_one` (pointwise, needs the
`have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := by simp` rewrite inside the
coeFn chain), `lorU1mom_inv_left`/`lorU1mom_inv_right` (cancellation both ways
through `TvM Λ⁻¹ ∘ TvM Λ = TvM (Λ⁻¹ * Λ)` / `TvM Λ ∘ TvM Λ⁻¹ = TvM (Λ * Λ⁻¹)`,
`Matrix.nonsing_inv_mul`/`mul_nonsing_inv`, `TvM_one`), `lorU1mom_bijective`
(both directions from the cancellations), `lorU1mom_smul` (ℂ-linearity:
`Lp.coeFn_smul` transported through the measure-preserving `TvM Λ⁻¹` with the
`ae_of_ae_map` pattern; note `rw [hx]` under `c • ·` needs
`simp only [Pi.smul_apply]` first since `(c • F) x` does not reduce
syntactically), and the packaging `lorU1momEquiv : SectorL2 1 ≃ₗᵢ[ℂ] SectorL2 1`
(manual `where`-construction: this Mathlib's `LinearEquiv` carries an explicit
`map_add'` field; `norm_map'` from `Lp.norm_compMeasurePreserving`) with the
function-level `lorU1momEquiv_mul` (composition order: `lorU1momEquiv (Λ1 * Λ2)
g = lorU1momEquiv Λ1 (lorU1momEquiv Λ2 g)`; `LinearEquiv.ofBijective` was
avoided, the equiv's `invFun` is `lorU1mom Λ⁻¹` outright).

Next: translation phases `e^{i a·p}` on `SectorL2 1` and the phase cocycle,
then the Poincare rep packaging for the Wightman structure (8n18 proper), then
8n19/8n20/8n21: general-G Curv, field family, HasMassGap (Δ := 1, M := 2),
B4 assembly, Judge/Solution.lean wiring, comparator run.

### Hilbert12 Judge bridge repair (separate from the 8n18 momentum chain)

`Judge/Hilbert12Bridge.lean` types the current `artinMap` on the adele unit
group `(AdeleRing (𝓞 K) K)ˣ`, so the former zero obstruction does not apply to
`Hilbert12Contract` or `ShtukaReconstructionCore`. `Judge/Hilbert12Emptiness.lean`
now audits only the explicit superseded `LegacyRingHilbert12Contract`, whose
`artinMap` has the adele ring as its domain. Its `artin_eq_one`,
`legacy_rayField_eq_bot`, and `legacyRingHilbert12Contract_empty` results prove
that this old formulation is empty. Both Hilbert12 modules are registered in
the Judge library globs.

Verification: `lake build Judge.Hilbert12Emptiness` succeeds, and `#print axioms`
reports only `[propext, Classical.choice, Quot.sound]` for the three legacy
results. No SICs dependency was added to this project: the checked-out SICs
sources import Mathlib modules absent at the shared Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, and neither Mathlib checkout defines
`NumberField.IdeleGroup`.

### Field-core design charter (session: general-G Curv verified, W1 audited, architecture forced)

The 8 real sorry sites are now exactly: DeepMindYangMills.lean:6878 (root, general G),
DeepMindSUNCompact.lean:2723/2733/2743, Solution.lean:35/44, Challenge.lean:38/48.
W1 (OS reconstruction) and W4 (`generalCurvRecord`, Judge.DeepMindGeneralCurv build EXIT=0)
are closed and axiom-audited. The record's field package was read field-by-field and the
design space is fully charted: commuting designs die on the boost/covariance + Poincare-algebra
identity (H is forced to 0), all-dGamma fields kill the vacuum and fail cross-locality, linear-only
fields cannot reach dGamma in the stress limit, constant or vanishing W2 contradict
(2)-compatibility against uv_two_point_coeff > 0, singular W2 diverges the (2)-integrals, and the
finite-dimensional Schrodinger model fails the symmetric/gapped translation-generator law. The
unique surviving architecture is the Fock free field with Wick-graded fields and the piecewise
cone cutoff in the commutator kernel, built on the landed YMFock layer. The full construction
spec (record-field-by-field, module layout, verification protocol, ~2600-4300 lines) is in the
session scratchpad as `judge-field-core-spec.md`; module seeds: DeepMindFockOneParticle,
DeepMindFockCCR, DeepMindFockDelta, DeepMindFockFields, DeepMindFockStress, DeepMindFockW2,
DeepMindInhabitant, then SUN wiring and Solution/Challenge exact copies.
