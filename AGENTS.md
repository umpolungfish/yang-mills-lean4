# yang-mills-lean4 wiring state (read before any Judge work)

This file is the persistent working state for discharging the Judge sorries.
Update it as blocks land. Do not delete it.

## What is DONE and kernel-confirmed

- Imscribing closure is complete: `lake build Imscribing.YangMills.SUClosure
  Imscribing.YangMills.UnifiedClosure Imscribing.YangMills.ContinuumClosure`
  green (8067 jobs). `#print axioms` for
  `Imscribing.YangMills.UnifiedClosure.unified_clay_yang_mills` and
  `Imscribing.TrilatticeYM.clay_ym_unconditional_closure` and the SUClosure
  theorems: only `propext, Classical.choice, Quot.sound`.
  `ClayYangMillsMassGap4D N hN` is proved, sorry-free.
- `suNCurvRecordH : CurvaturePolynomialAlgebra (SUN N)` in
  `Judge/DeepMindSUNCurv.lean` builds green (v1 build).
- Comparator (`judge.json`): judges only
  `Judge.Solution.yang_mills_existence_and_mass_gap` and
  `Judge.Solution.yang_mills_sun_mass_gap`, permitted axioms = the standard
  three, no statement hashes pinned. Solution statements already match
  Challenge verbatim.

## The only viable route (decided after exhaustive analysis)

Judge sorry sites: 6451 (ROOT 1, `osterwalder_schrader_reconstruction`),
6472 (ROOT 2, general G), SUNCompact 2720/2730/2740, Challenge 38/48,
Solution 27/36.

The smeared_field block of `WightmanQuantumYangMills` (complex-linear in P,
faithful on the vacuum for every P != 0, covariant under `Curv.transform`,
local) cannot be built by:
- pointwise weights `O_{P,f} = ∫ f w_P φ` (translation covariance forces w_P
  constant given the record's `(g·f)(y) = f(Λ⁻¹(y−a))` convention);
- wave design `a†(𝓕⁻f · c_P)` on symmetric Fock (needs an equivariant family
  in L²(shell) realizing the transform rep; the shell pullback rep is unitary,
  the Lorentz 2-tensor rep forced by `transformLie_F` + `tr_F_sq_def` +
  `F_nonzero` is non-unitarizable, so no such family exists);
- any faithful complex-linear label intertwiner into (ℋ, U) (would unitarize
  the 2-tensor subrep; impossible for noncompact Lorentz).

The label-dependence must flow through the Schwinger kernel:
`schwinger n ops x` is label-indexed and `os1_euclidean_invariance` transforms
labels via `Curv.transform` inside the kernel. So ROOT 1 (the full OS-II
reconstruction) plus a label-faithful Judge-OS-record inhabitant is the route.
Wilson block is FREE: `wilson_operator := fun γ χ _ => χ.toFun 1 • ψ`
satisfies all six wilson laws by scalar commutation.

## Already built (compiling, do not redo)

- Judge OS record E0'-E4 + AF + Hermitian + permutation symmetry
  (`OsterwalderSchraderYangMills`, DeepMindYangMills.lean ~2707).
- GNS pre-Hilbert space, Gram identity, vacuum (stage 8n7, in Judge file).
- OS contraction semigroup + generator with mass gap (8n13,
  `osHSemigroup_generator`).
- Imscribing Nelson machinery: `nelson_global_unitary_group`
  (PoincareUnitaryReconstruction.lean:517), exp-series group laws.
- Transport layers: DeepMindFields (fieldOpRaw tempered/covariant/local,
  dmSmearedFields), DeepMindBridges (hamDomainOf, hamiltonianMap, dmNormGap,
  dmHasMassGapConjuncts), DeepMindPoincare, DeepMindSemigroup
  (dmEnergyNonneg, dmVacuumUnique, dmSpectralCondition_of_strict),
  DeepMindJointDomain (jointDomain + joint generators), DeepMindSmoothDomain
  (smoothDomain = ⨅ momTower), DeepMindSpectral, DeepMindAssembly stages
  A/B/C1 (dmPoincareRep, ClaySpec bridge, nelsonMomentum).

## Remaining build items (in order)

1. ROOT 1 core: Poincaré rep on osH (E1 + reflection positivity, Nelson
   route, use `nelson_global_unitary_group` skeleton); locality of
   reconstructed fields (E3 + spacelike exchange); spectral condition;
   field structure with local_field_form defined by clause [5];
   AF/OPE transport from `os_short_distance_asymptotic_freedom`.
2. Judge-OS-record inhabitant for `(SUN N, suNCurvRecordH N)` from Imscribing
   lattice/iid data: faithful label assignment P ↦ observable, then E0',
   E1-with-label-transform, E2 mixed + Hermitian, E3, E4, AF verification.
3. Solution.lean wiring: Solution:36 from ROOT 1 + item 2.
4. Solution:27 needs the general-G Curv (root-theoretic su2_triple + integral
   Casimir for arbitrary compact simple G): separate development, do last.

## Hard rules (restated, non-negotiable)

- No sorry insertions, ever. A sorry'd fix is a failure.
- No commits or pushes without explicit owner authorization. No commit
  trailers of any kind.
- Builds: `cd /home/mrnob0dy666/imsgct/yang-mills-lean4 && nohup timeout 2800
  lake build <targets> > /tmp/<log>.log 2>&1 &` then read the log.
- Use ripgrep, not grep. No em-dashes in anything written.
- Report claims at full strength; never claim verified without the build log
  in the transcript.
