module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieConsequences

/-!
# Bridge 13, part 3: separation and center topology of the extracted group

With the Lie-algebra bundle and its consequences in hand, this file derives the
topological separation properties of the compact simple group `G` from its own
local exponential chart:

* `instT2SpaceG`: `G` is Hausdorff. The witness is the judge's local homeo
  block: given `x ≠ 1`, either `x` misses the open block `V` (which is then a
  neighborhood of `1` avoiding `x`), or `x ∈ V`, in which case `x = expG u`
  with `u := logG x ≠ 0` and the punctured open set `{y | y ≠ u}` inside the
  carrier charts a neighborhood of `1 = expG 0` avoiding `x` (any preimage
  `y` of `x` in the block satisfies `y = logG x = u`, so it cannot lie in the
  punctured set). Mathlib's `IsTopologicalGroup.t2Space_of_one_sep` upgrades
  this one-point separation at the identity to `T2Space G`.
* `isOpen_of_contains_isOpen_nbhd_one`: a subgroup containing an open
  neighborhood of the identity is open (union of open left translates).
* `eq_top_of_isOpen`: an open subgroup of the connected group `G` is `⊤`
  (open subgroups are closed, and a connected space has no nontrivial
  clopen subset).
* `mem_center_of_ker_adj`: an element acting trivially on the Lie algebra is
  central: the centralizer of `g` contains `expG '' V` (the conjugation
  identity with `adjG g X = X`), hence is an open subgroup, hence closed,
  hence everything by connectedness.
* `instDiscreteTopologyCenter`: the center of `G` is discrete (finite by the
  judge's `finite_center`, and finite subsets of a `T1Space` are discrete).

These are the inputs the Haar-measure and Killing-form layers build on.
-/

open DMYangMills Judge.DeepMindLieExtract

namespace Judge.DeepMindLieTopology

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

/-- A subgroup of `G` containing an open neighborhood of the identity is open:
every point's left translate of the neighborhood lies inside the subgroup. -/
theorem isOpen_of_contains_isOpen_nbhd_one (K : Subgroup G) (V : Set G)
    (hVopen : IsOpen V) (h1V : (1 : G) ∈ V) (hsub : ∀ v ∈ V, (v : G) ∈ K) :
    IsOpen (K : Set G) := by
  refine isOpen_iff_forall_mem_open.mpr fun k hk => ?_
  refine ⟨(fun v => k * v) '' V, ?_, ?_, ⟨1, h1V, by simp⟩⟩
  · rintro w ⟨v, hv, rfl⟩
    exact K.mul_mem hk (hsub v hv)
  · have himg : (fun v : G => k * v) '' V = (fun w : G => k⁻¹ * w) ⁻¹' V := by
      ext w
      simp [Set.mem_preimage]
    rw [himg]
    exact (continuous_mul_left k⁻¹).isOpen_preimage V hVopen

/-- An open subgroup of the connected group `G` is everything: open subgroups
are closed, and `G` has no nontrivial clopen subset. -/
theorem eq_top_of_isOpen (K : Subgroup G) (hopen : IsOpen (K : Set G)) : K = ⊤ := by
  by_cases hc : ((K : Set G)ᶜ) = ∅
  · rw [Subgroup.eq_top_iff']
    intro a
    by_contra hna
    have hz : a ∈ ((K : Set G)ᶜ) := Set.mem_compl hna
    rw [hc] at hz
    exact hz
  · exfalso
    obtain ⟨-, hpre⟩ := hG.is_connected
    have hclosed : IsClosed (K : Set G) := Subgroup.isClosed_of_isOpen K hopen
    have hcover : (Set.univ : Set G) ⊆ (K : Set G) ∪ (K : Set G)ᶜ := fun z _ => by simp
    have hn1 : ((Set.univ : Set G) ∩ (K : Set G)).Nonempty :=
      ⟨1, Set.mem_univ _, K.one_mem⟩
    have hn2 : ((Set.univ : Set G) ∩ (K : Set G)ᶜ).Nonempty := by
      rw [Set.univ_inter]
      exact Set.nonempty_iff_ne_empty.mpr hc
    obtain ⟨z, -, hz2, hz3⟩ :=
      hpre (K : Set G) (K : Set G)ᶜ hopen hclosed.isOpen_compl hcover hn1 hn2
    exact hz3 hz2

/-- `G` is Hausdorff, from its own local exponential chart. -/
instance instT2SpaceG : T2Space G := by
  obtain ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, hContLog, hlogexp, hexplog, hnhds⟩ :=
    expG_local_homeo (G := G)
  have hsurj := hBij.surjOn
  refine IsTopologicalGroup.t2Space_of_one_sep fun x hx => ?_
  by_cases hxV : x ∈ V
  · -- the chart case: `x = expG u` with `u = logG x ≠ 0`; the punctured open
    -- set `{y | y ≠ u}` charts a neighborhood of `1` avoiding `x`
    obtain ⟨u, huU, hux⟩ := hsurj hxV
    have hu : logG x = u := by
      rw [← hux]
      exact hlogexp u huU
    have hune : u ≠ 0 := by
      intro h0
      exact hx (by rw [← hux, h0, expG_zero])
    have h0u : (0 : LieCarrier G) ≠ u := fun h0 => hune h0.symm
    refine ⟨expG '' (U ∩ {y : LieCarrier G | y ≠ u}), ?_, ?_⟩
    · have h := hnhds h0U isOpen_ne h0u
      rw [expG_zero] at h
      exact h
    · intro hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      refine hy.2 ?_
      rw [← hyx] at hu
      rw [hlogexp y hy.1] at hu
      exact hu
  · -- outside the block, `V` itself separates
    exact ⟨V, hVopen.mem_nhds h1V, hxV⟩

/-- An element acting trivially on the Lie algebra is central: its centralizer
contains the open exponential block, hence is open, hence closed, hence all of
the connected group `G`. -/
theorem mem_center_of_ker_adj {g : G} (hid : ∀ X : LieCarrier G, adjG g X = X) :
    g ∈ Subgroup.center G := by
  obtain ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, hContLog, hlogexp, hexplog, hnhds⟩ :=
    expG_local_homeo (G := G)
  set K := Subgroup.centralizer {g} with hK
  have hKV : (V : Set G) ⊆ (K : Set G) := fun v hv => by
    refine Subgroup.mem_centralizer_iff.mpr fun c hc => ?_
    simp only [Set.mem_singleton_iff] at hc
    rw [hc]
    rw [← hexplog v hv]
    have h1 : g * expG (logG v) * g⁻¹ = expG (logG v) := by
      rw [← expG_adjoint_conj g (logG v), hid (logG v)]
    have h2 := congrArg (fun w => w * g) h1
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h2
    exact h2
  have hKopen : IsOpen (K : Set G) :=
    isOpen_of_contains_isOpen_nbhd_one K V hVopen h1V (fun v hv => hKV hv)
  have hKtop := eq_top_of_isOpen K hKopen
  refine Subgroup.mem_center_iff.mpr fun h => ?_
  have hmem : h ∈ K := by
    rw [hKtop]
    exact Subgroup.mem_top h
  exact (Subgroup.mem_centralizer_iff.mp hmem g (Set.mem_singleton g)).symm

/-- The center of `G` is discrete: it is finite (judge's `finite_center`) and
finite subsets of a `T1Space` are discrete. -/
instance instDiscreteTopologyCenter : DiscreteTopology (Subgroup.center G) := by
  haveI : Finite (Subgroup.center G) := hG.finite_center
  exact Finite.instDiscreteTopology

end Judge.DeepMindLieTopology
