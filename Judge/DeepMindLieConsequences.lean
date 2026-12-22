module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieExtract

/-!
# Bridge 13, part 2: consequences of the extracted Lie-algebra bundle

With the bundle of `Judge/DeepMindLieExtract.lean` in hand, this file derives the
next layer of structural facts about a compact simple Lie group `G` and its
extracted Lie algebra `LieCarrier G`:

* `adjG_exp_hom`: the adjoint orbit map `t ↦ Ad (exp (t•X))` is a one-parameter
  homomorphism of linear operators (`expG_add` plus `adjG_mul`);
* `adjG_eq_id_of_central`: a central group element acts trivially on the Lie
  algebra (conjugation identity plus one-parameter uniqueness);
* `expG_mem_center_of_bracket_zero`: if `⁅X, Y⁆ = 0` for every `Y`, then
  `exp (t•X)` is central in `G` for every `t`: the one-parameter subgroup
  centralizes the local exponential block `V` (conjugation identity plus orbit
  constancy), the centralizer of the element is therefore an open subgroup
  (union of open translates), open subgroups are closed, and `G` is connected.

These are the ingredients the Killing-form layer (negative-definiteness via the
center-vanishing argument) builds on.
-/

open DMYangMills Judge.DeepMindLieExtract

namespace Judge.DeepMindLieConsequences

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

/-- The adjoint orbit map along a one-parameter subgroup is multiplicative
(pointwise): `Ad (exp ((s+t)•X)) = Ad (exp (s•X)) ∘ Ad (exp (t•X))`. -/
theorem adjG_exp_hom (X : LieCarrier G) (s t : ℝ) (Z : LieCarrier G) :
    adjG (expG ((s + t) • X)) Z
      = adjG (expG (s • X)) (adjG (expG (t • X)) Z) := by
  rw [expG_add X s t, adjG_mul]

/-- A central element acts trivially on the Lie algebra. If `g` commutes with
every element of `G`, then `exp (t • adj g X) = exp (t • X)` for every `t` by the
conjugation identity, and one-parameter uniqueness forces `adj g X = X`. -/
theorem adjG_eq_id_of_central {g : G} (hg : ∀ h : G, g * h = h * g) (X : LieCarrier G) :
    adjG g X = X := by
  have hexp : ∀ t : ℝ, expG (t • adjG g X) = expG (t • X) := by
    intro t
    have h1 := expG_t_adjoint g X t
    have h2 : g * expG (t • X) * g⁻¹ = expG (t • X) := by
      rw [hg (expG (t • X))]
      simp
    exact h1.symm.trans h2
  exact expG_one_param_unique (X := adjG g X) (Y := X) hexp

/-- If the bracket vanishes against every `Y`, the one-parameter subgroup
`exp (t • X)` centralizes the local exponential block `V`: each `v ∈ V` is
`exp (log v)`, the conjugation identity rewrites `v` as `Ad (exp (t•X)) (log v)`
fixed by orbit constancy, and the resulting fixed-point equation is the
commutation. -/
theorem expG_mul_comm_of_bracket_zero (X : LieCarrier G)
    (h0 : ∀ Y : LieCarrier G, ⁅X, Y⁆ = 0) (t : ℝ) :
    ∀ v ∈ Set.range expG, expG (t • X) * v = v * expG (t • X) := by
  intro v hv
  obtain ⟨Yv, rfl⟩ := Set.mem_range.mp hv
  have h1 := expG_adjoint_conj (expG (t • X)) Yv
  have h2 : adjG (expG (t • X)) Yv = Yv :=
    adjG_exp_smul_eq X Yv (h0 Yv) t
  rw [h2] at h1
  have h3 := congrArg (fun w => w * expG (t • X)) h1
  simp only [mul_assoc, inv_mul_cancel, mul_one] at h3
  exact h3.symm

/-- If the bracket vanishes against every `Y`, then `exp (t•X)` is central in
`G` for every `t`. The centralizer of `exp (t•X)` contains `exp 𝔤 ⊇ V`, an open
neighborhood of the identity, hence is an open subgroup (union of open
translates); open subgroups are closed; and `G` is connected. -/
theorem expG_mem_center_of_bracket_zero (X : LieCarrier G)
    (h0 : ∀ Y : LieCarrier G, ⁅X, Y⁆ = 0) (t : ℝ) : expG (t • X) ∈ Subgroup.center G := by
  obtain ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, _, _, hexlog, _⟩ :=
    expG_local_homeo (G := G)
  set K := Subgroup.centralizer {expG (t • X)} with hK
  have hKV : (V : Set G) ⊆ (K : Set G) := fun v hv =>
    Subgroup.mem_centralizer_iff.mpr fun c hc => by
      simp only [Set.mem_singleton_iff] at hc
      subst hc
      exact expG_mul_comm_of_bracket_zero X h0 t v (Set.mem_range.mpr ⟨logG v, hexlog v hv⟩)
  have hKopen : IsOpen (K : Set G) := by
    refine isOpen_iff_forall_mem_open.mpr fun k hk => ?_
    refine ⟨(fun v => k * v) '' (V : Set G), ?_, ?_, ⟨1, h1V, by simp⟩⟩
    · rintro w ⟨v, hv, rfl⟩
      exact K.mul_mem hk (hKV hv)
    · have himg : (fun v : G => k * v) '' (V : Set G)
          = (fun w : G => k⁻¹ * w) ⁻¹' (V : Set G) := by
        ext w
        simp [Set.mem_preimage]
      rw [himg]
      exact (continuous_mul_left k⁻¹).isOpen_preimage V hVopen
  have hKclosed : IsClosed (K : Set G) := Subgroup.isClosed_of_isOpen K hKopen
  have hKuniv : ∀ a : G, a ∈ K := by
    by_cases hc : ((K : Set G)ᶜ) = ∅
    · intro a
      by_contra hna
      have hz : a ∈ ((K : Set G)ᶜ : Set G) := Set.mem_compl hna
      rw [hc] at hz
      exact hz
    · exfalso
      obtain ⟨-, hpre⟩ := hG.is_connected
      have hcover : (Set.univ : Set G) ⊆ (K : Set G) ∪ (K : Set G)ᶜ := fun z _ => by simp
      have hn1 : ((Set.univ : Set G) ∩ (K : Set G)).Nonempty :=
        ⟨1, Set.mem_univ _, Subgroup.one_mem K⟩
      have hn2 : ((Set.univ : Set G) ∩ (K : Set G)ᶜ).Nonempty := by
        rw [Set.univ_inter]
        exact Set.nonempty_iff_ne_empty.mpr hc
      obtain ⟨z, -, hz2, hz3⟩ :=
        hpre (K : Set G) (K : Set G)ᶜ hKopen hKclosed.isOpen_compl hcover hn1 hn2
      exact hz3 hz2
  exact Subgroup.mem_center_iff.mpr fun g =>
    (Subgroup.mem_centralizer_iff.mp (hKuniv g) (expG (t • X))
      (Set.mem_singleton (expG (t • X)))).symm

end Judge.DeepMindLieConsequences
