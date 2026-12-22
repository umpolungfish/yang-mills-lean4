module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieBracket

/-!
# Bridge 13, part 7: the Killing form, negative definiteness, and Schur proportionality

With the `Ad(G)`-invariant positive-definite inner product `avForm` and its
bracket-invariance relation `avForm ⁅C, A⁆ B + avForm A ⁅C, B⁆ = 0` in place,
this file establishes the core Killing-form properties for any compact simple
Lie group `G`:

* `killingForm`: `κ(X, Y) = Tr(ad X ∘ ad Y)` on `LieCarrier G`;
* `LieIP G` and `avONB G`: an inner-product-space synonym wrapping `avForm` and
  a standard orthonormal basis `e : Fin d → LieCarrier G`;
* `killingForm_eq_neg_sum`: `κ(X, Y) = - ∑ i, avForm ⁅X, e i⁆ ⁅Y, e i⁆`, giving
  symmetry (`killingForm_symm`) and negative semidefiniteness (`killingForm_nonpos`);
* `killingForm_adInvariant` & `killingForm_skew_ad`: `Ad(G)`-invariance and
  infinitesimal `ad`-skew-symmetry;
* `eq_zero_of_forall_bracket_zero` & `killingForm_neg_def`: the center of
  `LieCarrier G` is `{0}` (otherwise `t ↦ exp(t•X)` embeds `ℕ` injectively into
  the finite center `Subgroup.center G`), so `κ` is strictly negative definite;
* `exists_killingForm_eq_neg_mul_avForm`: Schur proportionality — minimization of
  `X ↦ κ(X, X)` on the `avForm`-unit sphere produces a nonzero `κ`-eigenvector
  `u₀` with `κ(u₀, Y) = -μ · avForm u₀ Y` (`μ > 0`), the eigenspace `E` is a
  nonzero `Ad(G)`-invariant ideal, simplicity forces `N := closure(exp '' E) = ⊤`
  so `E⊥` is central hence `{0}`, yielding `κ(X, Y) = -μ · avForm X Y` everywhere.
-/

open DMYangMills Judge.DeepMindLieExtract Judge.DeepMindLieConsequences
  Judge.DeepMindLieTopology Judge.DeepMindLieAdCont Judge.DeepMindLieHaar
  Judge.DeepMindLieBracket
open scoped InnerProductSpace

namespace Judge.DeepMindLieKilling

set_option maxHeartbeats 2000000

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

/-! ### Additive-structure transport lemmas -/

section Tools

/-- The carrier's LieRing zero agrees with its normed-space zero. -/
private theorem zero_agree :
    (instLieRingCarrier G).toAddCommGroup.zero
      = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero := by
  have hza : (instLieRingCarrier G).toAddCommGroup.add
      (instLieRingCarrier G).toAddCommGroup.zero
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
    = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero :=
    (instLieRingCarrier G).toAddCommGroup.zero_add _
  have hz2 : (instNormedAddCommGroupCarrier G).toAddCommGroup.add
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
      (instNormedAddCommGroupCarrier G).toAddCommGroup.zero
    = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero :=
    (instNormedAddCommGroupCarrier G).toAddCommGroup.add_zero _
  exact add_right_cancel_iff.mp
    (((carrier_add_agree _ _).symm.trans hza).trans hz2.symm)

theorem add_lie9 (X Y Z : LieCarrier G) : ⁅X + Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ := by
  have e1 : X + Y = (instLieRingCarrier G).toAddCommGroup.add X Y :=
    (carrier_add_agree X Y).symm
  have e2 : (instLieRingCarrier G).toAddCommGroup.add ⁅X, Z⁆ ⁅Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ :=
    carrier_add_agree ⁅X, Z⁆ ⁅Y, Z⁆
  rw [e1, ← e2]
  exact (instLieRingCarrier G).add_lie X Y Z

theorem lie_add9 (X Y Z : LieCarrier G) : ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ := by
  have e1 : Y + Z = (instLieRingCarrier G).toAddCommGroup.add Y Z :=
    (carrier_add_agree Y Z).symm
  have e2 : (instLieRingCarrier G).toAddCommGroup.add ⁅X, Y⁆ ⁅X, Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ :=
    carrier_add_agree ⁅X, Y⁆ ⁅X, Z⁆
  rw [e1, ← e2]
  exact (instLieRingCarrier G).lie_add X Y Z

theorem lie_zero_carrier (X : LieCarrier G) : ⁅X, (0 : LieCarrier G)⁆ = 0 := by
  have h1 : (0 : LieCarrier G) = (0 : ℝ) • X := (zero_smul (M₀ := ℝ) (m := X)).symm
  rw [h1, carrier_lie_smul_right, zero_smul, zero_smul]

theorem zero_lie_carrier (X : LieCarrier G) : ⁅(0 : LieCarrier G), X⁆ = 0 := by
  have h1 : (0 : LieCarrier G) = (0 : ℝ) • X := (zero_smul (M₀ := ℝ) (m := X)).symm
  rw [h1, carrier_lie_smul_left, zero_smul, zero_smul]

/-- The carrier's LieRing negation agrees with its normed-space negation. -/
private theorem carrier_neg_agree (Z : LieCarrier G) :
    (instLieRingCarrier G).toAddCommGroup.neg Z = -Z := by
  have hlr : (instLieRingCarrier G).toAddCommGroup.add
      ((instLieRingCarrier G).toAddCommGroup.neg Z) Z
    = (instLieRingCarrier G).toAddCommGroup.zero :=
    (instLieRingCarrier G).toAddCommGroup.neg_add_cancel Z
  rw [carrier_add_agree, zero_agree] at hlr
  have h2 : (instNormedAddCommGroupCarrier G).toAddCommGroup.add (-Z) Z
    = (instNormedAddCommGroupCarrier G).toAddCommGroup.zero :=
    (instNormedAddCommGroupCarrier G).toAddCommGroup.neg_add_cancel Z
  rw [← h2] at hlr
  exact add_right_cancel hlr

/-- Bracket skew-symmetry stated with the ambient normed-group negation. -/
theorem lie_skew_carrier (X Y : LieCarrier G) : ⁅X, Y⁆ = -⁅Y, X⁆ := by
  have h := lie_skew (L := LieCarrier G) X Y
  rw [carrier_neg_agree] at h
  exact h.symm

/-- `⁅X, X⁆ = 0`: skew-symmetry plus positive definiteness of `avForm`. -/
theorem carrier_lie_self (X : LieCarrier G) : ⁅X, X⁆ = 0 := by
  by_contra hne
  have hskew := lie_skew_carrier X X
  have hpos : 0 < avForm (G := G) ⁅X, X⁆ ⁅X, X⁆ := avForm_posDef (G := G) hne
  have hneg : avForm (G := G) ⁅X, X⁆ ⁅X, X⁆ ≤ 0 := by
    have h1 : avForm (G := G) ⁅X, X⁆ ⁅X, X⁆
        = avForm (G := G) ⁅X, X⁆ (-(⁅X, X⁆)) := congrArg (avForm (G := G) ⁅X, X⁆) hskew
    rw [h1, ← neg_one_smul (R := ℝ), avForm_smul_right (G := G) (-1 : ℝ) ⁅X, X⁆ ⁅X, X⁆]
    linarith
  linarith

/-- Real-linearity of the bracket in a negated second argument. -/
theorem carrier_lie_neg_right (X Y : LieCarrier G) : ⁅X, -Y⁆ = -⁅X, Y⁆ := by
  have h1 : -Y = (-1 : ℝ) • Y := (neg_one_smul (R := ℝ) Y).symm
  rw [h1, carrier_lie_smul_right (-1 : ℝ) X Y, neg_one_smul]

/-- Real-linearity of the bracket in a negated first argument. -/
theorem carrier_neg_lie (X Y : LieCarrier G) : ⁅-X, Y⁆ = -⁅X, Y⁆ := by
  have h1 : -X = (-1 : ℝ) • X := (neg_one_smul (R := ℝ) X).symm
  rw [h1, carrier_lie_smul_left (-1 : ℝ) X Y, neg_one_smul]

/-- Bracket distributes over subtraction in the first argument. -/
theorem carrier_sub_lie (X Y Z : LieCarrier G) : ⁅X - Y, Z⁆ = ⁅X, Z⁆ - ⁅Y, Z⁆ := by
  have h1 : X - Y = X + (-Y) := sub_eq_add_neg X Y
  rw [h1, add_lie9 X (-Y) Z, carrier_neg_lie Y Z]
  exact (sub_eq_add_neg ⁅X, Z⁆ ⁅Y, Z⁆).symm

/-- Bracket distributes over subtraction in the second argument. -/
theorem carrier_lie_sub (X Y Z : LieCarrier G) : ⁅X, Y - Z⁆ = ⁅X, Y⁆ - ⁅X, Z⁆ := by
  have h1 : Y - Z = Y + (-Z) := sub_eq_add_neg Y Z
  rw [h1, lie_add9 X Y (-Z), carrier_lie_neg_right X Z]
  exact (sub_eq_add_neg ⁅X, Y⁆ ⁅X, Z⁆).symm

theorem avForm_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → LieCarrier G) (Z : LieCarrier G) :
    avForm (G := G) (∑ i ∈ s, c i • f i) Z = ∑ i ∈ s, c i * avForm (G := G) (f i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_smul] using avForm_smul_left (G := G) (0 : ℝ) 0 Z
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [avForm_add_left, avForm_smul_left, ih]

theorem avForm_sum_smul_right {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → LieCarrier G) (Z : LieCarrier G) :
    avForm (G := G) Z (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * avForm (G := G) Z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_smul] using avForm_smul_right (G := G) (0 : ℝ) Z 0
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [avForm_add_right, avForm_smul_right, ih]

theorem lie_sum_smul_right (X : LieCarrier G) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → LieCarrier G) : ⁅X, ∑ i ∈ s, c i • f i⁆ = ∑ i ∈ s, c i • ⁅X, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_zero_carrier]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lie_add9, carrier_lie_smul_right, ih]

/-- Bilinearity collapses a product of two bracket-sums into a double sum. -/
private theorem avForm_double_bracket_sum (X Y : LieCarrier G) {ι κ : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → LieCarrier G) (t : Finset κ) (d : κ → ℝ)
    (h : κ → LieCarrier G) :
    avForm (G := G) (∑ i ∈ s, c i • ⁅X, f i⁆) (∑ k ∈ t, d k • ⁅Y, h k⁆)
      = ∑ i ∈ s, ∑ k ∈ t, c i * d k * avForm (G := G) ⁅X, f i⁆ ⁅Y, h k⁆ := by
  rw [avForm_sum_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avForm_sum_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Orthonormality collapses `∑ k ∑ i, S j k i * A j k` to the diagonal term `A j j`. -/
private theorem hreindex_core {d : ℕ} (S : Fin d → Fin d → Fin d → ℝ)
    (A : Fin d → Fin d → ℝ) (j : Fin d)
    (hkey : ∀ k : Fin d, ∑ i : Fin d, S j k i = if j = k then 1 else 0) :
    ∑ k : Fin d, ∑ i : Fin d, S j k i * A j k = A j j := by
  have hpull : ∀ k : Fin d, ∑ i : Fin d, S j k i * A j k
      = (∑ i : Fin d, S j k i) * A j k := by
    intro k
    rw [← Finset.sum_mul]
  trans ∑ k : Fin d, (∑ i : Fin d, S j k i) * A j k
  · exact Finset.sum_congr rfl fun k _ => hpull k
  · refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro b _ hb
      rw [hkey b, if_neg (Ne.symm hb), zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
    · rw [hkey j, if_pos rfl, one_mul]

end Tools

/-! ### Definition of the Killing form -/

section KillingDef

/-- The adjoint endomorphism `Y ↦ ⁅X, Y⁆` as a real-linear map for the ambient
normed-space structure on `LieCarrier G`. -/
private noncomputable def adEndoCarrier (X : LieCarrier G) : LieCarrier G →ₗ[ℝ] LieCarrier G where
  toFun Y := ⁅X, Y⁆
  map_add' Y Z := lie_add9 X Y Z
  map_smul' t Y := carrier_lie_smul_right t X Y

/-- The Killing form `κ(X, Y) = Tr(ad X ∘ ad Y)` on the extracted Lie algebra. -/
noncomputable def killingForm (X Y : LieCarrier G) : ℝ :=
  LinearMap.trace ℝ (LieCarrier G) ((adEndoCarrier X).comp (adEndoCarrier Y))

end KillingDef

/-! ### Inner-product synonym `LieIP G` for `avForm` and orthonormal basis `avONB` -/

section AveragedHilbert

/-- Type synonym for `LieCarrier G` equipped with the Haar-averaged inner product
`avForm`, kept separate from the bundle's `NormedAddCommGroup` on `LieCarrier G`. -/
def LieIP (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] : Type :=
  LieCarrier G

noncomputable instance instAddCommGroupLieIP
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    AddCommGroup (LieIP G) :=
  inferInstanceAs (AddCommGroup (LieCarrier G))

noncomputable instance instModuleLieIP
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    Module ℝ (LieIP G) :=
  inferInstanceAs (Module ℝ (LieCarrier G))

noncomputable instance instFiniteDimensionalLieIP
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    FiniteDimensional ℝ (LieIP G) :=
  inferInstanceAs (FiniteDimensional ℝ (LieCarrier G))

theorem avForm_zero_left (Y : LieCarrier G) : avForm (0 : LieCarrier G) Y = 0 := by
  simpa [zero_smul] using avForm_smul_left (G := G) (0 : ℝ) 0 Y

theorem avForm_zero_right (X : LieCarrier G) : avForm X (0 : LieCarrier G) = 0 := by
  simpa [zero_smul] using avForm_smul_right (G := G) (0 : ℝ) X 0

theorem avForm_nonneg (X : LieCarrier G) : 0 ≤ avForm X X := by
  by_cases hX : X = 0
  · subst hX; rw [avForm_zero_left]
  · exact (avForm_posDef (G := G) hX).le

/-- The `InnerProductSpace.Core` on `LieIP G` induced by `avForm`. -/
noncomputable def avCore (G : Type*) [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G] :
    InnerProductSpace.Core ℝ (LieIP G) where
  inner X Y := avForm (G := G) X Y
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    exact avForm_symm (G := G) Y X
  re_inner_nonneg X := by
    show 0 ≤ RCLike.re (avForm (G := G) X X)
    simp only [RCLike.re_to_real]
    exact avForm_nonneg (G := G) X
  add_left X Y Z := avForm_add_left (G := G) X Y Z
  smul_left X Y r := avForm_smul_left (G := G) r X Y
  definite X h := by
    by_contra hX
    exact absurd h (ne_of_gt (avForm_posDef (G := G) hX))

noncomputable instance instNormedAddCommGroupLieIP
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    NormedAddCommGroup (LieIP G) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (LieIP G) _ _ _ (avCore G)

noncomputable instance instInnerProductSpaceLieIP
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    InnerProductSpace ℝ (LieIP G) :=
  InnerProductSpace.ofCore (avCore G).toCore

theorem avForm_inner_eq (X Y : LieIP G) : ⟪X, Y⟫_ℝ = avForm (G := G) X Y := rfl

theorem finrank_lieIP_eq :
    Module.finrank ℝ (LieIP G) = Module.finrank ℝ (LieCarrier G) := rfl

theorem finrank_lieIP_pos : 0 < Module.finrank ℝ (LieIP G) := by
  rw [finrank_lieIP_eq]
  exact lt_trans zero_lt_one (finrank_lie_gt_one (G := G))

/-- Standard orthonormal basis of `LieIP G` for `avForm`. -/
noncomputable def avONB (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    OrthonormalBasis (Fin (Module.finrank ℝ (LieIP G))) ℝ (LieIP G) :=
  stdOrthonormalBasis ℝ (LieIP G)

theorem avONB_orthonormal :
    Orthonormal ℝ (fun i : Fin (Module.finrank ℝ (LieIP G)) => (avONB G i : LieIP G)) :=
  (avONB G).orthonormal

theorem avONB_delta (i j : Fin (Module.finrank ℝ (LieIP G))) :
    avForm (G := G) (avONB G i) (avONB G j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (avONB_orthonormal (G := G)) i j

theorem avONB_expansion (X : LieCarrier G) :
    ∑ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) (avONB G i) X • (avONB G i : LieCarrier G) = X := by
  simpa [avForm_inner_eq] using (avONB G).sum_repr' (X : LieIP G)

theorem avONB_parseval (X Y : LieCarrier G) :
    avForm (G := G) X Y =
      ∑ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) (avONB G i) X * avForm (G := G) (avONB G i) Y := by
  calc avForm (G := G) X Y
      = avForm (G := G) (∑ i, avForm (G := G) (avONB G i) X • (avONB G i : LieCarrier G)) Y := by
          rw [avONB_expansion]
    _ = ∑ i, avForm (G := G) (avONB G i) X * avForm (G := G) (avONB G i) Y :=
          avForm_sum_smul_left Finset.univ
            (fun i => avForm (G := G) (avONB G i) X)
            (fun i => (avONB G i : LieCarrier G)) Y

theorem avONB_coord_eq (i : Fin (Module.finrank ℝ (LieIP G))) (X : LieCarrier G) :
    (avONB G).toBasis.repr (X : LieIP G) i = avForm (G := G) (avONB G i) X := by
  have hcoe : ∀ j, (avONB G).toBasis j = avONB G j := fun j => by
    simp [OrthonormalBasis.coe_toBasis]
  have hexp : ∑ j : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) (avONB G j) X • (avONB G).toBasis j = (X : LieIP G) := by
    simp_rw [hcoe]
    exact avONB_expansion X
  nth_rw 1 [← hexp]
  rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp [Finset.sum_ite_eq']

theorem trace_eq_sum_avONB (F : LieCarrier G →ₗ[ℝ] LieCarrier G) :
    LinearMap.trace ℝ (LieCarrier G) F =
      ∑ i : Fin (Module.finrank ℝ (LieIP G)), avForm (G := G) (avONB G i) (F (avONB G i)) := by
  let F_ip : LieIP G →ₗ[ℝ] LieIP G := F
  have htr : LinearMap.trace ℝ (LieCarrier G) F = LinearMap.trace ℝ (LieIP G) F_ip := rfl
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ (avONB G).toBasis F_ip]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, avONB_coord_eq]
  have hcoe : (avONB G).toBasis i = avONB G i := by simp [OrthonormalBasis.coe_toBasis]
  rw [hcoe]
  rfl

end AveragedHilbert

/-! ### Killing form identities, invariance, and negative definiteness -/

section KillingProperties

/-- Trace formula for the Killing form in terms of `avONB G`:
`κ(X, Y) = - ∑ i, avForm ⁅X, e i⁆ ⁅Y, e i⁆`. -/
theorem killingForm_eq_neg_sum (X Y : LieCarrier G) :
    killingForm X Y =
      - ∑ i : Fin (Module.finrank ℝ (LieIP G)),
          avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆ := by
  unfold killingForm
  rw [trace_eq_sum_avONB]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hskew := avForm_bracket_invariance X (avONB G i : LieCarrier G) ⁅Y, (avONB G i : LieCarrier G)⁆
  change avForm (G := G) (avONB G i) ⁅X, ⁅Y, (avONB G i : LieCarrier G)⁆⁆ =
    - avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆
  linarith

theorem killingForm_symm (X Y : LieCarrier G) :
    killingForm X Y = killingForm Y X := by
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => avForm_symm _ _

theorem killingForm_self_eq_neg_sum (X : LieCarrier G) :
    killingForm X X =
      - ∑ i : Fin (Module.finrank ℝ (LieIP G)),
          avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅X, (avONB G i : LieCarrier G)⁆ :=
  killingForm_eq_neg_sum X X

theorem killingForm_add_left (X₁ X₂ Y : LieCarrier G) :
    killingForm (X₁ + X₂) Y = killingForm X₁ Y + killingForm X₂ Y := by
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum, killingForm_eq_neg_sum]
  have hper : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X₁ + X₂, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆
        = avForm (G := G) ⁅X₁, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆
          + avForm (G := G) ⁅X₂, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆ :=
    fun i => by rw [add_lie9, avForm_add_left]
  rw [Finset.sum_congr rfl (fun i _ => hper i), Finset.sum_add_distrib]
  ring

theorem killingForm_add_right (X Y₁ Y₂ : LieCarrier G) :
    killingForm X (Y₁ + Y₂) = killingForm X Y₁ + killingForm X Y₂ := by
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum, killingForm_eq_neg_sum]
  have hper : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y₁ + Y₂, (avONB G i : LieCarrier G)⁆
        = avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y₁, (avONB G i : LieCarrier G)⁆
          + avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y₂, (avONB G i : LieCarrier G)⁆ :=
    fun i => by rw [add_lie9, avForm_add_right]
  rw [Finset.sum_congr rfl (fun i _ => hper i), Finset.sum_add_distrib]
  ring

theorem killingForm_smul_left (c : ℝ) (X Y : LieCarrier G) :
    killingForm (c • X) Y = c * killingForm X Y := by
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum]
  have hper : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅c • X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆
        = c * avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆ :=
    fun i => by rw [carrier_lie_smul_left, avForm_smul_left]
  rw [Finset.sum_congr rfl (fun i _ => hper i), mul_neg, Finset.mul_sum]

theorem killingForm_smul_right (c : ℝ) (X Y : LieCarrier G) :
    killingForm X (c • Y) = c * killingForm X Y := by
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum]
  have hper : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅c • Y, (avONB G i : LieCarrier G)⁆
        = c * avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆ :=
    fun i => by rw [carrier_lie_smul_left, avForm_smul_right]
  rw [Finset.sum_congr rfl (fun i _ => hper i), mul_neg, Finset.mul_sum]

theorem killingForm_zero_left (Y : LieCarrier G) : killingForm (0 : LieCarrier G) Y = 0 := by
  have h : (0 : LieCarrier G) = (0 : ℝ) • Y := (zero_smul (M₀ := ℝ) (m := Y)).symm
  rw [h, killingForm_smul_left, zero_mul]

theorem killingForm_zero_right (X : LieCarrier G) : killingForm X (0 : LieCarrier G) = 0 := by
  have h : (0 : LieCarrier G) = (0 : ℝ) • X := (zero_smul (M₀ := ℝ) (m := X)).symm
  rw [h, killingForm_smul_right, zero_mul]

theorem killingForm_nonpos (X : LieCarrier G) : killingForm X X ≤ 0 := by
  rw [killingForm_self_eq_neg_sum]
  have hsum : 0 ≤ ∑ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅X, (avONB G i : LieCarrier G)⁆ :=
    Finset.sum_nonneg fun i _ => avForm_nonneg _
  linarith

/-- `Ad(G)`-invariance of the Killing form. -/
theorem killingForm_adInvariant (g : G) (X Y : LieCarrier G) :
    killingForm (adjG g X) (adjG g Y) = killingForm X Y := by
  have hGGinv : ∀ Z : LieCarrier G, adjG g (adjG g⁻¹ Z) = Z := by
    intro Z
    rw [← adjG_mul, mul_inv_cancel, adjG_one, LinearMap.id_apply]
  have hGinvG : ∀ Z : LieCarrier G, adjG g⁻¹ (adjG g Z) = Z := by
    intro Z
    rw [← adjG_mul, inv_mul_cancel, adjG_one, LinearMap.id_apply]
  have hbrk : ∀ (Z W : LieCarrier G), ⁅adjG g Z, W⁆ = adjG g ⁅Z, adjG g⁻¹ W⁆ := by
    intro Z W
    conv_lhs => rw [← hGGinv W]
    exact (adjG_bracket g Z (adjG g⁻¹ W)).symm
  have hboth : ∀ A B : LieCarrier G,
      avForm (G := G) (adjG g A) (adjG g B) = avForm (G := G) A B :=
    fun A B => by rw [avForm_adjG_left, hGinvG]
  have hpair : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅adjG g X, (avONB G i : LieCarrier G)⁆
          ⁅adjG g Y, (avONB G i : LieCarrier G)⁆
        = avForm (G := G) ⁅X, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆
            ⁅Y, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆ := by
    intro i
    rw [hbrk X, hbrk Y, hboth]
  have hflip : ∀ (m i : Fin (Module.finrank ℝ (LieIP G))),
      avForm (G := G) (avONB G m) (adjG g⁻¹ ((avONB G i : LieCarrier G)))
        = avForm (G := G) (avONB G i) (adjG g ((avONB G m : LieCarrier G))) := by
    intro m i
    rw [← avForm_adjG_left g (avONB G m : LieCarrier G) (avONB G i : LieCarrier G),
      avForm_symm]
  have hkey : ∀ j k : Fin (Module.finrank ℝ (LieIP G)),
      ∑ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) (avONB G j) (adjG g⁻¹ ((avONB G i : LieCarrier G))) *
          avForm (G := G) (avONB G k) (adjG g⁻¹ ((avONB G i : LieCarrier G)))
      = (if j = k then (1 : ℝ) else 0) := by
    intro j k
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by rw [hflip j i, hflip k i])]
    rw [← avONB_parseval (G := G) (adjG g ((avONB G j : LieCarrier G)))
        (adjG g ((avONB G k : LieCarrier G))), hboth, avONB_delta]
  have hreindex : ∑ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆
          ⁅Y, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆
    = ∑ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅Y, (avONB G i : LieCarrier G)⁆ := by
    have hexpand : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
        avForm (G := G) ⁅X, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆
            ⁅Y, adjG g⁻¹ ((avONB G i : LieCarrier G))⁆
          = ∑ j : Fin (Module.finrank ℝ (LieIP G)), ∑ k : Fin (Module.finrank ℝ (LieIP G)),
              avForm (G := G) (avONB G j) (adjG g⁻¹ ((avONB G i : LieCarrier G))) *
                avForm (G := G) (avONB G k) (adjG g⁻¹ ((avONB G i : LieCarrier G))) *
                avForm (G := G) ⁅X, (avONB G j : LieCarrier G)⁆
                  ⁅Y, (avONB G k : LieCarrier G)⁆ := by
      intro i
      have he1 : adjG g⁻¹ ((avONB G i : LieCarrier G))
          = ∑ j : Fin (Module.finrank ℝ (LieIP G)),
            avForm (G := G) (avONB G j) (adjG g⁻¹ ((avONB G i : LieCarrier G))) •
              (avONB G j : LieCarrier G) :=
        (avONB_expansion (G := G) (adjG g⁻¹ ((avONB G i : LieCarrier G)))).symm
      conv_lhs =>
        rw [he1, lie_sum_smul_right, lie_sum_smul_right]
      exact avForm_double_bracket_sum X Y Finset.univ
        (fun j => avForm (G := G) (avONB G j) (adjG g⁻¹ ((avONB G i : LieCarrier G))))
        (fun j => (avONB G j : LieCarrier G)) Finset.univ
        (fun k => avForm (G := G) (avONB G k) (adjG g⁻¹ ((avONB G i : LieCarrier G))))
        (fun k => (avONB G k : LieCarrier G))
    rw [Finset.sum_congr rfl (fun i _ => hexpand i)]
    rw [Finset.sum_comm (f := fun (i j : Fin (Module.finrank ℝ (LieIP G))) =>
        ∑ k : Fin (Module.finrank ℝ (LieIP G)),
          avForm (G := G) (avONB G j) (adjG g⁻¹ ((avONB G i : LieCarrier G))) *
            avForm (G := G) (avONB G k) (adjG g⁻¹ ((avONB G i : LieCarrier G))) *
            avForm (G := G) ⁅X, (avONB G j : LieCarrier G)⁆
              ⁅Y, (avONB G k : LieCarrier G)⁆)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact hreindex_core
      (fun a b c => avForm (G := G) (avONB G a) (adjG g⁻¹ ((avONB G c : LieCarrier G))) *
        avForm (G := G) (avONB G b) (adjG g⁻¹ ((avONB G c : LieCarrier G))))
      (fun a b => avForm (G := G) ⁅X, (avONB G a : LieCarrier G)⁆
        ⁅Y, (avONB G b : LieCarrier G)⁆) j (hkey j)
  rw [killingForm_eq_neg_sum, killingForm_eq_neg_sum,
    Finset.sum_congr rfl (fun i _ => hpair i), hreindex]

section KillingSkewDeriv

private noncomputable def killingFormL (A : LieCarrier G) : LieCarrier G →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := killingForm A
      map_add' := killingForm_add_right A
      map_smul' := fun c v => killingForm_smul_right c A v }

private noncomputable def killingFormLClm : LieCarrier G →L[ℝ] (LieCarrier G →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := killingFormL
      map_add' := fun u v => ContinuousLinearMap.ext fun w => killingForm_add_left u v w
      map_smul' := fun c u => ContinuousLinearMap.ext fun w => killingForm_smul_left c u w }

@[simp] private theorem killingFormL_apply (A W : LieCarrier G) :
    killingFormL A W = killingForm A W := rfl

@[simp] private theorem killingFormLClm_apply (A W : LieCarrier G) :
    killingFormLClm A W = killingForm A W := rfl

private theorem hasDerivAt_killingForm {f h : ℝ → LieCarrier G} {f' h' : LieCarrier G} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hh : HasDerivAt h h' t₀) :
    HasDerivAt (fun t => killingForm (f t) (h t))
      (killingForm f' (h t₀) + killingForm (f t₀) h') t₀ := by
  have hc : HasDerivAt (fun t => killingFormL (f t)) (killingFormLClm f') t₀ :=
    hasDerivAt_clm_comp_const killingFormLClm hf
  simpa only [killingFormLClm_apply, killingFormL_apply] using HasDerivAt.clm_apply hc hh

/-- Infinitesimal bracket-invariance of the Killing form:
`κ([C, X], Y) + κ(X, [C, Y]) = 0`. -/
theorem killingForm_skew_ad (C X Y : LieCarrier G) :
    killingForm ⁅C, X⁆ Y + killingForm X ⁅C, Y⁆ = 0 := by
  have hf : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) X) ⁅C, X⁆ 0 :=
    hasDerivAt_adjG_exp C X
  have hh : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) Y) ⁅C, Y⁆ 0 :=
    hasDerivAt_adjG_exp C Y
  have hf0 : adjG (expG ((0 : ℝ) • C)) X = X := by
    rw [zero_smul, expG_zero, adjG_one, LinearMap.id_apply]
  have hh0 : adjG (expG ((0 : ℝ) • C)) Y = Y := by
    rw [zero_smul, expG_zero, adjG_one, LinearMap.id_apply]
  have hF : HasDerivAt (fun t : ℝ => killingForm (adjG (expG (t • C)) X)
      (adjG (expG (t • C)) Y)) 0 0 := by
    have heq : (fun t : ℝ => killingForm (adjG (expG (t • C)) X)
        (adjG (expG (t • C)) Y)) = fun _ : ℝ => killingForm X Y :=
      funext fun t => killingForm_adInvariant (expG (t • C)) X Y
    rw [heq]
    exact hasDerivAt_const _ _
  have hprod := hasDerivAt_killingForm hf hh
  rw [hf0, hh0] at hprod
  have huniq := hF.hasFDerivAt.unique hprod.hasFDerivAt
  simpa using (DFunLike.congr_fun huniq (1 : ℝ)).symm

end KillingSkewDeriv

/-- A nonzero `X : LieCarrier G` generates an injective sequence of group elements
`n ↦ expG ((ε / (n + 2)) • X)` along the one-parameter subgroup. -/
theorem exists_nat_inj_expG_smul {X : LieCarrier G} (hX : X ≠ 0) :
    ∃ (c : ℕ → ℝ), Function.Injective (fun n => expG (c n • X)) := by
  obtain ⟨U, V, hUopen, h0U, _, _, hBij, _, _, _, _⟩ := expG_local_homeo (G := G)
  have hcont : Continuous (fun t : ℝ => t • X) :=
    Continuous.smul continuous_id continuous_const
  have hopen : IsOpen ((fun t : ℝ => t • X) ⁻¹' U) :=
    hcont.isOpen_preimage U hUopen
  have h0mem : (0 : ℝ) ∈ (fun t : ℝ => t • X) ⁻¹' U := by
    simpa [zero_smul] using h0U
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  refine ⟨fun n : ℕ => ε / ((n : ℝ) + 2), ?_⟩
  intro m n hmn
  have hm_ball : ε / ((m : ℝ) + 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith
    exact div_lt_self hε h2
  have hn_ball : ε / ((n : ℝ) + 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact div_lt_self hε h2
  have hsmul : (ε / ((m : ℝ) + 2)) • X = (ε / ((n : ℝ) + 2)) • X :=
    hBij.injOn (hsub hm_ball) (hsub hn_ball) hmn
  have hdiff : (ε / ((m : ℝ) + 2) - ε / ((n : ℝ) + 2)) • X = 0 := by
    rw [sub_smul, hsmul, sub_self]
  have hcoeff : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hX)
  have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hinv : ((m : ℝ) + 2) = ((n : ℝ) + 2) := by
    have h1 := congrArg (fun r => r * ((m : ℝ) + 2) * ((n : ℝ) + 2)) hcoeff
    field_simp [hm0, hn0] at h1
    nlinarith
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

/-- The Lie algebra has trivial center: if `⁅X, Y⁆ = 0` for all `Y`, then `X = 0`
(otherwise `n ↦ expG (c n • X)` injects `ℕ` into the finite center of `G`). -/
theorem eq_zero_of_forall_bracket_zero {X : LieCarrier G}
    (h0 : ∀ Y : LieCarrier G, ⁅X, Y⁆ = 0) : X = 0 := by
  by_contra hX
  obtain ⟨c, hinj⟩ := exists_nat_inj_expG_smul hX
  let f : ℕ → Subgroup.center G := fun n =>
    ⟨expG (c n • X), expG_mem_center_of_bracket_zero X h0 (c n)⟩
  have hfinj : Function.Injective f := fun m n hmn =>
    hinj (congrArg Subtype.val hmn)
  haveI := hG.finite_center
  haveI : Finite ℕ := Finite.of_injective f hfinj
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) Set.finite_univ

/-- Strict negative definiteness of the Killing form on `LieCarrier G`. -/
theorem killingForm_neg_def {X : LieCarrier G} (hX : X ≠ 0) : killingForm X X < 0 := by
  refine lt_of_le_of_ne (killingForm_nonpos X) ?_
  intro h0
  rw [killingForm_self_eq_neg_sum] at h0
  have hsum : ∑ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅X, (avONB G i : LieCarrier G)⁆ = 0 := by
    linarith
  have hzero : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      avForm (G := G) ⁅X, (avONB G i : LieCarrier G)⁆ ⁅X, (avONB G i : LieCarrier G)⁆ = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => avForm_nonneg _)).mp hsum i
      (Finset.mem_univ i)
  have hbrk : ∀ i : Fin (Module.finrank ℝ (LieIP G)),
      (⁅X, (avONB G i : LieCarrier G)⁆ : LieCarrier G) = 0 := by
    intro i
    by_contra hne
    exact absurd (hzero i) (ne_of_gt (avForm_posDef (G := G) hne))
  have hall : ∀ Y : LieCarrier G, ⁅X, Y⁆ = 0 := by
    intro Y
    rw [← avONB_expansion (G := G) Y, lie_sum_smul_right]
    exact Finset.sum_eq_zero fun i _ => by rw [hbrk i, smul_zero]
  exact hX (eq_zero_of_forall_bracket_zero hall)

end KillingProperties

/-! ### Schur proportionality: `κ = -μ · avForm` -/

section SchurProportionality

private noncomputable def coordVec (c : Fin (Module.finrank ℝ (LieIP G)) → ℝ) :
    LieCarrier G :=
  ∑ i : Fin (Module.finrank ℝ (LieIP G)), c i • (avONB G i : LieCarrier G)

private theorem avForm_coordVec_left (c : Fin (Module.finrank ℝ (LieIP G)) → ℝ)
    (Y : LieCarrier G) :
    avForm (G := G) (coordVec c) Y = ∑ i, c i * avForm (G := G) (avONB G i) Y :=
  avForm_sum_smul_left Finset.univ c (fun i => (avONB G i : LieCarrier G)) Y

private theorem avForm_coordVec_self (c : Fin (Module.finrank ℝ (LieIP G)) → ℝ) :
    avForm (G := G) (coordVec c) (coordVec c) = ∑ i, (c i) ^ 2 := by
  rw [avForm_coordVec_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avForm_symm, avForm_coordVec_left, Finset.mul_sum]
  have hsingle :
      ∑ j : Fin (Module.finrank ℝ (LieIP G)),
        c i * (c j * avForm (G := G) (avONB G j) (avONB G i))
        = c i * (c i * avForm (G := G) (avONB G i) (avONB G i)) :=
    Finset.sum_eq_single
      (f := fun j => c i * (c j * avForm (G := G) (avONB G j) (avONB G i))) i
      (fun b _ hb => by
        show c i * (c b * avForm (G := G) (avONB G b) (avONB G i)) = (0 : ℝ)
        rw [avONB_delta, if_neg hb, mul_zero, mul_zero])
      (fun hcon => absurd (Finset.mem_univ i) hcon)
  rw [hsingle, avONB_delta i i, if_pos rfl]
  ring

private theorem killingForm_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → LieCarrier G) (Y : LieCarrier G) :
    killingForm (∑ i ∈ s, c i • f i) Y = ∑ i ∈ s, c i * killingForm (G := G) (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [killingForm_zero_left]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [killingForm_add_left, killingForm_smul_left, ih]

private theorem killingForm_coordVec_self (c : Fin (Module.finrank ℝ (LieIP G)) → ℝ) :
    killingForm (coordVec c) (coordVec c) =
      ∑ i, c i * ∑ j, c j * killingForm (G := G) (avONB G i) (avONB G j) := by
  have hleft : ∀ Y : LieCarrier G,
      killingForm (coordVec c) Y = ∑ i, c i * killingForm (G := G) (avONB G i) Y :=
    fun Y => killingForm_sum_smul_left Finset.univ c (fun i => (avONB G i : LieCarrier G)) Y
  rw [hleft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [killingForm_symm]
  congr 1
  rw [hleft (avONB G i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [killingForm_symm]

private theorem isCompact_coordSphere :
    IsCompact {c : Fin (Module.finrank ℝ (LieIP G)) → ℝ | ∑ i, (c i) ^ 2 = 1} := by
  let S : Set (Fin (Module.finrank ℝ (LieIP G)) → ℝ) := {c | ∑ i, (c i) ^ 2 = 1}
  have hcont : Continuous (fun c : Fin (Module.finrank ℝ (LieIP G)) → ℝ => ∑ i, (c i) ^ 2) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  let B : Set (Fin (Module.finrank ℝ (LieIP G)) → ℝ) :=
    Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1
  refine IsCompact.of_isClosed_subset hB hclosed ?_
  intro c hc i _
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hle : (c i) ^ 2 ≤ ∑ j, (c j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (c j) ^ 2) (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  rw [hc] at hle
  nlinarith [sq_abs (c i), abs_nonneg (c i)]

/-- Minimization of `X ↦ κ(X, X)` on the `avForm`-unit sphere yields a nonzero
eigenvector `u₀` and scalar `μ > 0` with `κ(u₀, Y) + μ · avForm u₀ Y = 0` for all `Y`. -/
theorem exists_killing_eigenvector :
    ∃ (u₀ : LieCarrier G) (μ : ℝ), u₀ ≠ 0 ∧ 0 < μ ∧
      ∀ Y : LieCarrier G, killingForm u₀ Y + μ * avForm (G := G) u₀ Y = 0 := by
  let d := Module.finrank ℝ (LieIP G)
  let S : Set (Fin d → ℝ) := {c | ∑ i, (c i) ^ 2 = 1}
  have hd_pos : 0 < d := finrank_lieIP_pos (G := G)
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hSne : S.Nonempty := by
    refine ⟨fun i => if i = i₀ then (1 : ℝ) else 0, ?_⟩
    show ∑ i : Fin d, (if i = i₀ then (1 : ℝ) else 0) ^ 2 = 1
    refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
    · intro b _ hb
      by_cases h : b = i₀
      · exact absurd h hb
      · simp [h]
    · intro hcon
      exact absurd (Finset.mem_univ i₀) hcon
    · simp
  let Q : (Fin d → ℝ) → ℝ := fun c => killingForm (coordVec c) (coordVec c)
  have hQ_cont : Continuous Q := by
    have heq : Q = fun c : Fin d → ℝ =>
        ∑ i, c i * ∑ j, c j * killingForm (G := G) (avONB G i) (avONB G j) :=
      funext killingForm_coordVec_self
    rw [heq]
    refine continuous_finset_sum _ fun i _ => (continuous_apply i).mul
      (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    isCompact_coordSphere.exists_isMinOn hSne hQ_cont.continuousOn
  let u₀ : LieCarrier G := coordVec c₀
  let μ : ℝ := - killingForm u₀ u₀
  have hu₀_unit : avForm (G := G) u₀ u₀ = 1 := by
    dsimp [u₀]
    rw [avForm_coordVec_self]
    exact hc₀_mem
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, avForm_zero_left] at hu₀_unit
    linarith
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    linarith [killingForm_neg_def hu₀_ne]
  have hunit_le : ∀ w : LieCarrier G, avForm (G := G) w w = 1 →
      -μ ≤ killingForm w w := by
    intro w hw
    let cw : Fin d → ℝ := fun i => avForm (G := G) (avONB G i) w
    have hcw_eq : coordVec cw = w := avONB_expansion w
    have hcw_mem : cw ∈ S := by
      show ∑ i, (avForm (G := G) (avONB G i) w) ^ 2 = 1
      have hp := avONB_parseval (G := G) w w
      rw [hw] at hp
      calc ∑ i, (avForm (G := G) (avONB G i) w) ^ 2
          = ∑ i, avForm (G := G) (avONB G i) w * avForm (G := G) (avONB G i) w :=
            Finset.sum_congr rfl fun i _ => sq _
        _ = 1 := hp.symm
    have hle := hc₀_min hcw_mem
    change Q c₀ ≤ Q cw at hle
    dsimp [Q] at hle
    rw [hcw_eq] at hle
    simpa [μ, u₀] using hle
  let B : LieCarrier G → LieCarrier G → ℝ := fun X Y => killingForm X Y + μ * avForm (G := G) X Y
  have hB_nonneg : ∀ v : LieCarrier G, 0 ≤ B v v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [B, killingForm_zero_left, avForm_zero_left]
    · have hav_pos : 0 < avForm (G := G) v v := avForm_posDef (G := G) hv
      let r : ℝ := Real.sqrt (avForm (G := G) v v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hav_pos
      have hr2 : r ^ 2 = avForm (G := G) v v := Real.sq_sqrt hav_pos.le
      let w : LieCarrier G := r⁻¹ • v
      have hw_unit : avForm (G := G) w w = 1 := by
        dsimp [w]
        rw [avForm_smul_left, avForm_smul_right, ← mul_assoc, ← hr2]
        field_simp [hr_pos.ne']
      have hbw := hunit_le w hw_unit
      have hkw : killingForm w w = (r ^ 2)⁻¹ * killingForm v v := by
        dsimp [w]
        rw [killingForm_smul_left, killingForm_smul_right]
        ring
      rw [hkw] at hbw
      have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
      have hmul : (-μ) * r ^ 2 ≤ ((r ^ 2)⁻¹ * killingForm v v) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hbw hr2_pos.le
      have hsimpl : ((r ^ 2)⁻¹ * killingForm v v) * r ^ 2 = killingForm v v := by
        field_simp [hr2_pos.ne']
      rw [hsimpl, hr2] at hmul
      dsimp [B]
      linarith
  have hB_add_left : ∀ X₁ X₂ Y, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y := fun X₁ X₂ Y => by
    dsimp [B]; rw [killingForm_add_left, avForm_add_left]; ring
  have hB_add_right : ∀ X Y₁ Y₂, B X (Y₁ + Y₂) = B X Y₁ + B X Y₂ := fun X Y₁ Y₂ => by
    dsimp [B]; rw [killingForm_add_right, avForm_add_right]; ring
  have hB_smul_left : ∀ c X Y, B (c • X) Y = c * B X Y := fun c X Y => by
    dsimp [B]; rw [killingForm_smul_left, avForm_smul_left]; ring
  have hB_smul_right : ∀ c X Y, B X (c • Y) = c * B X Y := fun c X Y => by
    dsimp [B]; rw [killingForm_smul_right, avForm_smul_right]; ring
  have hB_symm : ∀ X Y, B X Y = B Y X := fun X Y => by
    dsimp [B]; rw [killingForm_symm, avForm_symm]
  have hB_u0 : B u₀ u₀ = 0 := by
    dsimp [B, μ]
    rw [hu₀_unit]
    ring
  refine ⟨u₀, μ, hu₀_ne, hμ_pos, fun Y => ?_⟩
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * B u₀ Y + t ^ 2 * B Y Y := by
    intro t
    have h := hB_nonneg (u₀ + t • Y)
    rw [hB_add_left, hB_add_right, hB_add_right, hB_u0, hB_smul_right, hB_smul_left,
      hB_smul_right, hB_smul_left, hB_symm Y u₀] at h
    have hEq : 2 * t * B u₀ Y + t ^ 2 * B Y Y
        = 0 + t * B u₀ Y + (t * B u₀ Y + t * (t * B Y Y)) := by
      ring
    rw [hEq]
    exact h
  by_cases hY : B Y Y = 0
  · have hpos1 := hquad 1
    have hneg1 := hquad (-1)
    rw [hY] at hpos1 hneg1
    linarith
  · have hY_pos : 0 < B Y Y := lt_of_le_of_ne (hB_nonneg Y) (Ne.symm hY)
    have ht := hquad (-(B u₀ Y) / B Y Y)
    have hcalc : 2 * (-(B u₀ Y) / B Y Y) * B u₀ Y + (-(B u₀ Y) / B Y Y) ^ 2 * B Y Y =
        -(B u₀ Y ^ 2) / B Y Y := by
      field_simp [hY_pos.ne']
      ring
    rw [hcalc] at ht
    have hnonneg_num : 0 ≤ -(B u₀ Y ^ 2) := by
      have hm := mul_nonneg ht hY_pos.le
      rw [div_mul_cancel₀ _ hY_pos.ne'] at hm
      exact hm
    nlinarith [sq_nonneg (B u₀ Y)]

/-- Any `Ad(G)`-invariant subspace `I` of `LieIP G` is closed under `[C, ·]`
for every `C : LieCarrier G`. -/
theorem bracket_mem_of_adjG_invariant (I : Submodule ℝ (LieIP G))
    (hI : ∀ (g : G) (X : LieCarrier G), X ∈ I → adjG g X ∈ I)
    (C : LieCarrier G) {X : LieCarrier G} (hX : X ∈ I) :
    ⁅C, X⁆ ∈ I := by
  let bI := stdOrthonormalBasis ℝ ↥I
  let P : LieCarrier G :=
    ∑ j, avForm (G := G) (bI j : LieIP G) ⁅C, X⁆ • ((bI j : LieIP G) : LieCarrier G)
  have hP_mem : P ∈ I :=
    I.sum_mem fun j _ => I.smul_mem _ (bI j).2
  have h_ortho_basis : ∀ j, avForm (G := G) (bI j : LieIP G) (⁅C, X⁆ - P) = 0 := by
    intro j
    rw [sub_eq_add_neg, avForm_add_right]
    have hneg : avForm (G := G) (bI j : LieIP G) (-P) = -avForm (G := G) (bI j : LieIP G) P := by
      simpa [neg_one_smul] using avForm_smul_right (G := G) (-1 : ℝ) (bI j : LieIP G) P
    rw [hneg]
    have hP_eval : avForm (G := G) (bI j : LieIP G) P = avForm (G := G) (bI j : LieIP G) ⁅C, X⁆ := by
      dsimp [P]
      have hsum_add :=
        avForm_sum_smul_right (G := G) Finset.univ
          (fun k => avForm (G := G) (bI k : LieIP G) ⁅C, X⁆)
          (fun k => ((bI k : LieIP G) : LieCarrier G)) (bI j : LieIP G)
      rw [hsum_add]
      have hdelta : ∀ k, avForm (G := G) (bI j : LieIP G) (bI k : LieIP G) =
          if j = k then 1 else 0 := fun k => by
        have hinner : ⟪bI j, bI k⟫_ℝ = avForm (G := G) (bI j : LieIP G) (bI k : LieIP G) := by
          rw [Submodule.coe_inner, avForm_inner_eq]
        rw [← hinner]
        exact orthonormal_iff_ite.mp bI.orthonormal j k
      simp_rw [hdelta, mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq]
    linarith
  have h_ortho_I : ∀ v : LieCarrier G, v ∈ I → avForm (G := G) v (⁅C, X⁆ - P) = 0 := by
    intro v hv
    have hexp : ∑ j, ⟪bI j, (⟨v, hv⟩ : ↥I)⟫_ℝ • bI j = ⟨v, hv⟩ := bI.sum_repr' ⟨v, hv⟩
    have hv_eq : ∑ j, avForm (G := G) (bI j : LieIP G) v • ((bI j : LieIP G) : LieCarrier G) = v := by
      have hv' := congrArg (fun z : ↥I => ((z : LieIP G) : LieCarrier G)) hexp
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
        avForm_inner_eq] using hv'
    rw [← hv_eq]
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ ↥I))) using Finset.induction_on with
    | empty => simp [avForm_zero_left]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, avForm_add_left, avForm_smul_left,
          h_ortho_basis a, mul_zero, zero_add, ih]
  have h_orbit_zero : ∀ t : ℝ,
      avForm (G := G) (adjG (expG (t • C)) X) (⁅C, X⁆ - P) = 0 := fun t =>
    h_ortho_I (adjG (expG (t • C)) X) (hI (expG (t • C)) X hX)
  have h_const_deriv :
      HasDerivAt (fun t : ℝ => avFormR (⁅C, X⁆ - P) (adjG (expG (t • C)) X)) 0 0 := by
    have heq : (fun t : ℝ => avFormR (⁅C, X⁆ - P) (adjG (expG (t • C)) X)) = fun _ => (0 : ℝ) :=
      funext fun t => by simp [avFormR_apply, h_orbit_zero t]
    rw [heq]
    exact hasDerivAt_const _ _
  have h_chain :
      HasDerivAt (fun t : ℝ => avFormR (⁅C, X⁆ - P) (adjG (expG (t • C)) X))
        (avFormR (⁅C, X⁆ - P) ⁅C, X⁆) 0 :=
    hasDerivAt_clm_comp_const (avFormR (⁅C, X⁆ - P)) (hasDerivAt_adjG_exp C X)
  have h_eq_zero : avForm (G := G) ⁅C, X⁆ (⁅C, X⁆ - P) = 0 := by
    have huniq := h_const_deriv.unique h_chain
    simpa [avFormR_apply] using huniq.symm
  have h_self_zero : avForm (G := G) (⁅C, X⁆ - P) (⁅C, X⁆ - P) = 0 := by
    have hlin : ∀ W₁ W₂ : LieCarrier G,
        avForm (G := G) (W₁ - P) W₂
          = avForm (G := G) W₁ W₂ - avForm (G := G) P W₂ := by
      intro W₁ W₂
      rw [sub_eq_add_neg, avForm_add_left, ← neg_one_smul ℝ P, avForm_smul_left]
      ring
    rw [hlin, h_eq_zero, h_ortho_I P hP_mem, sub_zero]
  have h_sub_zero : ⁅C, X⁆ - P = 0 := by
    by_contra hne
    exact absurd h_self_zero (ne_of_gt (avForm_posDef (G := G) hne))
  rw [sub_eq_zero.mp h_sub_zero]
  exact hP_mem

/-- Schur proportionality of the Killing form to `avForm` on a compact simple
Lie group: there exists `μ > 0` such that `κ(X, Y) = -μ · avForm X Y` identically. -/
theorem exists_killingForm_eq_neg_mul_avForm :
    ∃ μ : ℝ, 0 < μ ∧ ∀ X Y : LieCarrier G, killingForm X Y = -μ * avForm (G := G) X Y := by
  obtain ⟨u₀, μ, hu₀_ne, hμ_pos, hu₀_eig⟩ := exists_killing_eigenvector (G := G)
  let E : Submodule ℝ (LieIP G) :=
    { carrier := {X : LieCarrier G | ∀ Y : LieCarrier G,
        killingForm X Y + μ * avForm (G := G) X Y = 0}
      zero_mem' := fun Y => by simp [killingForm_zero_left, avForm_zero_left]
      add_mem' := fun hx hy Y => by
        rw [killingForm_add_left, avForm_add_left]
        have hx' := hx Y
        have hy' := hy Y
        linarith
      smul_mem' := fun c x hx Y => by
        rw [killingForm_smul_left, avForm_smul_left]
        have hx' := hx Y
        have hscal : c * killingForm x Y + μ * (c * avForm (G := G) x Y)
            = c * (killingForm x Y + μ * avForm (G := G) x Y) := by
          ring
        rw [hscal, hx', mul_zero] }
  have hu₀_E : u₀ ∈ E := hu₀_eig
  have hE_adj : ∀ (g : G) (X : LieCarrier G), X ∈ E → adjG g X ∈ E := by
    intro g X hX Y
    have h1 : killingForm (adjG g X) Y = killingForm X (adjG g⁻¹ Y) := by
      have hinv : adjG g (adjG g⁻¹ Y) = Y := by
        rw [← adjG_mul, mul_inv_cancel, adjG_one, LinearMap.id_apply]
      nth_rw 1 [← hinv]
      exact killingForm_adInvariant g X (adjG g⁻¹ Y)
    have h2 : avForm (G := G) (adjG g X) Y = avForm (G := G) X (adjG g⁻¹ Y) :=
      avForm_adjG_left g X Y
    rw [h1, h2]
    exact hX (adjG g⁻¹ Y)
  have hE_ideal : ∀ (C : LieCarrier G) {X : LieCarrier G}, X ∈ E → ⁅C, X⁆ ∈ E := by
    intro C X hX Y
    have hk := killingForm_skew_ad C X Y
    have ha := avForm_bracket_invariance C X Y
    have hx := hX ⁅C, Y⁆
    have hK : killingForm ⁅C, X⁆ Y = -killingForm X ⁅C, Y⁆ := by linarith
    have h1 : killingForm X ⁅C, Y⁆ = -μ * avForm (G := G) X ⁅C, Y⁆ := by linarith
    have h2 : avForm (G := G) X ⁅C, Y⁆ = -avForm (G := G) ⁅C, X⁆ Y := by linarith
    rw [hK, h1, h2]
    ring
  let Eperp : Submodule ℝ (LieIP G) :=
    { carrier := {Z : LieCarrier G | ∀ X : LieCarrier G, X ∈ E → avForm (G := G) X Z = 0}
      zero_mem' := fun _ _ => avForm_zero_right _
      add_mem' := fun hx hy X hX => by rw [avForm_add_right, hx X hX, hy X hX, add_zero]
      smul_mem' := fun c x hx X hX => by rw [avForm_smul_right, hx X hX, mul_zero] }
  have hEperp_adj : ∀ (g : G) (Z : LieCarrier G), Z ∈ Eperp → adjG g Z ∈ Eperp := by
    intro g Z hZ X hX
    rw [avForm_symm, avForm_adjG_left, avForm_symm]
    exact hZ (adjG g⁻¹ X) (hE_adj g⁻¹ X hX)
  have hEperp_ideal : ∀ (C : LieCarrier G) {Z : LieCarrier G}, Z ∈ Eperp → ⁅C, Z⁆ ∈ Eperp :=
    fun C Z hZ => bracket_mem_of_adjG_invariant Eperp hEperp_adj C hZ
  have h_comm_E_Eperp : ∀ {X Z : LieCarrier G}, X ∈ E → Z ∈ Eperp → ⁅X, Z⁆ = 0 := by
    intro X Z hX hZ
    have h1 : ⁅X, Z⁆ ∈ Eperp := hEperp_ideal X hZ
    have h2 : ⁅X, Z⁆ ∈ E := by
      have hneg : ⁅X, Z⁆ = -⁅Z, X⁆ := lie_skew_carrier X Z
      rw [hneg]
      exact E.neg_mem (hE_ideal Z hX)
    have hself : avForm (G := G) ⁅X, Z⁆ ⁅X, Z⁆ = 0 := h1 ⁅X, Z⁆ h2
    by_contra hne
    exact absurd hself (ne_of_gt (avForm_posDef (G := G) hne))
  let N : Subgroup G := Subgroup.closure (expG '' (E : Set (LieIP G)))
  have hN_normal : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    let conjSub : Subgroup G :=
      { carrier := {k : G | g * k * g⁻¹ ∈ N}
        mul_mem' := fun {a b} ha hb => by
          change g * (a * b) * g⁻¹ ∈ N
          have heq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [heq]
          exact N.mul_mem ha hb
        one_mem' := by
          change g * 1 * g⁻¹ ∈ N
          simpa using N.one_mem
        inv_mem' := fun {a} ha => by
          change g * a⁻¹ * g⁻¹ ∈ N
          have heq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [heq]
          exact N.inv_mem ha }
    have hsub : expG '' (E : Set (LieIP G)) ⊆ (conjSub : Set G) := by
      rintro w ⟨X, hX, rfl⟩
      change g * expG X * g⁻¹ ∈ N
      rw [← expG_adjoint_conj g X]
      exact Subgroup.subset_closure ⟨adjG g X, hE_adj g X hX, rfl⟩
    exact ((Subgroup.closure_le conjSub).mpr hsub) hn
  have hN_top : N = ⊤ := by
    rcases hG.normal_subgroups_central N hN_normal with htop | ⟨hcent, hfin⟩
    · exact htop
    · exfalso
      obtain ⟨c, hinj⟩ := exists_nat_inj_expG_smul hu₀_ne
      let f : ℕ → N := fun n =>
        ⟨expG (c n • u₀), Subgroup.subset_closure ⟨c n • u₀, E.smul_mem (c n) hu₀_E, rfl⟩⟩
      have hfinj : Function.Injective f := fun m n hmn =>
        hinj (congrArg Subtype.val hmn)
      haveI : Finite N := hfin
      haveI : Finite ℕ := Finite.of_injective f hfinj
      exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) Set.finite_univ
  have hEperp_zero : ∀ Z : LieCarrier G, Z ∈ Eperp → Z = 0 := by
    intro Z hZ
    have h_stab : ∀ g : G, adjG g Z = Z := by
      let stab : Subgroup G :=
        { carrier := {g : G | adjG g Z = Z}
          mul_mem' := fun {a b} ha hb => by
            change adjG (a * b) Z = Z
            rw [adjG_mul, hb, ha]
          one_mem' := by
            change adjG (1 : G) Z = Z
            rw [adjG_one, LinearMap.id_apply]
          inv_mem' := fun {a} ha => by
            change adjG a⁻¹ Z = Z
            calc adjG a⁻¹ Z = adjG a⁻¹ (adjG a Z) := by rw [ha]
              _ = adjG (a⁻¹ * a) Z := (adjG_mul a⁻¹ a Z).symm
              _ = Z := by rw [inv_mul_cancel, adjG_one, LinearMap.id_apply] }
      have hsub : expG '' (E : Set (LieIP G)) ⊆ (stab : Set G) := by
        rintro w ⟨X, hX, rfl⟩
        change adjG (expG X) Z = Z
        simpa [one_smul] using adjG_exp_smul_eq X Z (h_comm_E_Eperp hX hZ) 1
      have hN_le : N ≤ stab := (Subgroup.closure_le stab).mpr hsub
      intro g
      rw [hN_top] at hN_le
      exact hN_le trivial
    have h_brk_all : ∀ C : LieCarrier G, ⁅Z, C⁆ = 0 := by
      intro C
      have hconst : (fun t : ℝ => adjG (expG (t • C)) Z) = fun _ => Z :=
        funext fun t => h_stab (expG (t • C))
      have hd0 : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) Z) 0 0 := by
        rw [hconst]
        exact hasDerivAt_const _ _
      have hdC : HasDerivAt (fun t : ℝ => adjG (expG (t • C)) Z) ⁅C, Z⁆ 0 :=
        hasDerivAt_adjG_exp C Z
      have hcz : ⁅C, Z⁆ = 0 := hdC.unique hd0
      calc ⁅Z, C⁆ = -⁅C, Z⁆ := lie_skew_carrier Z C
        _ = 0 := by rw [hcz, neg_zero]
    exact eq_zero_of_forall_bracket_zero h_brk_all
  let bE := stdOrthonormalBasis ℝ ↥E
  have hE_all : ∀ X : LieCarrier G, X ∈ E := by
    intro X
    let XE : LieCarrier G :=
      ∑ j, avForm (G := G) (bE j : LieIP G) X • ((bE j : LieIP G) : LieCarrier G)
    have hXE_mem : XE ∈ E := E.sum_mem fun j _ => E.smul_mem _ (bE j).2
    have h_ortho_basis : ∀ j, avForm (G := G) (bE j : LieIP G) (X - XE) = 0 := by
      intro j
      rw [sub_eq_add_neg, avForm_add_right]
      have hneg : avForm (G := G) (bE j : LieIP G) (-XE) =
          -avForm (G := G) (bE j : LieIP G) XE := by
        simpa [neg_one_smul] using avForm_smul_right (G := G) (-1 : ℝ) (bE j : LieIP G) XE
      rw [hneg]
      have hXE_eval : avForm (G := G) (bE j : LieIP G) XE =
          avForm (G := G) (bE j : LieIP G) X := by
        dsimp [XE]
        have hsum_add :=
          avForm_sum_smul_right (G := G) Finset.univ
            (fun k => avForm (G := G) (bE k : LieIP G) X)
            (fun k => ((bE k : LieIP G) : LieCarrier G)) (bE j : LieIP G)
        rw [hsum_add]
        have hdelta : ∀ k, avForm (G := G) (bE j : LieIP G) (bE k : LieIP G) =
            if j = k then 1 else 0 := fun k => by
          have hinner : ⟪bE j, bE k⟫_ℝ = avForm (G := G) (bE j : LieIP G) (bE k : LieIP G) := by
            rw [Submodule.coe_inner, avForm_inner_eq]
          rw [← hinner]
          exact orthonormal_iff_ite.mp bE.orthonormal j k
        simp_rw [hdelta, mul_ite, mul_one, mul_zero]
        simp [Finset.sum_ite_eq]
      linarith
    have h_rem_perp : X - XE ∈ Eperp := by
      intro W hW
      have hexp : ∑ j, ⟪bE j, (⟨W, hW⟩ : ↥E)⟫_ℝ • bE j = ⟨W, hW⟩ := bE.sum_repr' ⟨W, hW⟩
      have hW_eq :
          ∑ j, avForm (G := G) (bE j : LieIP G) W • ((bE j : LieIP G) : LieCarrier G) = W := by
        have hW' := congrArg (fun z : ↥E => ((z : LieIP G) : LieCarrier G)) hexp
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
          avForm_inner_eq] using hW'
      rw [← hW_eq]
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ ↥E))) using Finset.induction_on with
      | empty => simp [avForm_zero_left]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, avForm_add_left, avForm_smul_left,
            h_ortho_basis a, mul_zero, zero_add, ih]
    have h_rem_zero : X - XE = 0 := hEperp_zero (X - XE) h_rem_perp
    rw [sub_eq_zero.mp h_rem_zero]
    exact hXE_mem
  refine ⟨μ, hμ_pos, fun X Y => ?_⟩
  linarith [hE_all X Y]

end SchurProportionality

end Judge.DeepMindLieKilling
