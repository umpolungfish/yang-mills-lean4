module

import Judge.DeepMindSUNLie
import Judge.DeepMindLieExtract

/-!
# Bridge 13, part 2: the `su(N)` Lie bundle assembly

This file assembles the concrete `SU(N)` model into the `LieBundle` shape extracted
from the DeepMind judge's `CompactSimpleLieGroup.has_lie_algebra`: carrier `su(N)`,
adjoint action `suNconjMap`, exponential `expSU`, logarithm `suNLog`.

New ingredients:

* the standard `su(2)` triple as elements of `su(N)` and its real linear
  independence (entrywise argument on the `(0,0)`, `(0,1)`, `(1,0)` entries);
* `1 < Module.finrank ℝ (suN N)` for `2 ≤ N`, from the independence of the triple;
* `suNconjMap N 1 = LinearMap.id`;
* `suNLieBundle`: the `LieBundle (SU N)` inhabitant whose `props` conjunction is
  discharged conjunct-by-conjunct from `Judge.DeepMindSUNLie` (one-parameter law,
  continuity, adjoint product/bracket laws, conjugation identity, infinitesimal
  generator, and the local homeomorphism block `expSU_local_homeo_data`).
-/

namespace Judge.DeepMindSUNBundle

open Judge.DeepMindSUNLie Judge.DeepMindLieExtract BigOperators DMYangMills

variable (N : ℕ)

/-! ### The standard `su(2)` triple inside `su(N)` -/

/-- The diagonal generator `i/2 • diag(1, -1, 0, …)`. -/
noncomputable def su2X (hN : 2 ≤ N) : suN N := ⟨su2XMat N, su2XMat_mem N hN⟩

/-- The symmetric off-diagonal generator with entries `i/2`. -/
noncomputable def su2Y (hN : 2 ≤ N) : suN N := ⟨su2YMat N, su2YMat_mem N hN⟩

/-- The antisymmetric off-diagonal generator with entries `∓1/2`. -/
noncomputable def su2Z (hN : 2 ≤ N) : suN N := ⟨su2ZMat N, su2ZMat_mem N hN⟩

/-- The standard `su(2)` triple is real-linearly independent in `su(N)`: reading a
relation off the `(0,0)`, `(0,1)` and `(1,0)` entries forces all coefficients to
vanish. -/
theorem su2_triple_linearIndependent (hN : 2 ≤ N) :
    LinearIndependent ℝ ![su2X N hN, su2Y N hN, su2Z N hN] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hz := hg
  rw [Fin.sum_univ_three] at hz
  have hv : (g 0 • (su2XMat N : Matrix (Fin N) (Fin N) ℂ)
      + g 1 • (su2YMat N : Matrix (Fin N) (Fin N) ℂ)
      + g 2 • (su2ZMat N : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
    simpa [su2X, su2Y, su2Z] using congrArg Subtype.val hz
  have e00 : (g 0 : ℂ) * (Complex.I / 2) = 0 := by
    have h := congrArg
      (fun W : Matrix (Fin N) (Fin N) ℂ => W (⟨0, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N)) hv
    simp only [Matrix.add_apply, Matrix.smul_apply, su2XMat_apply', su2YMat_diag_zero,
      su2ZMat_diag_zero] at h
    simpa using h
  have e01 : (g 1 : ℂ) * (Complex.I / 2) + (g 2 : ℂ) * (-(1 / 2 : ℂ)) = 0 := by
    have h := congrArg
      (fun W : Matrix (Fin N) (Fin N) ℂ => W (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N)) hv
    simp only [Matrix.add_apply, Matrix.smul_apply, su2XMat_apply', su2YMat_apply,
      su2ZMat_apply] at h
    simpa using h
  have e10 : (g 1 : ℂ) * (Complex.I / 2) + (g 2 : ℂ) * ((1 : ℂ) / 2) = 0 := by
    have h := congrArg
      (fun W : Matrix (Fin N) (Fin N) ℂ => W (⟨1, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N)) hv
    simp only [Matrix.add_apply, Matrix.smul_apply, su2XMat_apply', su2YMat_apply,
      su2ZMat_apply] at h
    simpa using h
  have hg0 : g 0 = 0 := by
    rcases mul_eq_zero.mp e00 with h | h
    · exact Complex.ofReal_eq_zero.mp h
    · simp at h
  have hg2 : g 2 = 0 := by
    have h : ((g 1 : ℂ) * (Complex.I / 2) + (g 2 : ℂ) * ((1 : ℂ) / 2))
        - ((g 1 : ℂ) * (Complex.I / 2) + (g 2 : ℂ) * (-(1 / 2 : ℂ))) = 0 := by
      rw [e10, e01, sub_self]
    have h2 := h
    ring_nf at h2
    exact Complex.ofReal_eq_zero.mp h2
  have hg1 : g 1 = 0 := by
    rw [hg2] at e10
    rcases mul_eq_zero.mp (by simpa using e10 : (g 1 : ℂ) * (Complex.I / 2) = 0) with h | h
    · exact Complex.ofReal_eq_zero.mp h
    · simp at h
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- The independent triple forces the real dimension of `su(N)` to be at least
three whenever `N ≥ 2`. -/
theorem suN_finrank_ge_three (hN : 2 ≤ N) :
    3 ≤ Module.finrank ℝ (suN N) := by
  have hcard : Module.finrank ℝ
      (Submodule.span ℝ (Set.range ![su2X N hN, su2Y N hN, su2Z N hN])) = 3 := by
    rw [finrank_span_eq_card (R := ℝ) (su2_triple_linearIndependent N hN)]
    simp
  have hle := Submodule.finrank_le
    (Submodule.span ℝ (Set.range ![su2X N hN, su2Y N hN, su2Z N hN]))
  omega

/-- The carrier dimension condition of the Lie bundle: `1 < dim ℝ su(N)` for
`N ≥ 2`. -/
theorem suN_finrank_pos (hN : 2 ≤ N) : 1 < Module.finrank ℝ (suN N) := by
  have := suN_finrank_ge_three N hN
  omega

/-! ### The adjoint action at the identity -/

/-- The conjugation action of the identity is the identity map. -/
theorem suNconjMap_one_map (N : ℕ) :
    suNconjMap N (1 : SU N) = LinearMap.id :=
  LinearMap.ext (suNconjMap_one N)

/-! ### The `LieBundle (SU N)` assembly -/

/-- The concrete `su(N)` Lie bundle for the `SU(N)` comparator instantiation: every
field of the DeepMind judge's `has_lie_algebra` conjunction realized for
`G = SU(N)`, `carrier = su(N)`. -/
noncomputable def suNLieBundle (hN : 2 ≤ N) : LieBundle (SU N) where
  carrier := suN N
  adj := fun g => suNconjMap N g
  exp := fun X => expSU X
  log := fun g => suNLog N g
  props := by
    refine ⟨suN_finrank_pos N hN, expSU_continuous N, expSU_zero N, expSU_smul_add,
      suNconjMap_one_map N, suNconjMap_mul N, suNconjMap_bracket N,
      expSU_adjoint_conj, hasDerivAt_expSU_conj, ?_, ?_, ?_, ?_⟩
    · intro X Y
      rfl
    · intro t X Y
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_smul]
      simp [smul_sub, smul_mul_assoc, mul_smul_comm]
    · intro t X Y
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_smul]
      simp [smul_sub, smul_mul_assoc, mul_smul_comm]
    · exact expSU_local_homeo_data N

/-! ### Concrete non-commuting witnesses and the defining character

The two medium conjuncts of `CompactSimpleLieGroup` for `SU(N)`: non-abelianity
(via the diagonal sign matrix and the `[[0,1],[-1,0]]` rotation) and a fundamental
character of dimension `N ≥ 2` (the defining trace character). -/

section NonAbelianCharacter

variable {N : ℕ} (hN : 2 ≤ N)

/-- Star of `i` times `i` is `1`. -/
theorem star_I_mul_I : star (Complex.I : ℂ) * Complex.I = 1 := by
  simp [Complex.conj_I, Complex.I_mul_I]

/-- Star of `-i` times `-i` is `1`. -/
theorem star_negI_mul_negI : star (-Complex.I : ℂ) * (-Complex.I) = 1 := by
  simp [Complex.conj_I, Complex.I_mul_I]

/-- The transposition `0 ↔ 1` of `Fin N` (available since `2 ≤ N`). -/
def sunSwap01 : Equiv.Perm (Fin N) :=
  Equiv.swap (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N)

/-- The diagonal sign matrix `diag(i, -i, 1, …, 1)`, an element of `SU(N)`. -/
noncomputable def sunDiagSign : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i : Fin N =>
    if (i : ℕ) = 0 then Complex.I else if (i : ℕ) = 1 then -Complex.I else 1

/-- The rotation `[[0, 1], [-1, 0]] ⊕ 1`, realized as `diag(1, -1, 1, …)` times the
permutation matrix of the transposition `0 ↔ 1`. -/
noncomputable def sunSwapRot : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N => if (i : ℕ) = 1 then -(1 : ℂ) else 1)
    * (sunSwap01 hN).permMatrix ℂ

theorem sunDiagSign_apply (i k : Fin N) :
    sunDiagSign i k =
      if i = k then
        (if (i : ℕ) = 0 then (Complex.I : ℂ) else if (i : ℕ) = 1 then -Complex.I else 1)
      else 0 :=
  Matrix.diagonal_apply _ _ _

theorem sunDiagSign_00 :
    sunDiagSign (⟨0, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) = Complex.I := by
  rw [sunDiagSign, Matrix.diagonal_apply, if_pos rfl]
  simp

theorem sunDiagSign_11 :
    sunDiagSign (⟨1, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) = -Complex.I := by
  rw [sunDiagSign, Matrix.diagonal_apply, if_pos rfl]
  simp

theorem sunSwapRot_apply_01 :
    sunSwapRot hN (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) = 1 := by
  rw [sunSwapRot, Matrix.diagonal_mul]
  simp [sunSwap01, Equiv.swap_apply_left]

theorem sunSwapRot_apply_10 :
    sunSwapRot hN (⟨1, by omega⟩ : Fin N) (⟨0, by omega⟩ : Fin N) = -1 := by
  rw [sunSwapRot, Matrix.diagonal_mul]
  simp [sunSwap01, Equiv.swap_apply_right]

/-- The product of the diagonal sign entries is `1`. -/
theorem prod_signDiag (hN : 2 ≤ N) :
    ∏ i : Fin N,
        (if (i : ℕ) = 0 then (Complex.I : ℂ) else if (i : ℕ) = 1 then -Complex.I else 1)
      = 1 := by
  have ha : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hb : (⟨1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hab : (⟨1, by omega⟩ : Fin N) ≠ (⟨0, by omega⟩ : Fin N) := by
    intro hc
    exact absurd (congrArg Fin.val hc) (by simp)
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨hab, hb⟩)]
  rw [Finset.prod_eq_one (fun x hx => by
    have h1 : x ≠ (⟨1, by omega⟩ : Fin N) := (Finset.mem_erase.mp hx).1
    have h0 : x ≠ (⟨0, by omega⟩ : Fin N) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hx0 : (x : ℕ) ≠ 0 := fun hc => h0 (Fin.val_injective (by rw [hc]))
    have hx1 : (x : ℕ) ≠ 1 := fun hc => h1 (Fin.val_injective (by rw [hc]))
    rw [if_neg hx0, if_neg hx1])]
  simp [Complex.I_mul_I]

/-- The sum of the diagonal sign entries is `N - 2`. -/
theorem sum_signDiag (hN : 2 ≤ N) :
    ∑ i : Fin N,
        (if (i : ℕ) = 0 then (Complex.I : ℂ) else if (i : ℕ) = 1 then -Complex.I else 1)
      = (N : ℂ) - 2 := by
  have ha : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hb : (⟨1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hab : (⟨1, by omega⟩ : Fin N) ≠ (⟨0, by omega⟩ : Fin N) := by
    intro hc
    exact absurd (congrArg Fin.val hc) (by simp)
  rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _
    (Finset.mem_erase.mpr ⟨hab, hb⟩)]
  rw [Finset.sum_congr rfl (fun x hx => by
    have h1 : x ≠ (⟨1, by omega⟩ : Fin N) := (Finset.mem_erase.mp hx).1
    have h0 : x ≠ (⟨0, by omega⟩ : Fin N) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hx0 : (x : ℕ) ≠ 0 := fun hc => h0 (Fin.val_injective (by rw [hc]))
    have hx1 : (x : ℕ) ≠ 1 := fun hc => h1 (Fin.val_injective (by rw [hc]))
    rw [if_neg hx0, if_neg hx1])]
  have he : ((Finset.univ.erase (⟨0, by omega⟩ : Fin N)).erase (⟨1, by omega⟩ : Fin N)).card
      = N - 2 := by
    have h2 : (⟨0, by omega⟩ : Fin N) ≠ (⟨1, by omega⟩ : Fin N) := by
      intro hc
      exact absurd (congrArg Fin.val hc) (by simp)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem ha, Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_const, he, nsmul_one, Nat.cast_sub (show (2 : ℕ) ≤ N from hN)]
  simp

theorem sunDiagSign_mem (hN : 2 ≤ N) :
    sunDiagSign ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · rw [sunDiagSign, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply, Matrix.one_apply, if_pos rfl, if_pos rfl, Pi.star_apply]
      rcases fin_val_cases i with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
      · rw [if_pos h0]; exact star_I_mul_I
      · rw [if_neg h0, if_pos h1]; exact star_negI_mul_negI
      · rw [if_neg h0, if_neg h1]; simp
    · rw [Matrix.diagonal_apply, Matrix.one_apply, if_neg h, if_neg h]
  · rw [sunDiagSign, Matrix.det_diagonal]
    exact prod_signDiag hN

theorem sunSwapRot_mem :
    sunSwapRot hN ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · rw [sunSwapRot, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_permMatrix, mul_assoc]
    have hDD : Matrix.conjTranspose
          (Matrix.diagonal (fun i : Fin N => if (i : ℕ) = 1 then -(1 : ℂ) else 1))
        * (Matrix.diagonal (fun i : Fin N => if (i : ℕ) = 1 then -(1 : ℂ) else 1)) = 1 := by
      ext i j
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Pi.star_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, if_pos rfl]
        by_cases h1 : (i : ℕ) = 1
        · rw [if_pos h1]; simp
        · rw [if_neg h1]; simp
      · rw [if_neg h, if_neg h, mul_zero]
    have hPP : (sunSwap01 hN)⁻¹.permMatrix ℂ * (sunSwap01 hN).permMatrix ℂ = 1 := by
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    rw [← mul_assoc
      (Matrix.conjTranspose (Matrix.diagonal (fun i : Fin N => if (i : ℕ) = 1 then -(1 : ℂ) else 1)))
      (Matrix.diagonal (fun i : Fin N => if (i : ℕ) = 1 then -(1 : ℂ) else 1))
      ((sunSwap01 hN).permMatrix ℂ), hDD, one_mul, hPP]
  · rw [sunSwapRot, Matrix.det_mul, Matrix.det_diagonal]
    have hD : ∏ i : Fin N, (if (i : ℕ) = 1 then -(1 : ℂ) else 1) = -1 := by
      have hb : (⟨1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hb, Finset.prod_eq_one (fun x hx => by
        have h1 : x ≠ (⟨1, by omega⟩ : Fin N) := (Finset.mem_erase.mp hx).1
        have hx1 : (x : ℕ) ≠ 1 := fun hc => h1 (Fin.val_injective (by rw [hc]))
        rw [if_neg hx1])]
      simp
    rw [sunSwap01, hD, Matrix.det_permutation,
      Equiv.Perm.sign_swap (by
        intro hc
        exact absurd (congrArg Fin.val hc) (by simp))]
    simp

/-- The diagonal sign matrix and the `[[0, 1], [-1, 0]]` rotation do not commute:
`(a * b) 0 1 = i` while `(b * a) 0 1 = -i`. -/
theorem sun_nonabelian (hN : 2 ≤ N) : ∃ a b : SUN N, a * b ≠ b * a := by
  refine ⟨⟨sunDiagSign, sunDiagSign_mem hN⟩, ⟨sunSwapRot hN, sunSwapRot_mem hN⟩, ?_⟩
  intro hne
  have h : sunDiagSign * sunSwapRot hN = sunSwapRot hN * sunDiagSign := by
    simpa using congrArg Subtype.val hne
  have hP0 : ∀ k : Fin N, (sunSwap01 hN).permMatrix ℂ (⟨0, by omega⟩ : Fin N) k
      = if (⟨1, by omega⟩ : Fin N) = k then (1 : ℂ) else 0 := by
    intro k
    rw [show (sunSwap01 hN).permMatrix ℂ (⟨0, by omega⟩ : Fin N) k
        = if (⟨1, by omega⟩ : Fin N) = k then (1 : ℂ) else 0 from by
      simp [sunSwap01, Equiv.swap_apply_left]]
  have hA : ∀ k : Fin N, sunDiagSign k (⟨1, by omega⟩ : Fin N)
      = if (⟨1, by omega⟩ : Fin N) = k then (-Complex.I : ℂ) else 0 := by
    intro k
    by_cases hk : (⟨1, by omega⟩ : Fin N) = k
    · rw [if_pos hk, ← hk, sunDiagSign_11 hN]
    · rw [sunDiagSign_apply, if_neg (fun hc => hk hc.symm), if_neg hk]
  have hrhs : (sunSwapRot hN * sunDiagSign (N := N)) (⟨0, by omega⟩ : Fin N)
      (⟨1, by omega⟩ : Fin N) = -Complex.I := by
    rw [sunSwapRot, mul_assoc, Matrix.diagonal_mul,
      if_neg (show ¬((0 : ℕ) = 1) from by omega), one_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)]
    · rw [hP0 (⟨1, by omega⟩ : Fin N), if_pos rfl, hA (⟨1, by omega⟩ : Fin N),
        if_pos rfl, one_mul]
    · intro k _ hk
      rw [hP0 k, if_neg (fun hc : (⟨1, by omega⟩ : Fin N) = k => hk hc.symm), zero_mul]
    · simp
  have h01 : (sunDiagSign (N := N) * sunSwapRot hN) (⟨0, by omega⟩ : Fin N)
      (⟨1, by omega⟩ : Fin N) = Complex.I := by
    rw [Matrix.mul_apply]
    simp [sunDiagSign_apply, sunSwapRot_apply_01]
  have hne2 : (Complex.I : ℂ) ≠ -Complex.I := by
    intro hc
    have h2 := congrArg (fun z : ℂ => (Complex.I : ℂ) * z) hc
    simp only [] at h2
    rw [mul_neg, Complex.I_mul_I] at h2
    norm_num at h2
  have hpoint :
      (sunDiagSign (N := N) * sunSwapRot hN) (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N)
      = (sunSwapRot hN * sunDiagSign (N := N)) (⟨0, by omega⟩ : Fin N)
        (⟨1, by omega⟩ : Fin N) :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ =>
      M (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N)) h
  exact hne2 (h01.symm.trans (hpoint.trans hrhs))

/-- The defining character `g ↦ tr(g)` of `SU(N)`. -/
noncomputable def sunTraceChar : ClassFunction (SUN N) where
  toFun := fun g => Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)
  conj_invariant := by
    intro g h
    show Matrix.trace ((↑(g * h * g⁻¹) : Matrix (Fin N) (Fin N) ℂ))
        = Matrix.trace ((↑h : Matrix (Fin N) (Fin N) ℂ))
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul,
      ← Matrix.star_eq_inv g, Matrix.specialUnitaryGroup.coe_star,
      mul_assoc, Matrix.trace_mul_comm, mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp g.prop.1, Matrix.mul_one]

theorem sunTraceChar_one (N : ℕ) :
    (sunTraceChar (N := N)).toFun 1 = (N : ℂ) := by
  show Matrix.trace ((1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) = (N : ℂ)
  have h1 : ((1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [h1, Matrix.trace_one, Fintype.card_fin]

/-- Conjunct 6 of `CompactSimpleLieGroup` for `SU(N)`: the defining trace character
has dimension `N ≥ 2` and is nonconstant (it drops by `2` on the sign matrix). -/
theorem sun_has_fundamental_character (hN : 2 ≤ N) :
    ∃ χ : ClassFunction (SUN N),
      2 ≤ (χ.toFun 1).re ∧ ∃ g : SUN N, χ.toFun g ≠ χ.toFun 1 := by
  refine ⟨sunTraceChar, ?_, ⟨sunDiagSign, sunDiagSign_mem hN⟩, ?_⟩
  · rw [sunTraceChar_one]
    rw [Complex.natCast_re]
    exact_mod_cast hN
  · have hval : (sunTraceChar (N := N)).toFun ⟨sunDiagSign, sunDiagSign_mem hN⟩
        = ((N : ℂ) - 2) := by
      show Matrix.trace (sunDiagSign (N := N)) = ((N : ℂ) - 2)
      rw [sunDiagSign, Matrix.trace_diagonal]
      exact sum_signDiag hN
    rw [hval, sunTraceChar_one]
    intro hc
    have h3 := congrArg (fun z : ℂ => z - (N : ℂ)) hc
    ring_nf at h3
    norm_num at h3

end NonAbelianCharacter

end Judge.DeepMindSUNBundle
