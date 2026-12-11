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

open Judge.DeepMindSUNLie Judge.DeepMindLieExtract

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
      expSU_adjoint_conj, hasDerivAt_expSU_conj, ?_⟩
    exact expSU_local_homeo_data N

end Judge.DeepMindSUNBundle
