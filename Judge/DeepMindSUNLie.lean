module

import Mathlib
import Judge.DeepMindYangMills
import Imscribing.YangMills.SUNHaar

/-!
# Concrete `su(N)` matrix Lie algebra for the Yang-Mills inhabitant

The classical layer of `CurvaturePolynomialAlgebra` needs a concrete model of
`Lie(SU(N))` with:

* an explicit bracket, inner form `⟨X, Y⟩ = -2 Tr(XY)`,
* an explicit long-root `su(2)` triple with the minimality property,
* the Casimir identity `Tr(ad_X ad_Y) = -C₂ ⟨X, Y⟩` with `C₂ = N`,
* the full exponential block for the matrix exponential on `su(N)`.

Everything is entrywise concrete; the only analytic inputs are Mathlib's
`Matrix.exp` (series), its derivative, and the Hermitian spectral theorem.
-/

namespace Judge.DeepMindSUNLie

open Matrix BigOperators ComplexConjugate

/-! ### The real vector space of skew-Hermitian traceless matrices -/

/-- Skew-Hermitian: `Xᴴ = -X`. -/
def IsSkewHerm {n : Type*} [DecidableEq n] [Fintype n] (X : Matrix n n ℂ) : Prop :=
  Xᴴ = -X

theorem isSkewHerm_entry {n : Type*} [DecidableEq n] [Fintype n] {X : Matrix n n ℂ}
    (h : IsSkewHerm X) (i j : n) : star (X j i) = -X i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.conjTranspose_apply] using this

theorem isSkewHerm_entry' {n : Type*} [DecidableEq n] [Fintype n] {X : Matrix n n ℂ}
    (h : IsSkewHerm X) (i j : n) : star (X i j) = -X j i :=
  isSkewHerm_entry h j i

theorem isSkewHerm_of_entry {n : Type*} [DecidableEq n] [Fintype n] {X : Matrix n n ℂ}
    (h : ∀ i j, star (X j i) = -X i j) : IsSkewHerm X := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using h i j

theorem isSkewHerm_zero {n : Type*} [DecidableEq n] [Fintype n] :
    IsSkewHerm (0 : Matrix n n ℂ) := by
  simp [IsSkewHerm]

theorem isSkewHerm_add {n : Type*} [DecidableEq n] [Fintype n] {X Y : Matrix n n ℂ}
    (hX : IsSkewHerm X) (hY : IsSkewHerm Y) : IsSkewHerm (X + Y) := by
  rw [IsSkewHerm, Matrix.conjTranspose_add, hX, hY]
  abel

theorem isSkewHerm_neg {n : Type*} [DecidableEq n] [Fintype n] {X : Matrix n n ℂ}
    (hX : IsSkewHerm X) : IsSkewHerm (-X) := by
  rw [IsSkewHerm, Matrix.conjTranspose_neg, hX]

theorem isSkewHerm_smul_real {n : Type*} [DecidableEq n] [Fintype n] (c : ℝ)
    {X : Matrix n n ℂ} (hX : IsSkewHerm X) : IsSkewHerm (c • X) := by
  rw [IsSkewHerm, Matrix.conjTranspose_smul, hX]
  simp

theorem isSkewHerm_bracket {n : Type*} [DecidableEq n] [Fintype n] {X Y : Matrix n n ℂ}
    (hX : IsSkewHerm X) (hY : IsSkewHerm Y) : IsSkewHerm (X * Y - Y * X) := by
  rw [IsSkewHerm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hX, hY]
  simp [neg_mul, mul_neg]

/-- `su(N)` as a real submodule of the matrix space. -/
def suNRealSubmodule (N : ℕ) [DecidableEq (Fin N)] :
    Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | IsSkewHerm X ∧ Matrix.trace X = 0}
  add_mem' := by
    rintro X Y ⟨hX, tX⟩ ⟨hY, tY⟩
    exact ⟨isSkewHerm_add hX hY, by rw [Matrix.trace_add, tX, tY]; ring⟩
  zero_mem' := ⟨isSkewHerm_zero, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, tX⟩
    refine ⟨isSkewHerm_smul_real c hX, ?_⟩
    rw [Matrix.trace_smul, tX]
    simp

/-- The concrete Lie algebra `su(N)`: skew-Hermitian traceless matrices. -/
abbrev suN (N : ℕ) [DecidableEq (Fin N)] : Type :=
  ↥(suNRealSubmodule N)

instance (N : ℕ) [DecidableEq (Fin N)] : Inhabited (suN N) := ⟨⟨0, by simp⟩⟩

/-- The bracket as a raw bilinear operation on representatives. -/
noncomputable def lieBrRaw (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    Matrix (Fin N) (Fin N) ℂ := X.1 * Y.1 - Y.1 * X.1

theorem lieBrRaw_mem (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    lieBrRaw N X Y ∈ suNRealSubmodule N := by
  refine ⟨isSkewHerm_bracket X.2.1 Y.2.1, ?_⟩
  show (X.1 * Y.1 - Y.1 * X.1).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm]
  simp

/-! ### Instances on `su(N)` -/

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : AddCommGroup (suN N) :=
  inferInstanceAs (AddCommGroup ↥(suNRealSubmodule N))

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : Module ℝ (suN N) :=
  inferInstanceAs (Module ℝ ↥(suNRealSubmodule N))

instance (N : ℕ) [DecidableEq (Fin N)] : TopologicalSpace (suN N) :=
  inferInstanceAs (TopologicalSpace ↥(suNRealSubmodule N))

instance (N : ℕ) [DecidableEq (Fin N)] : IsTopologicalAddGroup (suN N) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(suNRealSubmodule N))

instance (N : ℕ) [DecidableEq (Fin N)] : ContinuousSMul ℝ (suN N) :=
  inferInstanceAs (ContinuousSMul ℝ ↥(suNRealSubmodule N))

instance (N : ℕ) [DecidableEq (Fin N)] : T2Space (suN N) :=
  inferInstanceAs (T2Space ↥(suNRealSubmodule N))

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : FiniteDimensional ℝ (suN N) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(suNRealSubmodule N))

/-- The Lie bracket on `su(N)`. -/
noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : Bracket (suN N) (suN N) :=
  ⟨fun X Y => ⟨lieBrRaw N X Y, lieBrRaw_mem N X Y⟩⟩

theorem suN_bracket_apply (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    ⁅X, Y⁆.1 = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- Entrywise form of the bracket identity, via the coercion. -/
theorem suN_bracket_coe (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    (↑⁅X, Y⁆ : Matrix (Fin N) (Fin N) ℂ) = X.1 * Y.1 - Y.1 * X.1 := rfl

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : LieRing (suN N) :=
  { (inferInstanceAs (AddCommGroup (suN N))) with
    add_lie := by
      intro x y z
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_add]
      simp [mul_add, add_mul]
      abel
    lie_add := by
      intro x y z
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_add]
      simp [mul_add, add_mul]
      abel
    lie_self := by
      intro x
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, sub_self, Submodule.coe_zero]
    leibniz_lie := by
      intro x y z
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_add]
      simp only [mul_sub_left_distrib, mul_sub_right_distrib, mul_assoc]
      abel }

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : LieAlgebra ℝ (suN N) :=
  { (inferInstanceAs (Module ℝ (suN N))) with
    lie_smul := by
      intro t x y
      refine Subtype.ext ?_
      simp only [suN_bracket_coe, Submodule.coe_smul]
      simp [smul_sub, smul_mul_assoc, mul_smul_comm]
      }

/-! ### The adjoint action of `SU(N)` on `su(N)` -/

/-- `SU(N)` as the group of unitary `N × N` complex matrices with determinant 1. -/
abbrev SU (N : ℕ) [DecidableEq (Fin N)] : Type :=
  Matrix.specialUnitaryGroup (Fin N) ℂ

theorem suNconj_herm (N : ℕ) [DecidableEq (Fin N)] (g : SU N) :
    (g.1)ᴴ * g.1 = 1 := g.prop.1.1

theorem suNconj_mul (N : ℕ) [DecidableEq (Fin N)] (g : SU N)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    g.1 * A * (g.1)ᴴ * (g.1 * B * (g.1)ᴴ) = g.1 * (A * B) * (g.1)ᴴ := by
  have hg := suNconj_herm N g
  rw [Matrix.mul_assoc (g.1 * A) (g.1)ᴴ (g.1 * B * (g.1)ᴴ),
    Matrix.mul_assoc g.1 A ((g.1)ᴴ * (g.1 * B * (g.1)ᴴ)),
    Matrix.mul_assoc g.1 B (g.1)ᴴ,
    ← Matrix.mul_assoc (g.1)ᴴ g.1 (B * (g.1)ᴴ),
    hg, Matrix.one_mul,
    ← Matrix.mul_assoc g.1 A (B * (g.1)ᴴ),
    ← Matrix.mul_assoc (g.1 * A) B (g.1)ᴴ,
    ← Matrix.mul_assoc g.1 A B]

theorem suNconjMap_mem (N : ℕ) [DecidableEq (Fin N)] (g : SU N) (X : suN N) :
    g.1 * X.1 * (g.1)ᴴ ∈ suNRealSubmodule N := by
  refine ⟨?_, ?_⟩
  · rw [IsSkewHerm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, X.2.1]
    simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle, suNconj_herm N g, Matrix.one_mul, X.2.2]

/-- The adjoint action of `SU(N)` on `su(N)`: conjugation `X ↦ g X g⁻¹`. -/
noncomputable def suNconjMap (N : ℕ) [DecidableEq (Fin N)] (g : SU N) :
    suN N →ₗ[ℝ] suN N where
  toFun X := ⟨g.1 * X.1 * (g.1)ᴴ, suNconjMap_mem N g X⟩
  map_add' := fun X Y => Subtype.ext (by
    simp only [Submodule.coe_add]
    simp [mul_add, add_mul])
  map_smul' := fun c X => Subtype.ext (by
    simp only [Submodule.coe_smul]
    simp [mul_smul_comm])

theorem suNconjMap_apply (N : ℕ) [DecidableEq (Fin N)] (g : SU N) (X : suN N) :
    suNconjMap N g X = ⟨g.1 * X.1 * (g.1)ᴴ, suNconjMap_mem N g X⟩ := rfl

theorem suNconjMap_coe (N : ℕ) [DecidableEq (Fin N)] (g : SU N) (X : suN N) :
    (suNconjMap N g X : Matrix (Fin N) (Fin N) ℂ) = g.1 * X.1 * (g.1)ᴴ := rfl

theorem suNconjMap_one (N : ℕ) [DecidableEq (Fin N)] (X : suN N) :
    suNconjMap N (1 : SU N) X = X := by
  refine Subtype.ext ?_
  show (1 : SU N).1 * X.1 * ((1 : SU N).1)ᴴ = X.1
  simp

theorem suNconjMap_mul (N : ℕ) [DecidableEq (Fin N)] (g h : SU N) (X : suN N) :
    suNconjMap N (g * h) X = suNconjMap N g (suNconjMap N h X) := by
  refine Subtype.ext ?_
  show g.1 * h.1 * X.1 * (g.1 * h.1)ᴴ = g.1 * (h.1 * X.1 * (h.1)ᴴ) * (g.1)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem suNconjMap_bracket (N : ℕ) [DecidableEq (Fin N)] (g : SU N) (X Y : suN N) :
    suNconjMap N g ⁅X, Y⁆ = ⁅suNconjMap N g X, suNconjMap N g Y⁆ := by
  refine Subtype.ext ?_
  show g.1 * (X.1 * Y.1 - Y.1 * X.1) * (g.1)ᴴ =
    g.1 * X.1 * (g.1)ᴴ * (g.1 * Y.1 * (g.1)ᴴ) -
      g.1 * Y.1 * (g.1)ᴴ * (g.1 * X.1 * (g.1)ᴴ)
  rw [Matrix.mul_sub, Matrix.sub_mul, suNconj_mul N g X.1 Y.1, suNconj_mul N g Y.1 X.1]

/-! ### The normalized invariant form ⟨X, Y⟩ = -2 Re(Tr(XY)) -/

/-- Pointwise formula for the normalized inner form. -/
noncomputable def suNInnerF (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) : ℝ :=
  -2 * (X.1 * Y.1).trace.re

/-- The normalized real inner form on `su(N)`: `⟨X, Y⟩ = -2 Re(Tr(XY))`. -/
noncomputable def suNInner (N : ℕ) [DecidableEq (Fin N)] :
    suN N →ₗ[ℝ] suN N →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := suNInnerF N X
      map_add' := fun Y Z => by
        simp only [suNInnerF, Submodule.coe_add, Matrix.mul_add, Matrix.trace_add,
          Complex.add_re]
        ring
      map_smul' := fun c Y => by
        simp only [suNInnerF, Submodule.coe_smul, mul_smul_comm, Matrix.trace_smul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' := fun X Y => by
    ext Z
    simp only [suNInnerF, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    ring
  map_smul' := fun c X => by
    ext Z
    simp only [suNInnerF, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply, smul_eq_mul]
    ring

theorem suNInner_apply (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    suNInner N X Y = suNInnerF N X Y := rfl

theorem suNInner_symm (N : ℕ) [DecidableEq (Fin N)] (X Y : suN N) :
    suNInner N X Y = suNInner N Y X := by
  rw [suNInner_apply, suNInner_apply, suNInnerF, suNInnerF, Matrix.trace_mul_comm]

theorem suNInner_conj (N : ℕ) [DecidableEq (Fin N)] (g : SU N) (X Y : suN N) :
    suNInner N (suNconjMap N g X) (suNconjMap N g Y) = suNInner N X Y := by
  rw [suNInner_apply, suNInner_apply, suNInnerF, suNInnerF, suNconjMap_coe, suNconjMap_coe,
    suNconj_mul N g X.1 Y.1, Matrix.trace_mul_cycle, suNconj_herm N g, Matrix.one_mul]

/-- The diagonal form of `⟨X, X⟩`: twice the entrywise squared norm. -/
theorem suNInner_self (N : ℕ) [DecidableEq (Fin N)] (X : suN N) :
    suNInner N X X = 2 * ∑ i, ∑ j, Complex.normSq (X.1 i j) := by
  rw [suNInner_apply, suNInnerF]
  have hji : ∀ a b, X.1 b a = -conj (X.1 a b) := by
    intro a b
    have h := isSkewHerm_entry X.2.1 a b
    simp only [Complex.star_def] at h
    have h2 := congrArg conj h
    simp at h2
    exact h2
  have hterm : ∀ i j, (X.1 i j * X.1 j i : ℂ) = -(↑(Complex.normSq (X.1 i j)) : ℂ) := by
    intro i j
    rw [hji i j, mul_neg, Complex.mul_conj]
  have htrace : (X.1 * X.1).trace.re = -∑ i, ∑ j, Complex.normSq (X.1 i j) := by
    have h1 : (X.1 * X.1).trace = ∑ i, ∑ j, (X.1 i j * X.1 j i : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    calc (X.1 * X.1).trace.re
        = (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) (∑ i, ∑ j, (X.1 i j * X.1 j i : ℂ)) := by rw [h1]; rfl
      _ = ∑ i, (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) (∑ j, (X.1 i j * X.1 j i : ℂ)) :=
          map_sum _ _ _
      _ = ∑ i, ∑ j, (Complex.reCLM : ℂ →ₗ[ℝ] ℝ) (X.1 i j * X.1 j i) := by
          refine Finset.sum_congr rfl fun i _ => map_sum _ _ _
      _ = ∑ i, ∑ j, -(Complex.normSq (X.1 i j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hterm i j, map_neg (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)]
          rfl
      _ = -∑ i, ∑ j, Complex.normSq (X.1 i j) := by simp
  rw [htrace]
  ring

theorem suNInner_pos (N : ℕ) [DecidableEq (Fin N)] (X : suN N) (hX : X ≠ 0) :
    0 < suNInner N X X := by
  rw [suNInner_self]
  have hX1 : X.1 ≠ 0 := fun h => hX (Subtype.ext h)
  have hex : ∃ i j, X.1 i j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hX1 (Matrix.ext hcon)
  obtain ⟨i, j, hij⟩ := hex
  have hnn : ∀ i j, 0 ≤ Complex.normSq (X.1 i j) := fun i j => Complex.normSq_nonneg _
  have hpos : 0 < Complex.normSq (X.1 i j) := (Complex.normSq_pos).2 hij
  have houter : 0 < ∑ j, Complex.normSq (X.1 i j) :=
    Finset.sum_pos' (fun k _ => hnn i k) ⟨j, Finset.mem_univ j, hpos⟩
  have hsum : 0 < ∑ i, ∑ j, Complex.normSq (X.1 i j) :=
    Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => hnn k l)
      ⟨i, Finset.mem_univ i, houter⟩
  exact mul_pos two_pos hsum


/-! ### Invariance of the inner form under the bracket -/

/-- Invariance: `⟨[X, Y], Z⟩ = ⟨X, [Y, Z]⟩`, from cyclicity of the matrix trace. -/
theorem suNInner_invariance (N : ℕ) [DecidableEq (Fin N)] (X Y Z : suN N) :
    suNInner N ⁅X, Y⁆ Z = suNInner N X ⁅Y, Z⁆ := by
  show -2 * (Matrix.trace ((X.1 * Y.1 - Y.1 * X.1) * Z.1)).re
      = -2 * (Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1))).re
  have key : Matrix.trace ((X.1 * Y.1 - Y.1 * X.1) * Z.1)
      = Matrix.trace (X.1 * (Y.1 * Z.1 - Z.1 * Y.1)) := by
    simp only [sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    have h1 : Matrix.trace (Y.1 * (X.1 * Z.1)) = Matrix.trace (X.1 * (Z.1 * Y.1)) := by
      rw [← Matrix.mul_assoc Y.1 X.1 Z.1, Matrix.trace_mul_cycle Y.1 X.1 Z.1,
        Matrix.trace_mul_cycle Z.1 Y.1 X.1, ← Matrix.mul_assoc X.1 Z.1 Y.1]
    rw [h1]
  rw [key]

/-- Skew-invariance corollary: `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`. -/
theorem suNInner_skew (N : ℕ) [DecidableEq (Fin N)] (X Y Z : suN N) :
    suNInner N ⁅X, Y⁆ Z = -suNInner N Y ⁅X, Z⁆ := by
  have h1 : suNInner N ⁅X, Y⁆ Z = suNInner N X ⁅Y, Z⁆ := suNInner_invariance N X Y Z
  have h2 : suNInner N Y ⁅X, Z⁆ = suNInner N ⁅Y, X⁆ Z := (suNInner_invariance N Y X Z).symm
  have hbx : (⁅Y, X⁆ : suN N) = -⁅X, Y⁆ := Subtype.ext (by
    simp only [Submodule.coe_neg, suN_bracket_coe]
    abel)
  have h3 : suNInner N ⁅Y, X⁆ Z = -suNInner N ⁅X, Y⁆ Z := by
    calc suNInner N ⁅Y, X⁆ Z = suNInner N (-⁅X, Y⁆) Z := by rw [hbx]
      _ = -suNInner N ⁅X, Y⁆ Z := by
          rw [map_neg, LinearMap.neg_apply]
  rw [h2, h3, h1, neg_neg]

/-! ### The su(2) Pauli triple inside su(N) -/

section TripleSU2

variable (N : ℕ)

noncomputable def su2XMat : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) = 0 then Complex.I / 2
    else if (i : ℕ) = 1 then -Complex.I / 2 else 0

noncomputable def su2YMat : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then Complex.I / 2
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then Complex.I / 2 else 0

noncomputable def su2ZMat : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -(1 / 2 : ℂ)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 / 2 else 0

theorem su2XMat_apply (i j : Fin N) :
    su2XMat N i j = if i = j then (if (i : ℕ) = 0 then Complex.I / 2
      else if (i : ℕ) = 1 then -Complex.I / 2 else 0) else 0 := rfl

theorem su2XMat_apply' (i j : Fin N) :
    su2XMat N i j = if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 then Complex.I / 2
      else if (i : ℕ) = 1 then -Complex.I / 2 else 0) else 0 := by
  rw [su2XMat_apply]
  by_cases h : (i : ℕ) = (j : ℕ)
  · rw [if_pos h, if_pos (Fin.val_injective h)]
  · rw [if_neg (fun hc => h (congrArg Fin.val hc)), if_neg h]

theorem su2YMat_apply (i j : Fin N) :
    su2YMat N i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then Complex.I / 2
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then Complex.I / 2 else 0 := rfl

theorem su2ZMat_apply (i j : Fin N) :
    su2ZMat N i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -(1 / 2 : ℂ)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 / 2 else 0 := rfl

theorem fin_val_cases {N : ℕ} (i : Fin N) :
    ((i : ℕ) = 0 ∧ (i : ℕ) ≠ 1) ∨ ((i : ℕ) = 1 ∧ (i : ℕ) ≠ 0) ∨
      ((i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1) := by
  rcases Nat.lt_or_ge (i : ℕ) 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem su2XMat_diag_val (i : Fin N) :
    su2XMat N i i = if (i : ℕ) = 0 then Complex.I / 2
      else if (i : ℕ) = 1 then -Complex.I / 2 else 0 := by
  rw [su2XMat_apply, if_pos rfl]

theorem su2YMat_diag_zero (i : Fin N) : su2YMat N i i = 0 := by
  rw [su2YMat_apply, if_neg (show ¬((i : ℕ) = 0 ∧ (i : ℕ) = 1) from fun hc => absurd hc.1 (by omega)),
    if_neg (show ¬((i : ℕ) = 1 ∧ (i : ℕ) = 0) from fun hc => absurd hc.1 (by omega))]

theorem su2ZMat_diag_zero (i : Fin N) : su2ZMat N i i = 0 := by
  rw [su2ZMat_apply, if_neg (show ¬((i : ℕ) = 0 ∧ (i : ℕ) = 1) from fun hc => absurd hc.1 (by omega)),
    if_neg (show ¬((i : ℕ) = 1 ∧ (i : ℕ) = 0) from fun hc => absurd hc.1 (by omega))]

theorem halfI_sq : (Complex.I / 2 : ℂ) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
  have h : (Complex.I / 2 : ℂ) * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
  rw [h, Complex.I_mul_I]
  norm_num

theorem halfNegI_sq : ((-Complex.I) / 2 : ℂ) * ((-Complex.I) / 2 : ℂ) = -(1 / 4 : ℂ) := by
  have e : ((-Complex.I) / 2 : ℂ) = -(Complex.I / 2) := by ring
  rw [e, neg_mul_neg, halfI_sq]

theorem conj_two : conj (2 : ℂ) = 2 := Complex.ext_iff.2 ⟨rfl, by simp⟩

theorem halfI_conj : conj (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) :=
  Complex.ext_iff.2 <| by
    constructor
    · simp only [Complex.conj_re, Complex.neg_re]
      norm_num
    · simp only [Complex.conj_im, Complex.neg_im]

theorem halfNegI_conj : conj ((-Complex.I) / 2 : ℂ) = Complex.I / 2 := by
  rw [show ((-Complex.I) / 2 : ℂ) = -(Complex.I / 2) from by ring, map_neg (starRingEnd ℂ),
    halfI_conj]
  ring

theorem su2XMat_skew : (su2XMat N)ᴴ = -su2XMat N := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, su2XMat_apply, su2XMat_apply]
  by_cases hij : i = j
  · subst hij
    rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩
    · rw [if_pos rfl, if_pos hI, halfI_conj]
    · rw [if_pos rfl, if_neg (show ¬((i : ℕ) = 0) by omega), if_pos hI, halfNegI_conj]
      ring
    · rw [if_pos rfl, if_neg (show ¬((i : ℕ) = 0) by omega),
        if_neg (show ¬((i : ℕ) = 1) by omega)]
      simp
  · rw [if_neg (show ¬(j = i) from fun hc => hij hc.symm), if_neg hij]
    simp

theorem su2YMat_skew : (su2YMat N)ᴴ = -su2YMat N := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, su2YMat_apply, su2YMat_apply]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
  rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
  simp [conj_two, *] <;> ring

theorem su2ZMat_skew : (su2ZMat N)ᴴ = -su2ZMat N := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, su2ZMat_apply, su2ZMat_apply]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
  rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
  simp [conj_two, *]

theorem su2XMat_trace (hN : 2 ≤ N) : (su2XMat N).trace = 0 := by
  have h : (su2XMat N).trace = ∑ i, su2XMat N i i := by simp [Matrix.trace, Matrix.diag]
  rw [h]
  have key : ∀ i : Fin N, su2XMat N i i =
      (if (i : ℕ) = 0 then (Complex.I / 2 : ℂ) else 0)
      + (if (i : ℕ) = 1 then (-(Complex.I / 2 : ℂ)) else 0) := by
    intro i
    rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩
    · rw [su2XMat_diag_val, if_pos hI, if_neg hIn1, if_pos hI]
      ring
    · rw [su2XMat_diag_val, if_neg hIn0, if_pos hI, if_neg hIn0, if_pos hI]
      ring
    · rw [su2XMat_diag_val, if_neg hI0, if_neg hI1, if_neg hI0, if_neg hI1]
      ring
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  have s0 : ∑ i : Fin N, (if (i : ℕ) = 0 then (Complex.I / 2 : ℂ) else 0) = (Complex.I / 2 : ℂ) := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun k _ hk => if_neg (fun hc => hk (Fin.val_injective hc)))
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rfl
  have s1 : ∑ i : Fin N, (if (i : ℕ) = 1 then (-(Complex.I / 2 : ℂ)) else 0) = -(Complex.I / 2 : ℂ) := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)
      (fun k _ hk => if_neg (fun hc => hk (Fin.val_injective hc)))
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rfl
  rw [s0, s1]
  ring

theorem su2YMat_trace : (su2YMat N).trace = 0 := by
  have h : (su2YMat N).trace = ∑ i, su2YMat N i i := by simp [Matrix.trace, Matrix.diag]
  rw [h]
  exact Finset.sum_eq_zero (fun i _ => su2YMat_diag_zero N i)

theorem su2ZMat_trace : (su2ZMat N).trace = 0 := by
  have h : (su2ZMat N).trace = ∑ i, su2ZMat N i i := by simp [Matrix.trace, Matrix.diag]
  rw [h]
  exact Finset.sum_eq_zero (fun i _ => su2ZMat_diag_zero N i)

theorem su2XY_apply (i j : Fin N) :
    (su2XMat N * su2YMat N - su2YMat N * su2XMat N) i j
      = su2YMat N i j * (su2XMat N i i - su2XMat N j j) := by
  rw [Matrix.sub_apply, su2XMat_diag_val, su2XMat_diag_val]
  simp only [su2XMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem cXY01 : (Complex.I / 2 : ℂ) * (Complex.I / 2 - -Complex.I / 2) = -(1 / 2 : ℂ) := by
  have h2 : (Complex.I / 2 : ℂ) * (-Complex.I / 2) = 1 / 4 := by
    have e : ((-Complex.I) / 2 : ℂ) = -(Complex.I / 2) := by ring
    rw [e, mul_neg, halfI_sq]
    ring
  rw [show ((Complex.I / 2 : ℂ) * (Complex.I / 2 - -Complex.I / 2))
      = (Complex.I / 2) * (Complex.I / 2) - (Complex.I / 2) * (-Complex.I / 2) from by ring,
    halfI_sq, h2]
  ring

theorem cXY10 : (Complex.I / 2 : ℂ) * ((-Complex.I) / 2 - Complex.I / 2) = 1 / 2 := by
  have h2 : (Complex.I / 2 : ℂ) * (-Complex.I / 2) = 1 / 4 := by
    have e : ((-Complex.I) / 2 : ℂ) = -(Complex.I / 2) := by ring
    rw [e, mul_neg, halfI_sq]
    ring
  rw [show ((Complex.I / 2 : ℂ) * ((-Complex.I) / 2 - Complex.I / 2))
      = (Complex.I / 2) * ((-Complex.I) / 2) - (Complex.I / 2) * (Complex.I / 2) from by ring,
    h2, halfI_sq]
  ring

theorem su2XYbracket (_hN : 2 ≤ N) :
    su2XMat N * su2YMat N - su2YMat N * su2XMat N = su2ZMat N := by
  ext i j
  rw [su2XY_apply, su2XMat_diag_val, su2XMat_diag_val]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
  rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
  simp only [su2YMat_apply, su2ZMat_apply, and_true, and_false, if_true, if_false,
    Nat.zero_ne_one, Nat.one_ne_zero, zero_mul, *]
  · exact cXY01
  · exact cXY10

theorem su2YZ_apply (hN : 2 ≤ N) (i j : Fin N) : (su2YMat N * su2ZMat N) i j =
    (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (Complex.I / 4 : ℂ) else 0) +
    (if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -(Complex.I / 4 : ℂ) else 0) := by
  rw [Matrix.mul_apply]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)
      (fun k _ hk => by
        simp [su2YMat_apply, hI, show (k : ℕ) ≠ 1 from fun hc => hk (Fin.val_injective hc)])
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
      rw [su2YMat_apply, su2ZMat_apply] <;>
      simp only [and_true, and_false, if_true, if_false, Nat.zero_ne_one,
        Nat.one_ne_zero, *] <;>
      ring
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun k _ hk => by
        simp [su2YMat_apply, hI, show (k : ℕ) ≠ 0 from fun hc => hk (Fin.val_injective hc)])
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
      rw [su2YMat_apply, su2ZMat_apply] <;>
      simp only [and_true, and_false, if_true, if_false, Nat.zero_ne_one,
        Nat.one_ne_zero, mul_zero, *] <;>
      ring
  · rw [Finset.sum_eq_zero (fun k _ => by simp [su2YMat_apply, hI0, hI1])]
    simp [hI0, hI1]

theorem su2ZY_apply (hN : 2 ≤ N) (i j : Fin N) : (su2ZMat N * su2YMat N) i j =
    (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then -(Complex.I / 4 : ℂ) else 0) +
    (if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (Complex.I / 4 : ℂ) else 0) := by
  rw [Matrix.mul_apply]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)
      (fun k _ hk => by
        simp [su2ZMat_apply, hI, show (k : ℕ) ≠ 1 from fun hc => hk (Fin.val_injective hc)])
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
      rw [su2ZMat_apply, su2YMat_apply] <;>
      simp only [and_true, and_false, if_true, if_false, Nat.zero_ne_one,
        Nat.one_ne_zero, mul_zero, *] <;>
      ring
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun k _ hk => by
        simp [su2ZMat_apply, hI, show (k : ℕ) ≠ 0 from fun hc => hk (Fin.val_injective hc)])
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
      rw [su2ZMat_apply, su2YMat_apply] <;>
      simp only [and_true, and_false, if_true, if_false, Nat.zero_ne_one,
        Nat.one_ne_zero, mul_zero, *] <;>
      ring
  · rw [Finset.sum_eq_zero (fun k _ => by simp [su2ZMat_apply, hI0, hI1])]
    simp [hI0, hI1]

theorem su2YZbracket (hN : 2 ≤ N) :
    su2YMat N * su2ZMat N - su2ZMat N * su2YMat N = su2XMat N := by
  ext i j
  rw [Matrix.sub_apply, su2YZ_apply N hN, su2ZY_apply N hN]
  by_cases hEq : i = j
  · subst hEq
    rw [su2XMat_diag_val]
    rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
    simp only [and_self, if_true, if_false, Nat.zero_ne_one,
      Nat.one_ne_zero, zero_add, add_zero, sub_self, *] <;>
    ring
  · rw [su2XMat_apply', if_neg (fun hc => hEq (Fin.val_injective hc))]
    rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
    rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
    simp only [and_true, and_false, if_true, if_false, Nat.zero_ne_one, Nat.one_ne_zero,
      zero_add, add_zero, sub_self, *]
    · exact absurd (Fin.val_injective (hI.trans hJ.symm)) hEq
    · exact absurd (Fin.val_injective (hI.trans hJ.symm)) hEq

theorem su2ZX_apply (i j : Fin N) : (su2ZMat N * su2XMat N) i j
    = su2ZMat N i j * su2XMat N j j := by
  simp only [su2XMat, Matrix.mul_diagonal, Matrix.diagonal_apply]
  rfl

theorem su2ZXbracket (_hN : 2 ≤ N) :
    su2ZMat N * su2XMat N - su2XMat N * su2ZMat N = su2YMat N := by
  ext i j
  rw [Matrix.sub_apply, su2ZX_apply, su2XMat_diag_val]
  simp only [su2XMat, Matrix.diagonal_mul]
  rw [su2YMat_apply]
  rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩ <;>
  rcases fin_val_cases j with ⟨hJ, hJn1⟩ | ⟨hJ, hJn0⟩ | ⟨hJ0, hJ1⟩ <;>
  simp only [su2ZMat_apply, and_true, and_false, if_true, if_false, Nat.zero_ne_one,
    Nat.one_ne_zero, mul_zero, zero_mul, sub_self, *]
  · ring
  · ring

theorem su2XMat_mem (hN : 2 ≤ N) : su2XMat N ∈ suNRealSubmodule N :=
  ⟨su2XMat_skew N, su2XMat_trace N hN⟩

theorem su2YMat_mem (_hN : 2 ≤ N) : su2YMat N ∈ suNRealSubmodule N :=
  ⟨su2YMat_skew N, su2YMat_trace N⟩

theorem su2ZMat_mem (_hN : 2 ≤ N) : su2ZMat N ∈ suNRealSubmodule N :=
  ⟨su2ZMat_skew N, su2ZMat_trace N⟩

theorem su2XMat_norm (hN : 2 ≤ N) :
    suNInnerF N ⟨su2XMat N, su2XMat_mem N hN⟩ ⟨su2XMat N, su2XMat_mem N hN⟩ = 1 := by
  rw [suNInnerF]
  have htr : (su2XMat N * su2XMat N).trace = ∑ i : Fin N, (su2XMat N * su2XMat N) i i := by
    simp [Matrix.trace, Matrix.diag]
  have key : ∀ i : Fin N, (su2XMat N * su2XMat N) i i
      = (if (i : ℕ) = 0 then (-(1 / 4 : ℂ)) else 0)
      + (if (i : ℕ) = 1 then (-(1 / 4 : ℂ)) else 0) := by
    intro i
    have hdd : (su2XMat N * su2XMat N) i i = su2XMat N i i * su2XMat N i i := by
      simp only [su2XMat, Matrix.diagonal_mul]
      rw [Matrix.diagonal_apply, if_pos rfl]
    rw [hdd, su2XMat_diag_val]
    rcases fin_val_cases i with ⟨hI, hIn1⟩ | ⟨hI, hIn0⟩ | ⟨hI0, hI1⟩
    · rw [if_pos hI, halfI_sq, if_pos hI, if_neg hIn1]
      ring
    · rw [if_neg hIn0, if_pos hI, halfNegI_sq, if_neg hIn0, if_pos hI]
      ring
    · rw [if_neg hI0, if_neg hI1, if_neg hI0, if_neg hI1]
      ring
  rw [htr, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  have s0 : ∑ i : Fin N, (if (i : ℕ) = 0 then (-(1 / 4 : ℂ)) else 0) = (-(1 / 4 : ℂ)) := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun k _ hk => if_neg (fun hc => hk (Fin.val_injective hc)))
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rfl
  have s1 : ∑ i : Fin N, (if (i : ℕ) = 1 then (-(1 / 4 : ℂ)) else 0) = (-(1 / 4 : ℂ)) := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)
      (fun k _ hk => if_neg (fun hc => hk (Fin.val_injective hc)))
      (fun hk => absurd (Finset.mem_univ _) hk)]
    rfl
  rw [s0, s1]
  norm_num

theorem su2XMat_nonzero (hN : 2 ≤ N) : su2XMat N ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h (⟨0, by omega⟩ : Fin N)) (⟨0, by omega⟩ : Fin N)
  rw [su2XMat_diag_val] at h0
  simp at h0
end TripleSU2

/-! ### Minimality of the su(2) triple norm (spectral argument) -/

section TripleMinimality

/-- Spectral-theoretic minimality: any nonzero element of a Lie triple system
`sl(n)` built from bracket relations has strictly positive Killing form. -/
theorem su2_triple_minimality_aux {n : ℕ} [DecidableEq (Fin n)] [Fintype (Fin n)]
    (Xm Ym Zm : Matrix (Fin n) (Fin n) ℂ)
    (hXs : star Xm = -Xm) (hXt : Matrix.trace Xm = 0) (hx : Xm ≠ 0)
    (r1 : Xm * Ym - Ym * Xm = Zm)
    (r2 : Ym * Zm - Zm * Ym = Xm)
    (r3 : Zm * Xm - Xm * Zm = Ym) :
    1 ≤ -2 * (Xm * Xm).trace.re := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin n) (Fin n) ℂ, H = (-Complex.I) • Xm := ⟨_, rfl⟩
  have hHs : star H = H := by
    rw [hH, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_neg,
      RCLike.star_def, Complex.conj_I, neg_neg, ← Matrix.star_eq_conjTranspose,
      hXs, smul_neg, neg_smul]
  have hHerm : H.IsHermitian := hHs
  have hHY : H * Ym - Ym * H = (-Complex.I) • Zm := by
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, r1]
  have hHZ : H * Zm - Zm * H = (Complex.I) • Ym := by
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← neg_sub, r3,
      smul_neg, neg_smul, neg_neg]
  have e : H * (H * Ym - Ym * H) - (H * Ym - Ym * H) * H = Ym := by
    rw [hHY, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hHZ,
      smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  -- unitary diagonalization machinery
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := ⟨_, rfl⟩
  have hU1 : star U * U = 1 := by
    rw [hU]
    exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hU2 : U * star U = 1 := by
    rw [hU]
    exact Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hU1b : ∀ B : Matrix (Fin n) (Fin n) ℂ, star U * (U * B) = B := by
    intro B
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hU2b : ∀ B : Matrix (Fin n) (Fin n) ℂ, U * (star U * B) = B := by
    intro B
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  -- diagonal matrix of eigenvalues
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) ℂ,
      D = Matrix.diagonal (fun k => ((hHerm.eigenvalues k : ℝ) : ℂ)) := ⟨_, rfl⟩
  -- conjugation of H by the eigenvector unitary is D
  have hDHU : star U * H * U = D := by
    rw [hD]
    have h := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [hU]
    exact h
  have hspec' : H = U * D * star U := by
    rw [← hDHU]
    simp only [Matrix.mul_assoc]
    rw [hU2, Matrix.mul_one, hU2b]
  -- conjugation by U is multiplicative and additive
  have hφmul : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      star U * (A * B) * U = (star U * A * U) * (star U * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [hU2b]
  have hφadd : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      star U * (A - B) * U = star U * A * U - star U * B * U := by
    intro A B
    rw [Matrix.mul_sub, Matrix.sub_mul]
  -- the bracket identity conjugates to the diagonal form
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin n) (Fin n) ℂ, W = star U * Ym * U := ⟨_, rfl⟩
  have hinner : star U * (H * Ym - Ym * H) * U = D * W - W * D := by
    rw [hφadd, hφmul, hφmul, hDHU, ← hWdef]
  have key : D * (D * W - W * D) - (D * W - W * D) * D = W := by
    have h1 : star U * (H * (H * Ym - Ym * H) - (H * Ym - Ym * H) * H) * U
        = star U * Ym * U := by
      rw [e]
    calc D * (D * W - W * D) - (D * W - W * D) * D
        = star U * (H * (H * Ym - Ym * H) - (H * Ym - Ym * H) * H) * U := by
          rw [hφadd, hφmul, hφmul, hDHU, hinner]
      _ = W := by rw [← hWdef] at h1; exact h1
  -- (the W-form is definitional)
  -- W is a conjugate of Ym, hence nonzero
  have hYne : Ym ≠ 0 := by
    intro hY
    apply hx
    rw [← r2, hY]
    simp
  have hYW : U * W * star U = Ym := by
    rw [hWdef]
    simp only [Matrix.mul_assoc]
    rw [hU2, Matrix.mul_one, hU2b]
  have hWne : W ≠ 0 := by
    intro hW
    apply hYne
    rw [← hYW, hW]
    simp
  -- entrywise spectral relation
  obtain ⟨p, q, hWpq⟩ : ∃ p q : Fin n, W p q ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hWne (Matrix.ext hcon)
  have hentry : ∀ a b : Fin n,
      W a b * ((hHerm.eigenvalues a : ℂ) - (hHerm.eigenvalues b : ℂ)) *
        ((hHerm.eigenvalues a : ℂ) - (hHerm.eigenvalues b : ℂ)) = W a b := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) key
    rw [hD] at h
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have h2 : W a b * ((hHerm.eigenvalues a : ℂ) - (hHerm.eigenvalues b : ℂ)) *
        ((hHerm.eigenvalues a : ℂ) - (hHerm.eigenvalues b : ℂ))
        = (hHerm.eigenvalues a : ℂ) * ((hHerm.eigenvalues a : ℂ) * W a b
          - W a b * (hHerm.eigenvalues b : ℂ))
        - ((hHerm.eigenvalues a : ℂ) * W a b - W a b * (hHerm.eigenvalues b : ℂ)) *
          (hHerm.eigenvalues b : ℂ) := by
      ring
    rw [h2, h]
  have hsq1 : ((hHerm.eigenvalues p : ℂ) - (hHerm.eigenvalues q : ℂ)) *
      ((hHerm.eigenvalues p : ℂ) - (hHerm.eigenvalues q : ℂ)) = 1 := by
    refine mul_left_cancel₀ hWpq ?_
    rw [← mul_assoc, hentry p q, mul_one]
  have hpq : p ≠ q := by
    intro h
    rw [h] at hsq1
    norm_num at hsq1
  have hsq1' : (hHerm.eigenvalues p - hHerm.eigenvalues q) *
      (hHerm.eigenvalues p - hHerm.eigenvalues q) = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_sub]
    exact hsq1
  have hvar : (hHerm.eigenvalues p - hHerm.eigenvalues q) *
      (hHerm.eigenvalues p - hHerm.eigenvalues q)
      ≤ 2 * (hHerm.eigenvalues p * hHerm.eigenvalues p
        + hHerm.eigenvalues q * hHerm.eigenvalues q) := by
    nlinarith [sq_nonneg (hHerm.eigenvalues p + hHerm.eigenvalues q)]
  have hsum : hHerm.eigenvalues p * hHerm.eigenvalues p
      + hHerm.eigenvalues q * hHerm.eigenvalues q
      ≤ ∑ k, hHerm.eigenvalues k * hHerm.eigenvalues k := by
    have e1 : ∑ k ∈ Finset.univ.erase p, hHerm.eigenvalues k * hHerm.eigenvalues k
        + hHerm.eigenvalues p * hHerm.eigenvalues p
        = ∑ k, hHerm.eigenvalues k * hHerm.eigenvalues k :=
      Finset.sum_erase_add _ _ (Finset.mem_univ p)
    have e2 : hHerm.eigenvalues q * hHerm.eigenvalues q
        ≤ ∑ k ∈ Finset.univ.erase p, hHerm.eigenvalues k * hHerm.eigenvalues k := by
      refine Finset.single_le_sum (f := fun k : Fin n => hHerm.eigenvalues k * hHerm.eigenvalues k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩)
    rw [← e1]
    linarith
  -- traces
  have htrH0 : Matrix.trace H = 0 := by
    rw [hH, Matrix.trace_smul, hXt, smul_zero]
  have hHtrD : Matrix.trace H = Matrix.trace D := by
    rw [hspec', Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  have hsumc : ∑ k, ((hHerm.eigenvalues k : ℝ) : ℂ) = 0 := by
    rw [← Matrix.trace_diagonal, ← hD, ← hHtrD]
    exact htrH0
  have hsumr : ∑ k, hHerm.eigenvalues k = (0:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    exact hsumc
  -- final assembly
  have hIH : (Complex.I • H) = Xm := by
    rw [hH, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hTrHH : Matrix.trace (H * H) = Matrix.trace (D * D) := by
    have hHHU : H * H = U * (D * D) * star U := by
      rw [hspec']
      simp only [Matrix.mul_assoc]
      rw [hU1b]
    rw [hHHU, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  have hDD : Matrix.trace (D * D)
      = ∑ k, ((hHerm.eigenvalues k : ℝ) : ℂ) * ((hHerm.eigenvalues k : ℝ) : ℂ) := by
    simp [hD, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hre : (Xm * Xm).trace.re
      = -(∑ k, hHerm.eigenvalues k * hHerm.eigenvalues k) := by
    have hXX2 : Xm * Xm = -(H * H) := by
      rw [← hIH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_smul, one_smul]
    rw [hXX2, Matrix.trace_neg, hTrHH, hDD, Complex.neg_re, Complex.re_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hfinal : (1:ℝ) ≤ 2 * ∑ k, hHerm.eigenvalues k * hHerm.eigenvalues k := by
    calc 1 = (hHerm.eigenvalues p - hHerm.eigenvalues q) *
        (hHerm.eigenvalues p - hHerm.eigenvalues q) := hsq1'.symm
      _ ≤ 2 * (hHerm.eigenvalues p * hHerm.eigenvalues p
          + hHerm.eigenvalues q * hHerm.eigenvalues q) := hvar
      _ ≤ 2 * ∑ k, hHerm.eigenvalues k * hHerm.eigenvalues k := by linarith
  rw [hre, neg_mul, mul_neg, neg_neg]
  exact hfinal

/-- DeepMind field: any nonzero member of a bracket triple in `su(N)` has positive norm. -/
theorem su2_triple_minimality (X' Y' Z' : suN N) (hx : X' ≠ 0)
    (h1 : ⁅X', Y'⁆ = Z') (h2 : ⁅Y', Z'⁆ = X') (h3 : ⁅Z', X'⁆ = Y') :
    1 ≤ suNInnerF N X' X' := by
  rw [suNInnerF]
  exact su2_triple_minimality_aux X'.1 Y'.1 Z'.1 X'.2.1 X'.2.2 (by show (X'.1 : Matrix (Fin N) (Fin N) ℂ) ≠ 0; exact fun h => hx (Subtype.ext h))
    (by rw [← suN_bracket_coe N X' Y', h1])
    (by rw [← suN_bracket_coe N Y' Z', h2])
    (by rw [← suN_bracket_coe N Z' X', h3])

end TripleMinimality

section KillingStage1

variable {N : ℕ} [DecidableEq (Fin N)]

/-- The `ℂ`-linear extension of `ad_X ∘ ad_Y` to the full matrix algebra. -/
noncomputable def adXYmap (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.mulLeft ℂ (X * Y)
    - (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Y)
    - (LinearMap.mulLeft ℂ Y).comp (LinearMap.mulRight ℂ X)
    + LinearMap.mulRight ℂ (Y * X)

theorem adXYmap_apply (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    adXYmap X Y Z = X * Y * Z - X * Z * Y - Y * Z * X + Z * Y * X := by
  simp [adXYmap, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

/-- Entry of `F(E_ij)` at `(i, j)`: the diagonal double-summand. -/
theorem adXYmap_single (X Y : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (adXYmap X Y (Matrix.single i j (1 : ℂ))) i j
      = (X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j := by
  rw [adXYmap_apply]
  have h1 : (X * Y * Matrix.single i j (1:ℂ)) i j = (X * Y) i i := by
    simp [Matrix.mul_apply, Matrix.single_apply]
  have hME : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N),
      (M * Matrix.single i j (1:ℂ)) a b = if b = j then M a i else 0 := by
    intro M a b
    by_cases hb : b = j <;> simp [hb]
  have h2 : (X * Matrix.single i j (1:ℂ) * Y) i j = X i i * Y j j := by
    rw [Matrix.mul_apply]
    simp only [hME]
    simp
  have h3 : (Y * Matrix.single i j (1:ℂ) * X) i j = Y i i * X j j := by
    rw [Matrix.mul_apply]
    simp only [hME]
    simp
  have h4 : (Matrix.single i j (1:ℂ) * Y * X) i j = (Y * X) j j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.single_mul_apply_same]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [h1, h2, h3, h4]

/-- The `repr` of the standard basis evaluates entries directly. -/
theorem mStd_repr_entry (W : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    (Matrix.stdBasis ℂ (Fin N) (Fin N)).repr W p = W p.1 p.2 := by
  classical
  have hbi : ∀ i : Fin N × Fin N, Matrix.stdBasis ℂ (Fin N) (Fin N) i
      = Matrix.single i.1 i.2 (1:ℂ) := fun i => Matrix.stdBasis_eq_single ℂ i.1 i.2
  have hMr := Module.Basis.sum_repr (Matrix.stdBasis ℂ (Fin N) (Fin N)) W
  have h2 : (∑ i : Fin N × Fin N, ((Matrix.stdBasis ℂ (Fin N) (Fin N)).repr W) i
      • Matrix.stdBasis ℂ (Fin N) (Fin N) i) p.1 p.2 = W p.1 p.2 :=
    congrArg (fun V : Matrix (Fin N) (Fin N) ℂ => V p.1 p.2) hMr
  rw [Matrix.sum_apply, Finset.sum_eq_single p] at h2
  · simp [Matrix.smul_apply, hbi p] at h2
    exact h2.symm
  · intro i _ hi
    rw [hbi i, Matrix.smul_apply, Matrix.single_apply,
      if_neg (fun h => hi (Prod.ext h.1 h.2)), smul_zero]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The `ℂ`-trace of the extended adjoint pair on the full matrix algebra. -/
theorem trace_adXYmap {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hXt : Matrix.trace X = 0) (hYt : Matrix.trace Y = 0) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) (adXYmap X Y)
      = 2 * (N : ℂ) * Matrix.trace (X * Y) := by
  have htr : ∀ {m : Type} [DecidableEq m] [Fintype m] (W : Matrix m m ℂ),
      Matrix.trace W = ∑ i, W i i := by
    intro m _ _ W; simp [Matrix.trace, Matrix.diag]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin N) (Fin N)) (adXYmap X Y)]
  simp only [htr]
  have hd : ∀ p : Fin N × Fin N, (LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin N) (Fin N)) (Matrix.stdBasis ℂ (Fin N) (Fin N)) (adXYmap X Y)) p p
      = (X * Y) p.1 p.1 - X p.1 p.1 * Y p.2 p.2 - Y p.1 p.1 * X p.2 p.2 + (Y * X) p.2 p.2 := by
    intro p
    rw [LinearMap.toMatrix_apply, mStd_repr_entry, Matrix.stdBasis_eq_single, adXYmap_single]
  have hsum : ∑ i : Fin N × Fin N, (LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin N) (Fin N)) (Matrix.stdBasis ℂ (Fin N) (Fin N)) (adXYmap X Y)) i i
      = ∑ i : Fin N, ∑ j : Fin N,
        ((X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j) := by
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => hd (i, j)
  rw [hsum]
  have hA : ∑ i : Fin N, ∑ j : Fin N, (X * Y) i i = (N:ℂ) * Matrix.trace (X * Y) := by
    rw [htr]
    rw [Finset.mul_sum]
    simp
  have hB : ∑ i : Fin N, ∑ j : Fin N, X i i * Y j j
      = Matrix.trace X * Matrix.trace Y :=
    (Fintype.sum_mul_sum (fun i => X i i) (fun j => Y j j)).symm
  have hC : ∑ i : Fin N, ∑ j : Fin N, Y i i * X j j
      = Matrix.trace Y * Matrix.trace X :=
    (Fintype.sum_mul_sum (fun i => Y i i) (fun j => X j j)).symm
  have hD : ∑ i : Fin N, ∑ j : Fin N, (Y * X) j j = (N:ℂ) * Matrix.trace (Y * X) := by
    rw [htr]
    simp
  have hE : ∑ i : Fin N, ∑ j : Fin N,
      ((X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j)
      = (N:ℂ) * Matrix.trace (X * Y) - Matrix.trace X * Matrix.trace Y
        - Matrix.trace Y * Matrix.trace X + (N:ℂ) * Matrix.trace (Y * X) := by
    rw [← hA, ← hB, ← hC, ← hD]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hE, hXt, hYt]
  rw [← htr]
  rw [Matrix.trace_mul_comm Y X]
  ring

end KillingStage1

example (r a b : ℝ) : ((r:ℂ) * (a:ℂ) + (r:ℂ) * Complex.I * (b:ℂ)
    = (a:ℂ) * (r:ℂ) + Complex.I * (b:ℂ) * (r:ℂ)) := by ring

section KillingStage2

/-- Entry-wise `ℂ`-linear equivalence between matrices and Pi types. -/
noncomputable def mEquivCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℂ] (Fin N × Fin N → ℂ) where
  toFun Z p := Z p.1 p.2
  map_add' x y := by funext p; rfl
  map_smul' m x := by funext p; rfl
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv Z := rfl
  right_inv v := rfl

/-- The real `re/im` equivalence on Pi types. -/
noncomputable def piRealEquiv (ι : Type*) [DecidableEq ι] :
    (ι ⊕ ι → ℝ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun f p := (f (.inl p) : ℂ) + Complex.I * (f (.inr p) : ℂ)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply]
    push_cast
    ring
  map_smul' r f := by
    funext p
    show ((r * f (Sum.inl p) : ℝ) : ℂ) + Complex.I * ((r * f (Sum.inr p) : ℝ) : ℂ)
        = (r:ℂ) • ((f (Sum.inl p) : ℂ) + Complex.I * (f (Sum.inr p) : ℂ))
    rw [smul_eq_mul]
    push_cast
    ring
  invFun v p := match p with
    | .inl q => (v q).re
    | .inr q => (v q).im
  left_inv f := by
    funext p
    rcases p with q | q <;>
      simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  right_inv v := by
    funext q
    show ((v q).re : ℂ) + Complex.I * (v q).im = v q
    rw [mul_comm Complex.I ((v q).im)]
    exact Complex.re_add_im (v q)

/-- The `ℂ`-trace evaluated on standard basis diagonal entries. -/
theorem trace_complex_apply_sum (F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) F
      = ∑ q : Fin N × Fin N, F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2 := by
  have htrC : ∀ W : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      Matrix.trace W = ∑ i, W i i := by
    intro W; simp [Matrix.trace, Matrix.diag]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin N) (Fin N)) F, htrC]
  exact Fintype.sum_congr _ _ fun p => by
    rw [LinearMap.toMatrix_apply, mStd_repr_entry]
    exact congrArg (fun W => F W p.1 p.2) (Matrix.stdBasis_eq_single ℂ p.1 p.2)

/-- The real trace of a `ℂ`-linear map is twice the real part of its `ℂ`-trace. -/
theorem trace_real_eq_two_mul_re (F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) (F.restrictScalars ℝ)
      = 2 * (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) F).re := by
  classical
  set E' := (mEquivCLM N).restrictScalars ℝ with hE'
  set Θ := piRealEquiv (Fin N × Fin N) with hΘ
  set G := Θ.symm.conj (E'.conj (F.restrictScalars ℝ)) with hG
  have hEsmul : ∀ (c : ℂ) (W : Matrix (Fin N) (Fin N) ℂ),
      ⇑E' (c • W) = c • ⇑E' W := fun c W => rfl
  have h1 : LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) (F.restrictScalars ℝ)
      = LinearMap.trace ℝ ((Fin N × Fin N ⊕ Fin N × Fin N) → ℝ) G := by
    rw [hG, LinearMap.trace_conj' _ Θ.symm, LinearMap.trace_conj' _ E']
  have h2 : LinearMap.trace ℝ ((Fin N × Fin N ⊕ Fin N × Fin N) → ℝ) G
      = Matrix.trace (LinearMap.toMatrix
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N)))
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) G) :=
    LinearMap.trace_eq_matrix_trace ℝ
      (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) G
  have hdiagL : ∀ q : Fin N × Fin N,
      LinearMap.toMatrix
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N)))
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) G
          (Sum.inl q) (Sum.inl q)
        = (F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2).re := by
    intro q
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    show ⇑Θ.symm (⇑E' (F (⇑E'.symm (⇑Θ (Pi.single (Sum.inl q) (1:ℝ)))))) (Sum.inl q)
        = (F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2).re
    have hy : ⇑Θ (Pi.single (Sum.inl q) (1:ℝ)) = Pi.single q (1:ℂ) := by
      funext r
      by_cases h : q = r
      · subst h
        simp [hΘ, piRealEquiv, Pi.single_apply, Sum.inr_ne_inl]
      · simp [hΘ, piRealEquiv, Pi.single_apply, h, Sum.inl_ne_inr]
    have hs : ⇑E'.symm (Pi.single q (1:ℂ)) = Matrix.single q.1 q.2 (1:ℂ) := by
      ext a c
      show ((Pi.single q (1:ℂ) : Fin N × Fin N → ℂ) (a, c)
          = Matrix.single q.1 q.2 (1:ℂ) a c)
      by_cases h : q = (a, c)
      · subst h
        simp [Pi.single_apply, Matrix.single_apply]
      · rw [Pi.single_apply, Matrix.single_apply]
        rw [if_neg (show ¬((a, c) = q) from fun hh => h hh.symm),
          if_neg (show ¬(q.1 = a ∧ q.2 = c) from fun hh => h (Prod.ext hh.1 hh.2))]
    rw [hy, hs]
    rfl
  have hdiagR : ∀ q : Fin N × Fin N,
      LinearMap.toMatrix
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N)))
          (Pi.basisFun ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) G
          (Sum.inr q) (Sum.inr q)
        = (F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2).re := by
    intro q
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    show ⇑Θ.symm (⇑E' (F (⇑E'.symm (⇑Θ (Pi.single (Sum.inr q) (1:ℝ)))))) (Sum.inr q)
        = (F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2).re
    have hy : ⇑Θ (Pi.single (Sum.inr q) (1:ℝ))
        = Complex.I • (Pi.single q (1:ℂ) : Fin N × Fin N → ℂ) := by
      funext r
      by_cases h : q = r
      · subst h
        simp [hΘ, piRealEquiv, Pi.single_apply, Sum.inl_ne_inr]
      · simp [hΘ, piRealEquiv, Pi.single_apply, h, Sum.inl_ne_inr]
    have hs : ⇑E'.symm (Complex.I • (Pi.single q (1:ℂ) : Fin N × Fin N → ℂ))
        = Complex.I • (Matrix.single q.1 q.2 (1:ℂ) : Fin N → Fin N → ℂ) := by
      ext a c
      show (Complex.I • (Pi.single q (1:ℂ) : Fin N × Fin N → ℂ)) (a, c)
          = (Complex.I • (Matrix.single q.1 q.2 (1:ℂ) : Fin N → Fin N → ℂ)) a c
      by_cases h : q = (a, c)
      · subst h
        simp [Pi.smul_apply, Pi.single_apply, Matrix.smul_apply, Matrix.single_apply]
      · rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Matrix.smul_apply,
          Matrix.single_apply,
          if_neg (show ¬((a, c) = q) from fun hh => h hh.symm),
          if_neg (show ¬(q.1 = a ∧ q.2 = c) from fun hh => h (Prod.ext hh.1 hh.2)),
          smul_eq_mul]
    rw [hy, hs, map_smul, hEsmul]
    show (Complex.I * (F (Matrix.single q.1 q.2 (1:ℂ)) q.1 q.2)).im = _
    rw [Complex.mul_im, Complex.I_re, Complex.I_im]
    simp
  have htrR : ∀ W : Matrix ((Fin N × Fin N) ⊕ (Fin N × Fin N))
      ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℝ, Matrix.trace W = ∑ i, W i i := by
    intro W; simp [Matrix.trace, Matrix.diag]
  have hsumC := trace_complex_apply_sum F
  rw [h1, h2, htrR, Fintype.sum_sum_type]
  rw [Fintype.sum_congr _ _ (fun q => hdiagL q), Fintype.sum_congr _ _ (fun q => hdiagR q)]
  rw [hsumC, Complex.re_sum]
  ring

end KillingStage2

section KillingStage3

variable {N : ℕ} [DecidableEq (Fin N)] [NeZero N]

theorem ncast_ne : (N : ℂ) ≠ 0 := by
  have h : (N : ℕ) ≠ 0 := NeZero.ne N
  exact Nat.cast_ne_zero.mpr h

/-! The `ℂ`-linear commutator map `Z ↦ XZ - ZX`. -/

noncomputable def adC (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem adC_apply (X Z : Matrix (Fin N) (Fin N) ℂ) :
    adC X Z = X * Z - Z * X := by
  simp [adC, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem adXYmap_eq_comp (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adXYmap X Y = (adC X).comp (adC Y) := by
  refine LinearMap.ext fun Z => ?_
  rw [adXYmap_apply, LinearMap.comp_apply, adC_apply, adC_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  abel

theorem adC_trace (X Z : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (adC X Z) = 0 := by
  rw [adC_apply, Matrix.trace_sub, Matrix.trace_mul_comm]
  ring

theorem adC_isSkewHerm {X Z : Matrix (Fin N) (Fin N) ℂ}
    (hX : IsSkewHerm X) (hZ : IsSkewHerm Z) : IsSkewHerm (adC X Z) := by
  rw [adC_apply]
  exact isSkewHerm_bracket hX hZ

/-- `ad_X ∘ ad_Y` preserves `su(N)`. -/
theorem adXYmap_mem (X Y : suN N) (Z : Matrix (Fin N) (Fin N) ℂ)
    (hZ : Z ∈ suNRealSubmodule N) : adXYmap X.1 Y.1 Z ∈ suNRealSubmodule N := by
  obtain ⟨hZs, hZt⟩ := hZ
  refine ⟨?_, ?_⟩
  · rw [adXYmap_eq_comp, LinearMap.comp_apply]
    exact adC_isSkewHerm X.2.1 (adC_isSkewHerm Y.2.1 hZs)
  · rw [adXYmap_eq_comp, LinearMap.comp_apply, adC_apply, adC_apply]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm]
    ring

theorem adXYmap_one (X Y : Matrix (Fin N) (Fin N) ℂ) : adXYmap X Y 1 = 0 := by
  rw [adXYmap_apply]
  simp only [mul_one, one_mul]
  abel

/-- The adjoint endomorphism `ad_X` of `su(N)`. -/
noncomputable def suAd (X : suN N) : suN N →ₗ[ℝ] suN N :=
  LinearMap.codRestrict (suNRealSubmodule N)
    (((adC X.1).restrictScalars ℝ).comp (suNRealSubmodule N).subtype)
    (fun Z => ⟨adC_isSkewHerm X.2.1 Z.2.1, adC_trace X.1 Z.1⟩)

theorem suAd_apply_coe (X Z : suN N) :
    ((suAd X) Z).1 = X.1 * Z.1 - Z.1 * X.1 := by
  simp [suAd, LinearMap.codRestrict_apply, LinearMap.comp_apply, adC_apply]

/-! The decomposition `M₂(ℂ) ≅ su(N) ⊕ i·su(N) ⊕ ℂ·1` as real vector spaces. -/

noncomputable def suPsiCenter (W : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Matrix.trace W / (N : ℂ)

noncomputable def suPsiPart (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := W - suPsiCenter W • 1

noncomputable def suPsiA (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := (1/2:ℂ) • (suPsiPart W - (suPsiPart W)ᴴ)

noncomputable def suPsiB (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := (1/(2*Complex.I):ℂ) • (suPsiPart W + (suPsiPart W)ᴴ)

theorem suPsiPart_trace (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (suPsiPart W) = 0 := by
  rw [suPsiPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    suPsiCenter, smul_eq_mul, div_mul_cancel₀ _ ncast_ne]
  ring

theorem suPsiA_mem (W : Matrix (Fin N) (Fin N) ℂ) : suPsiA W ∈ suNRealSubmodule N := by
  have hpart : (suPsiPart W - (suPsiPart W)ᴴ)ᴴ = -(suPsiPart W - (suPsiPart W)ᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
  refine ⟨?_, ?_⟩
  · show ((1/2:ℂ) • (suPsiPart W - (suPsiPart W)ᴴ))ᴴ
        = -((1/2:ℂ) • (suPsiPart W - (suPsiPart W)ᴴ))
    rw [Matrix.conjTranspose_smul, show (star (1/2:ℂ) = (1/2:ℂ)) by norm_num,
      hpart, smul_neg]
  · rw [suPsiA, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose,
      suPsiPart_trace]
    simp

theorem suPsiB_mem (W : Matrix (Fin N) (Fin N) ℂ) : suPsiB W ∈ suNRealSubmodule N := by
  have hpart : (suPsiPart W + (suPsiPart W)ᴴ)ᴴ = suPsiPart W + (suPsiPart W)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine ⟨?_, ?_⟩
  · show ((1/(2*Complex.I):ℂ) • (suPsiPart W + (suPsiPart W)ᴴ))ᴴ
        = -((1/(2*Complex.I):ℂ) • (suPsiPart W + (suPsiPart W)ᴴ))
    rw [Matrix.conjTranspose_smul,
      show (star (1/(2*Complex.I):ℂ) = -(1/(2*Complex.I):ℂ)) by norm_num,
      hpart, neg_smul]
  · rw [suPsiB, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
      suPsiPart_trace]
    simp

theorem suPsiA_B_sum (V : Matrix (Fin N) (Fin N) ℂ) :
    (1/2:ℂ) • (V - Vᴴ) + Complex.I • ((1/(2*Complex.I):ℂ) • (V + Vᴴ)) = V := by
  have h1 : Complex.I * (1/(2*Complex.I):ℂ) = (1/2:ℂ) := by field_simp
  rw [smul_add, smul_sub, smul_add, smul_smul, smul_smul, h1]
  module

/-- The real-linear equivalence `su(N) × su(N) × ℂ ≅ M₂(ℂ)`. -/
noncomputable def suPsi : ((suN N × suN N) × ℂ) ≃ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun p := p.1.1.1 + Complex.I • p.1.2.1 + p.2 • 1
  map_add' p q := by
    show (p.1.1.1 + q.1.1.1) + Complex.I • (p.1.2.1 + q.1.2.1) + (p.2 + q.2) • 1
        = (p.1.1.1 + Complex.I • p.1.2.1 + p.2 • 1)
          + (q.1.1.1 + Complex.I • q.1.2.1 + q.2 • 1)
    module
  map_smul' r p := by
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  invFun V := ((⟨suPsiA V, suPsiA_mem V⟩, ⟨suPsiB V, suPsiB_mem V⟩), suPsiCenter V)
  left_inv p := by
    obtain ⟨⟨A, B⟩, c⟩ := p
    dsimp only
    set V := A.1 + Complex.I • B.1 + c • 1 with hV
    have htrV : Matrix.trace V = c * (N:ℂ) := by
      rw [hV, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, A.2.2, B.2.2]
      simp
    have hc : suPsiCenter V = c := by
      rw [suPsiCenter, htrV, mul_div_cancel_right₀ _ ncast_ne]
    have hpart : suPsiPart V = A.1 + Complex.I • B.1 := by
      rw [suPsiPart, hc, add_sub_cancel_right]
    have hVh : (A.1 + Complex.I • B.1)ᴴ = -A.1 + Complex.I • B.1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, A.2.1, B.2.1,
        show (star (Complex.I:ℂ) = -(Complex.I:ℂ)) from by norm_num,
        smul_neg, neg_smul, neg_neg]
    have hAeq : suPsiA V = A.1 := by
      rw [suPsiA, hpart, hVh]
      rw [show (A.1 + Complex.I • B.1 - (-A.1 + Complex.I • B.1)) = (2:ℂ) • A.1 from by
        module, smul_smul, show ((1/2:ℂ) * 2 = 1) by norm_num, one_smul]
    have hBeq : suPsiB V = B.1 := by
      rw [suPsiB, hpart, hVh]
      rw [show (A.1 + Complex.I • B.1 + (-A.1 + Complex.I • B.1))
          = (2:ℂ) • (Complex.I • B.1) from by
        module, smul_smul, smul_smul,
        show ((1/(2*Complex.I):ℂ) * 2 * Complex.I = 1) from by field_simp,
        one_smul]
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ ?_
      · exact Subtype.ext hAeq
      · exact Subtype.ext hBeq
    · exact hc
  right_inv W := by
    dsimp only
    show suPsiA W + Complex.I • suPsiB W + suPsiCenter W • 1 = W
    have h2 : suPsiA W + Complex.I • suPsiB W = suPsiPart W := by
      show (1/2:ℂ) • (suPsiPart W - (suPsiPart W)ᴴ)
          + Complex.I • ((1/(2*Complex.I):ℂ) • (suPsiPart W + (suPsiPart W)ᴴ))
        = suPsiPart W
      exact suPsiA_B_sum (suPsiPart W)
    rw [h2]
    show W - suPsiCenter W • 1 + suPsiCenter W • 1 = W
    rw [sub_add_cancel]

/-- The real trace on the full matrix space is twice the real trace on `su(N)`. -/
theorem trace_full_eq_two_mul_suN (X Y : suN N) :
    LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) ((adXYmap X.1 Y.1).restrictScalars ℝ)
      = 2 * LinearMap.trace ℝ (suN N)
          (LinearMap.codRestrict (suNRealSubmodule N)
            (((adXYmap X.1 Y.1).restrictScalars ℝ).comp (suNRealSubmodule N).subtype)
            (fun Z => adXYmap_mem X Y Z.1 Z.2)) := by
  set F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ := adXYmap X.1 Y.1 with hF
  set fA : suN N →ₗ[ℝ] suN N :=
    LinearMap.codRestrict (suNRealSubmodule N)
      ((F.restrictScalars ℝ).comp (suNRealSubmodule N).subtype)
      (fun Z => adXYmap_mem X Y Z.1 Z.2) with hfA
  have hconj : suPsi.symm.conj (F.restrictScalars ℝ)
      = LinearMap.prodMap (LinearMap.prodMap fA fA) (0 : ℂ →ₗ[ℝ] ℂ) := by
    refine LinearMap.ext fun p => ?_
    have h6 : suPsi (suPsi.symm.conj (F.restrictScalars ℝ) p) = F (suPsi p) := by
      show suPsi (suPsi.symm (F (suPsi p))) = F (suPsi p)
      rw [LinearEquiv.apply_symm_apply]
    obtain ⟨⟨A, B⟩, c⟩ := p
    apply suPsi.injective
    rw [h6, hfA]
    show F (A.1 + Complex.I • B.1 + c • 1) = F A.1 + Complex.I • F B.1 + (0:ℂ) • 1
    rw [map_add, map_add, map_smul, map_smul, adXYmap_one, smul_zero, zero_smul,
      add_zero]
  have ht1 : LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ) (F.restrictScalars ℝ)
      = LinearMap.trace ℝ ((suN N × suN N) × ℂ) (suPsi.symm.conj (F.restrictScalars ℝ)) :=
    (LinearMap.trace_conj' (F.restrictScalars ℝ) suPsi.symm).symm
  have ht2 : LinearMap.trace ℝ ((suN N × suN N) × ℂ)
      (LinearMap.prodMap (LinearMap.prodMap fA fA) (0 : ℂ →ₗ[ℝ] ℂ))
      = LinearMap.trace ℝ (suN N) fA + LinearMap.trace ℝ (suN N) fA
        + LinearMap.trace ℝ ℂ (0 : ℂ →ₗ[ℝ] ℂ) := by
    rw [LinearMap.trace_prodMap', LinearMap.trace_prodMap']
  rw [ht1, hconj, ht2, show (LinearMap.trace ℝ ℂ (0 : ℂ →ₗ[ℝ] ℂ) = 0) from map_zero _]
  ring

/-! ### The Casimir identity -/

theorem suAd_comp_eq (X Y : suN N) :
    (suAd X).comp (suAd Y)
      = LinearMap.codRestrict (suNRealSubmodule N)
          (((adXYmap X.1 Y.1).restrictScalars ℝ).comp (suNRealSubmodule N).subtype)
          (fun Z => adXYmap_mem X Y Z.1 Z.2) := by
  refine LinearMap.ext fun Z => Subtype.ext ?_
  show ((suAd X) ((suAd Y) Z)).1 = adXYmap X.1 Y.1 Z.1
  rw [suAd_apply_coe, suAd_apply_coe, adXYmap_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  abel

/-- The adjoint action agrees with `suAd`. -/
theorem lieAd_eq_suAd (X : suN N) :
    LieAlgebra.ad ℝ (suN N) X = suAd X := by
  refine LinearMap.ext fun Z => Subtype.ext ?_
  rw [LieAlgebra.ad_apply ℝ (suN N) X Z, suN_bracket_coe, suAd_apply_coe]

/-- The Casimir identity for `su(N)`: `Tr(ad_X ad_Y) = -N ⟨X, Y⟩`. -/
theorem killing_casimir_identity (X Y : suN N) :
    LinearMap.trace ℝ (suN N)
        ((LieAlgebra.ad ℝ (suN N) X).comp (LieAlgebra.ad ℝ (suN N) Y))
      = -(N:ℝ) * suNInnerF N X Y := by
  rw [suNInnerF]
  have hco : (LieAlgebra.ad ℝ (suN N) X).comp (LieAlgebra.ad ℝ (suN N) Y)
      = (suAd X).comp (suAd Y) := by
    rw [lieAd_eq_suAd X, lieAd_eq_suAd Y]
  rw [hco, suAd_comp_eq]
  have htwo := trace_full_eq_two_mul_suN X Y
  have h1 := trace_adXYmap X.2.2 Y.2.2
  have h2 := trace_real_eq_two_mul_re (adXYmap X.1 Y.1)
  calc LinearMap.trace ℝ (suN N)
        (LinearMap.codRestrict (suNRealSubmodule N)
          (((adXYmap X.1 Y.1).restrictScalars ℝ).comp (suNRealSubmodule N).subtype)
          (fun Z => adXYmap_mem X Y Z.1 Z.2))
      = (1/2:ℝ) * LinearMap.trace ℝ (Matrix (Fin N) (Fin N) ℂ)
          ((adXYmap X.1 Y.1).restrictScalars ℝ) := by
        rw [htwo]; ring
    _ = (1/2:ℝ) * (2 * (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
          (adXYmap X.1 Y.1)).re) := by
        rw [h2]
    _ = (1/2:ℝ) * (2 * (2*(N:ℂ) * Matrix.trace (X.1 * Y.1)).re) := by
        rw [h1]
    _ = (1/2:ℝ) * (2 * (2 * (N:ℝ) * (Matrix.trace (X.1 * Y.1)).re)) := by
        rw [Complex.mul_re]; simp
    _ = -(N:ℝ) * (-2 * (Matrix.trace (X.1 * Y.1)).re) := by ring

end KillingStage3

/-! ### The matrix exponential block on su(N)

The ambient norm instances below make `Matrix (Fin N) (Fin N) ℂ` a normed
algebra so that Mathlib's `NormedSpace.exp` and the inverse function theorem
apply. No canonical matrix norm exists, so the operator sup-norm instances are
declared here; nothing downstream depends on the choice of norm. -/

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] :
    NormedRing (Matrix (Fin N) (Fin N) ℂ) :=
  Matrix.linftyOpNormedRing

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  Matrix.linftyOpNormedAlgebra

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] :
    NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) :=
  Matrix.linftyOpNormedAlgebra

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_skewHerm_unitary {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSkewHerm X) :
    star (NormedSpace.exp X) * NormedSpace.exp X = 1 :=
  (Unitary.mem_iff.mp
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
      rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hX))).1

/-- Jacobi-type determinant identity on the skew-Hermitian locus:
`det (exp X) = ℂ.exp (trace X)` for skew-Hermitian `X`. -/
theorem det_exp_skewHerm {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSkewHerm X) :
    Matrix.det (NormedSpace.exp X) = Complex.exp (Matrix.trace X) := by
  set H : Matrix (Fin N) (Fin N) ℂ := Complex.I • X with hHdef
  have hI : (Complex.I • X)ᴴ = Complex.I • X := by
    rw [Matrix.conjTranspose_smul, hX]
    have hIc : (star (Complex.I:ℂ)) = -Complex.I := by norm_num
    ext i j
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, hIc, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hH : H.IsHermitian := hI
  have hc : (-Complex.I) * Complex.I = 1 := by norm_num [Complex.I_mul_I]
  have hXH : X = (-Complex.I) • H := by
    rw [hHdef, smul_smul, hc, one_smul]
  obtain ⟨U, hUeq⟩ : ∃ U : ↥(Matrix.unitaryGroup (Fin N) ℂ),
      hH.eigenvectorUnitary = U := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → ℂ,
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = Matrix.diagonal d :=
    ⟨fun i => RCLike.ofReal (hH.eigenvalues i), rfl⟩
  have hspec' : H = (↑U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d
      * (star (↑U : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, hUeq, hd]
  have hUstar : star (↑U : Matrix (Fin N) (Fin N) ℂ) * (↑U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    U.prop.1
  have hUstar' : (↑U : Matrix (Fin N) (Fin N) ℂ)
      * star (↑U : Matrix (Fin N) (Fin N) ℂ) = 1 := U.prop.2
  have hscal1 : ∀ (a : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      a • M = (a • (1 : Matrix (Fin N) (Fin N) ℂ)) * M := by
    intro a M
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hscal2 : ∀ (a : ℂ) (M : Matrix (Fin N) (Fin N) ℂ),
      a • M = M * (a • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    intro a M
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
    ring
  have hXdec : X = (↑U : Matrix (Fin N) (Fin N) ℂ) * ((-Complex.I) • Matrix.diagonal d)
      * (star (↑U : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hXH, hspec', ← smul_mul_assoc, ← mul_smul_comm]
  have hexpconj : NormedSpace.exp X
      = (↑U : Matrix (Fin N) (Fin N) ℂ) * NormedSpace.exp ((-Complex.I) • Matrix.diagonal d)
        * (star (↑U : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hXdec]
    exact Matrix.exp_units_conj'
      (⟨star (↑U : Matrix (Fin N) (Fin N) ℂ), (↑U : Matrix (Fin N) (Fin N) ℂ),
        hUstar, hUstar'⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ)
      ((-Complex.I) • Matrix.diagonal d)
  rw [hexpconj, Matrix.det_mul, Matrix.det_mul]
  have hdetU : Matrix.det (star (↑U : Matrix (Fin N) (Fin N) ℂ))
      * Matrix.det (↑U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← Matrix.det_mul, hUstar, Matrix.det_one]
  have hdetU2 : Matrix.det (↑U : Matrix (Fin N) (Fin N) ℂ)
      * Matrix.det (star (↑U : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
    rw [mul_comm, hdetU]
  rw [mul_comm (Matrix.det (↑U : Matrix (Fin N) (Fin N) ℂ))
    (Matrix.det (NormedSpace.exp ((-Complex.I) • Matrix.diagonal d))),
    mul_assoc, hdetU2, mul_one]
  have hdiag : (-Complex.I) • Matrix.diagonal d
      = Matrix.diagonal (fun i => (-Complex.I) * RCLike.ofReal (hH.eigenvalues i)) := by
    rw [← hd]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag, Matrix.exp_diagonal, Matrix.det_diagonal]
  simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [← Complex.exp_sum (f := fun i => (-Complex.I) * RCLike.ofReal (hH.eigenvalues i))]
  have hd' : (fun i => RCLike.ofReal (hH.eigenvalues i)) = d :=
    Matrix.diagonal_injective hd
  have htrH : Matrix.trace H = ∑ i, d i := by
    rw [hspec', Matrix.trace_mul_cycle, hUstar, Matrix.one_mul, Matrix.trace_diagonal]
  have htrX : Matrix.trace X = (-Complex.I) * ∑ i, d i := by
    rw [hXH, Matrix.trace_smul, htrH, smul_eq_mul]
  rw [← Finset.mul_sum, hd', ← htrX]

/-- Jacobi-type determinant identity on the skew-Hermitian locus:
`det (exp X) = 1` whenever `X` is skew-Hermitian and traceless. -/
theorem det_exp_skewHerm_trace_zero {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : IsSkewHerm X) (htX : Matrix.trace X = 0) :
    Matrix.det (NormedSpace.exp X) = 1 := by
  rw [det_exp_skewHerm hX, htX, Complex.exp_zero]

/-! ### The exponential map `su(N) → SU(N)`

This is the concrete realization of the `exp` field of the Lie bundle: the
matrix exponential restricts to a map `su(N) → SU(N)` (skew-Hermitian gives
unitary, trace zero gives determinant 1). -/

/-- The matrix exponential of a skew-Hermitian matrix is unitary, membership form. -/
theorem exp_skewHerm_mem_unitary {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSkewHerm X) :
    NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact exp_skewHerm_unitary hX

/-- The exponential of a skew-Hermitian traceless matrix lies in `SU(N)`. -/
theorem exp_skewHerm_trace_zero_mem_specialUnitary {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : IsSkewHerm X) (htX : Matrix.trace X = 0) :
    NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨exp_skewHerm_mem_unitary hX, det_exp_skewHerm_trace_zero hX htX⟩

set_option maxHeartbeats 4000000 in
/-- The exponential map `su(N) → SU(N)`, `X ↦ exp X`. -/
noncomputable def expSU (X : suN N) : SU N where
  val := NormedSpace.exp X.1
  property := exp_skewHerm_trace_zero_mem_specialUnitary X.2.1 X.2.2

@[simp] theorem expSU_apply (X : suN N) :
    (expSU X).1 = NormedSpace.exp X.1 := rfl

theorem expSU_zero (N : ℕ) : expSU (0 : suN N) = 1 := by
  refine Subtype.ext ?_
  show NormedSpace.exp (0 : Matrix (Fin N) (Fin N) ℂ) = 1
  exact NormedSpace.exp_zero

theorem expSU_add_of_commute (X Y : suN N) (h : Commute X.1 Y.1) :
    expSU (X + Y) = expSU X * expSU Y := by
  refine Subtype.ext ?_
  show NormedSpace.exp (X.1 + Y.1) = NormedSpace.exp X.1 * NormedSpace.exp Y.1
  exact NormedSpace.exp_add_of_commute h

/-- The one-parameter subgroup law: `exp ((s + t) • X) = exp (s • X) * exp (t • X)`.
This is the `exp` conjunct required by the Lie bundle. -/
theorem expSU_smul_add (X : suN N) (s t : ℝ) :
    expSU ((s + t) • X) = expSU (s • X) * expSU (t • X) := by
  refine Subtype.ext ?_
  show NormedSpace.exp ((s + t) • X.1) = NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (by
    show (s • X.1) * (t • X.1) = (t • X.1) * (s • X.1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s t])

theorem expSU_continuous (N : ℕ) :
    Continuous (fun X : suN N => expSU X) := by
  refine Continuous.subtype_mk
    ((NormedSpace.exp_continuous (𝔸 := Matrix (Fin N) (Fin N) ℂ)).comp
      continuous_subtype_val)
    (fun X => exp_skewHerm_trace_zero_mem_specialUnitary X.2.1 X.2.2)

/-! ### The adjoint conjugation and derivative of the `su(N)` exponential

This realizes the remaining exponential conjuncts of the Lie bundle concretely:
conjugation covariance `exp (g X g⁻¹) = g (exp X) g⁻¹` and the derivative of
`t ↦ Ad (exp (t • X)) Y` at `0` being the bracket `⁅X, Y⁆`. -/

/-! #### Normed structure on the carrier

The restriction of the ambient operator norm to `su(N)`; needed for the
`HasDerivAt` statement of the bundle. -/

noncomputable instance (N : ℕ) : NormedAddCommGroup (suN N) :=
  inferInstanceAs (NormedAddCommGroup ↥(suNRealSubmodule N))

noncomputable instance (N : ℕ) : NormedSpace ℝ (suN N) :=
  inferInstanceAs (NormedSpace ℝ ↥(suNRealSubmodule N))

/-! #### Conjugation covariance -/

/-- Star of the exponential of a real multiple of a skew-Hermitian matrix is the
exponential of the negated multiple. -/
theorem exp_star_skewHerm_smul {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSkewHerm X) (t : ℝ) :
    star (NormedSpace.exp (t • X)) = NormedSpace.exp (-(t • X)) := by
  rw [NormedSpace.star_exp]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hX, smul_neg,
    star_id_of_comm]

/-- ConjTranspose form of `exp_star_skewHerm_smul`. -/
theorem exp_conjT_skewHerm_smul {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSkewHerm X) (t : ℝ) :
    (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (-(t • X)) :=
  exp_star_skewHerm_smul hX t

set_option maxHeartbeats 4000000 in
/-- The derivative of the conjugation curve in the ambient matrix space:
`d/dt exp (t•X) Y exp (-t•X) = X Y - Y X` at `t = 0`. -/
theorem hasDerivAt_exp_conj_mul (X Y : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (-(t • X)))
      (X * Y - Y * X) 0 := by
  have hA : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y) (X * Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0:ℝ)).mul_const Y
  have hC : HasDerivAt (fun t : ℝ => NormedSpace.exp (-(t • X))) (-X) 0 := by
    simpa [smul_neg, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (-X) (0:ℝ)
  refine (HasDerivAt.mul hA hC).congr_deriv ?_
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, mul_neg,
    sub_eq_add_neg]
  all_goals ring

/-- The derivative of the conjugation curve, coerced to the ambient matrix space. -/
theorem hasDerivAt_expSU_conj_matrix (X Y : suN N) :
    HasDerivAt (fun t : ℝ => (suNconjMap N (expSU (t • X)) Y : Matrix (Fin N) (Fin N) ℂ))
      (X.1 * Y.1 - Y.1 * X.1) 0 := by
  have hcurve : (fun t : ℝ => (suNconjMap N (expSU (t • X)) Y : Matrix (Fin N) (Fin N) ℂ))
      = fun t : ℝ => NormedSpace.exp (t • X.1) * Y.1 * NormedSpace.exp (-(t • X.1)) := by
    funext t
    simp only [suNconjMap_coe, expSU_apply, Submodule.coe_smul,
      exp_conjT_skewHerm_smul X.2.1 t]
  rw [hcurve]
  exact hasDerivAt_exp_conj_mul X.1 Y.1

/-- The Lie-bundle derivative conjunct: `d/dt Ad (exp (t • X)) Y = ⁅X, Y⁆` at `0`,
where the asymptotics are measured in the restricted carrier norm (the carrier
coe into the matrix space is an isometry). -/
theorem hasDerivAt_expSU_conj (X Y : suN N) :
    HasDerivAt (fun t : ℝ => suNconjMap N (expSU (t • X)) Y) ⁅X, Y⁆ 0 := by
  have hm := hasDerivAt_expSU_conj_matrix X Y
  rw [hasDerivAt_iff_tendsto] at hm ⊢
  refine Filter.Tendsto.congr'
    (Filter.Eventually.of_forall fun t => ?_) hm
  congr 1

/-- The Lie-bundle conjugation conjunct: `exp (Ad g X) = g * exp X * g⁻¹`. -/
theorem expSU_adjoint_conj (g : SU N) (X : suN N) :
    expSU (suNconjMap N g X) = g * expSU X * g⁻¹ := by
  refine Subtype.ext ?_
  show NormedSpace.exp (g.1 * X.1 * (g.1)ᴴ) = g.1 * NormedSpace.exp X.1 * (g.1)ᴴ
  have hg1 : g.1 * (g.1)ᴴ = 1 := g.prop.1.2
  have hg2 : (g.1)ᴴ * g.1 = 1 := suNconj_herm N g
  exact Matrix.exp_units_conj
    (⟨g.1, (g.1)ᴴ, hg1, hg2⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) X.1

/-! ### The local homeomorphism block for `expSU`

The inverse function theorem applied to the ambient matrix exponential at `0`
gives a chart on which the exponential is bijective with continuous inverse.
Intersecting the chart source with its star-symmetric, negation-symmetric and
small-trace parts cuts out exactly the preimage of `SU(N)`: on that
neighborhood the exponential restricts to a homeomorphism from a neighborhood
`U` of `0` in `su(N)` onto a neighborhood `V` of `1` in `SU(N)`, with log and
exp inverse to each other. This realizes the final conjuncts of the Lie
bundle for `G = SU(N)`, `carrier = su(N)`. -/

section LocalHomeo

variable (N : ℕ)

/-- Star-compatibility of the ambient matrix exponential. -/
theorem exp_star_matrix {X : Matrix (Fin N) (Fin N) ℂ} :
    star (NormedSpace.exp X) = NormedSpace.exp (star X) :=
  NormedSpace.star_exp X

set_option maxHeartbeats 1000000 in
/-- `exp (-X) = (exp X)⁻¹` in the ambient normed ring. Mathlib's general
`exp_neg` requires a division ring or a commutative ring, so it is derived
here from the semigroup law and two-sided inverse uniqueness. -/
theorem exp_neg_matrix (X : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (-X) = (NormedSpace.exp X)⁻¹ := by
  have h1 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)),
      neg_add_cancel, NormedSpace.exp_zero]
  have hu : IsUnit (NormedSpace.exp X) := Matrix.isUnit_exp X
  have hd : IsUnit (NormedSpace.exp X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have key : (NormedSpace.exp X)⁻¹ = NormedSpace.exp (-X) := by
    calc (NormedSpace.exp X)⁻¹
        = (NormedSpace.exp X)⁻¹ * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
          rw [h1, mul_one]
      _ = ((NormedSpace.exp X)⁻¹ * NormedSpace.exp X) * NormedSpace.exp (-X) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = NormedSpace.exp (-X) := by rw [Matrix.nonsing_inv_mul _ hd, one_mul]
  exact key.symm

/-- The strict derivative of the ambient exponential at `0` is the identity map,
packaged as a continuous linear equivalence for the inverse function theorem. -/
theorem hasStrictFDerivAt_exp_refl :
    HasStrictFDerivAt (fun X : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp X)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ) 0 := by
  haveI : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (CompleteSpace (Fin N → Fin N → ℂ))
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)
  refine h.congr_fderiv ?_
  rw [ContinuousLinearEquiv.coe_refl]
  rfl

/-- The inverse-function-theorem chart of the ambient exponential at `0`. -/
noncomputable def expChart :
    OpenPartialHomeomorph (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ) :=
  (hasStrictFDerivAt_exp_refl N).toOpenPartialHomeomorph
    (fun X : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp X)

theorem continuous_star_matrix :
    Continuous (fun X : Matrix (Fin N) (Fin N) ℂ => star X) :=
  Continuous.matrix_conjTranspose
    (continuous_id : Continuous (id : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))

theorem continuous_trace_matrix :
    Continuous (fun X : Matrix (Fin N) (Fin N) ℂ => Matrix.trace X) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)

/-- The good ambient neighborhood of `0`: the part of the chart source that is
star-symmetric, negation-symmetric, and has trace of norm below `2π`. -/
def expSUNbhd : Set (Matrix (Fin N) (Fin N) ℂ) :=
  (expChart N).source
    ∩ (fun X : Matrix (Fin N) (Fin N) ℂ => star X) ⁻¹' (expChart N).source
    ∩ (fun X : Matrix (Fin N) (Fin N) ℂ => -X) ⁻¹' (expChart N).source
    ∩ (fun X : Matrix (Fin N) (Fin N) ℂ => Matrix.trace X) ⁻¹'
        Metric.ball 0 (2 * Real.pi)

theorem expSUNbhd_open : IsOpen (expSUNbhd N) := by
  unfold expSUNbhd
  exact IsOpen.inter (IsOpen.inter (IsOpen.inter (expChart N).open_source
    (IsOpen.preimage (continuous_star_matrix N) (expChart N).open_source))
    (IsOpen.preimage continuous_neg (expChart N).open_source))
    (IsOpen.preimage (continuous_trace_matrix N) Metric.isOpen_ball)

theorem zero_mem_expSUNbhd :
    (0 : Matrix (Fin N) (Fin N) ℂ) ∈ expSUNbhd N := by
  refine ⟨⟨⟨(hasStrictFDerivAt_exp_refl N).mem_toOpenPartialHomeomorph_source, ?_⟩, ?_⟩, ?_⟩
  · show star (0 : Matrix (Fin N) (Fin N) ℂ) ∈ (expChart N).source
    rw [star_zero]
    exact (hasStrictFDerivAt_exp_refl N).mem_toOpenPartialHomeomorph_source
  · show -(0 : Matrix (Fin N) (Fin N) ℂ) ∈ (expChart N).source
    rw [neg_zero]
    exact (hasStrictFDerivAt_exp_refl N).mem_toOpenPartialHomeomorph_source
  · show Matrix.trace (0 : Matrix (Fin N) (Fin N) ℂ) ∈ Metric.ball 0 (2 * Real.pi)
    rw [Matrix.trace_zero]
    exact Metric.mem_ball_self (by linarith [Real.pi_pos])

/-- The image of the good neighborhood under the ambient exponential: an open
set containing `1`. -/
def expSUV : Set (Matrix (Fin N) (Fin N) ℂ) := (expChart N) '' expSUNbhd N

theorem expSUV_open : IsOpen (expSUV N) :=
  (expChart N).isOpen_image_of_subset_source (expSUNbhd_open N) (fun _X hX => hX.1.1.1)

theorem expSUV_subset_target : expSUV N ⊆ (expChart N).target := by
  rintro Y ⟨X, hX, rfl⟩
  exact (expChart N).map_source hX.1.1.1

theorem one_mem_expSUV :
    (1 : Matrix (Fin N) (Fin N) ℂ) ∈ expSUV N := by
  refine ⟨0, zero_mem_expSUNbhd N, ?_⟩
  show (expChart N) 0 = 1
  rw [show (expChart N) 0 = NormedSpace.exp (0 : Matrix (Fin N) (Fin N) ℂ) from rfl,
    NormedSpace.exp_zero]

/-- The carrier-side chart neighborhood: the preimage of the good ambient
neighborhood under the inclusion `su(N) → Mat(N)`. -/
def expSUchartU : Set (suN N) :=
  (fun X : suN N => (X : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' expSUNbhd N

/-- The group-side chart neighborhood: the preimage of the chart image of the
good ambient neighborhood under the inclusion `SU(N) → Mat(N)`. -/
def expSUchartV : Set (SU N) :=
  (fun g : SU N => (g : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' expSUV N

/-- A point of the good neighborhood whose exponential is unitary is
skew-Hermitian: unitary forces `star (exp X) = (exp X)⁻¹ = exp (-X)`, and the
exponential is injective on the chart source. -/
theorem isSkewHerm_of_mem_expSUNbhd {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ expSUNbhd N) (hg : NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsSkewHerm X := by
  obtain ⟨hg1, hg2⟩ := Unitary.mem_iff.mp hg
  have hstarinv : star (NormedSpace.exp X) = (NormedSpace.exp X)⁻¹ :=
    (inv_eq_right_inv hg2).symm
  have hkey : NormedSpace.exp (star X) = NormedSpace.exp (-X) := by
    rw [← exp_star_matrix, hstarinv, exp_neg_matrix]
  have h1 : star X ∈ (expChart N).source := hX.1.1.2
  have h2 : -X ∈ (expChart N).source := hX.1.2
  have hstareq : star X = -X := (expChart N).injOn h1 h2 hkey
  show Xᴴ = -X
  rw [← Matrix.star_eq_conjTranspose]
  exact hstareq

/-- A point of the good neighborhood whose exponential lies in `SU(N)` is
traceless: `det (exp X) = ℂ.exp (trace X) = 1`, and `trace X` has norm below
`2π`, forcing the integer multiple of `2π i` in `Complex.exp_eq_one_iff` to
vanish. -/
theorem trace_zero_of_mem_expSUNbhd {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ expSUNbhd N) (hg : NormedSpace.exp X ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) :
    Matrix.trace X = 0 := by
  obtain ⟨hgu, hdet1⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hg
  have hsk : IsSkewHerm X := isSkewHerm_of_mem_expSUNbhd N hX hgu
  have hexp1 : Complex.exp (Matrix.trace X) = 1 := by
    rw [← det_exp_skewHerm hsk]; exact hdet1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hball : Matrix.trace X ∈ Metric.ball (0 : ℂ) (2 * Real.pi) := hX.2
  have hlt : ‖(Matrix.trace X : ℂ)‖ < 2 * Real.pi := by
    have h := Metric.mem_ball.mp hball
    rwa [dist_eq_norm, sub_zero] at h
  have hnormI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hnorm : ‖(Matrix.trace X : ℂ)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, norm_mul, Complex.norm_intCast, hnormI]
  by_cases hn0 : n = 0
  · rw [hn0] at hn
    simpa using hn
  · exfalso
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h2 : ((|n| : ℤ) : ℝ) ≤ |(n : ℝ)| := by rw [Int.cast_abs]
      have h3 : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := Int.cast_le.mpr h1
      rw [Int.cast_one] at h3
      exact h3.trans h2
    have h4 : (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) := by
      have h5 := mul_le_mul_of_nonneg_right h1r
        (show (0 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_pos])
      rwa [one_mul] at h5
    rw [← hnorm] at h4
    linarith

/-- The chart inverse of a point of `SU(N)` lying in the chart image of the
good neighborhood is skew-Hermitian and traceless, i.e. an element of `su(N)`. -/
theorem suNLog_val_mem (g : SU N) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ expSUV N) :
    (expChart N).symm g ∈ suNRealSubmodule N := by
  obtain ⟨X, hX, hY⟩ := hg
  have hval : NormedSpace.exp X = (g : Matrix (Fin N) (Fin N) ℂ) := hY
  have hsk : IsSkewHerm X := by
    refine isSkewHerm_of_mem_expSUNbhd N hX ?_
    rw [hval]; exact g.prop.1
  have htr : Matrix.trace X = 0 := by
    refine trace_zero_of_mem_expSUNbhd N hX ?_
    rw [hval]; exact g.prop
  have hsymm : (expChart N).symm g = X := by
    rw [← hY, (expChart N).left_inv hX.1.1.1]
  rw [hsymm]
  exact ⟨hsk, htr⟩

open Classical in
/-- The total logarithm on `SU(N)`: the chart inverse on the chart image of
the good neighborhood, extended by `0` outside. -/
noncomputable def suNLog (g : SU N) : suN N :=
  ⟨if h : (g : Matrix (Fin N) (Fin N) ℂ) ∈ expSUV N then (expChart N).symm g else 0,
    by
      by_cases h : (g : Matrix (Fin N) (Fin N) ℂ) ∈ expSUV N
      · rw [dif_pos h]; exact suNLog_val_mem N g h
      · rw [dif_neg h]; exact ⟨isSkewHerm_zero, by simp⟩⟩

/-- On the chart image, the logarithm is the chart inverse. -/
theorem suNLog_eq (g : SU N) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ expSUV N) :
    suNLog N g = ⟨(expChart N).symm g, suNLog_val_mem N g hg⟩ :=
  Subtype.ext (dif_pos hg)

/-- Continuity into the carrier `su(N)` lifts from the representative map into
the ambient matrix space (the carrier carries the induced topology). -/
theorem continuousOn_subtype_of_coe {F : SU N → suN N} {s : Set (SU N)}
    (h : ContinuousOn (fun g => ((F g : suN N) : Matrix (Fin N) (Fin N) ℂ)) s) :
    ContinuousOn F s := by
  intro x hx
  have hnx : nhds (F x) = Filter.comap ((↑) : suN N → Matrix (Fin N) (Fin N) ℂ)
      (nhds ((F x : suN N) : Matrix (Fin N) (Fin N) ℂ)) := nhds_subtype _ _
  show Filter.Tendsto F (nhdsWithin x s) (nhds (F x))
  rw [hnx]
  exact (Filter.tendsto_comap_iff).2 (h x hx)

/-- The local homeomorphism block: the concrete realization of the final Lie
bundle conjuncts for `G = SU(N)`, `carrier = su(N)`. -/
theorem expSU_local_homeo_data :
    ∃ (U : Set (suN N)) (V : Set (SU N)),
      IsOpen U ∧ (0 : suN N) ∈ U ∧ IsOpen V ∧ (1 : SU N) ∈ V ∧
      Set.BijOn expSU U V ∧ ContinuousOn (suNLog N) V ∧
      (∀ x ∈ U, suNLog N (expSU x) = x) ∧ (∀ g ∈ V, expSU (suNLog N g) = g) ∧
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set (suN N)⦄, IsOpen O → x ∈ O →
        expSU '' (U ∩ O) ∈ nhds (expSU x) := by
  refine ⟨expSUchartU N, expSUchartV N,
    IsOpen.preimage continuous_subtype_val (expSUNbhd_open N),
    zero_mem_expSUNbhd N,
    IsOpen.preimage continuous_subtype_val (expSUV_open N),
    one_mem_expSUV N, ?_, ?_, ?_, ?_, ?_⟩
  · -- BijOn
    refine ⟨?_, ?_, ?_⟩
    · -- MapsTo
      intro X hX
      exact Set.mem_image_of_mem (expChart N) hX
    · -- InjOn
      intro X hX Y hY hXY
      have hX' : (X : Matrix (Fin N) (Fin N) ℂ) ∈ expSUNbhd N := hX
      have hY' : (Y : Matrix (Fin N) (Fin N) ℂ) ∈ expSUNbhd N := hY
      have h2 : NormedSpace.exp X.1 = NormedSpace.exp Y.1 :=
        congrArg Subtype.val hXY
      exact Subtype.ext ((expChart N).injOn hX'.1.1.1 hY'.1.1.1 h2)
    · -- SurjOn
      rintro g hg
      obtain ⟨X, hX, hY⟩ := hg
      have hval : NormedSpace.exp X = (g : Matrix (Fin N) (Fin N) ℂ) := hY
      have hsk : IsSkewHerm X := by
        refine isSkewHerm_of_mem_expSUNbhd N hX ?_
        rw [hval]; exact g.prop.1
      have htr : Matrix.trace X = 0 := by
        refine trace_zero_of_mem_expSUNbhd N hX ?_
        rw [hval]; exact g.prop
      exact ⟨⟨X, ⟨hsk, htr⟩⟩, hX, Subtype.ext hY⟩
  · -- ContinuousOn log
    have hsymm : ContinuousOn (fun g : SU N => (expChart N).symm g) (expSUchartV N) :=
      (expChart N).continuousOn_symm.comp' continuous_subtype_val.continuousOn
        (fun y hy => expSUV_subset_target N hy)
    have heq : ∀ g' ∈ (expSUchartV N),
        (((suNLog N g' : suN N) : Matrix (Fin N) (Fin N) ℂ)) = (expChart N).symm g' := by
      intro g' hg'
      rw [suNLog_eq N g' hg']
    exact continuousOn_subtype_of_coe N (hsymm.congr heq)
  · -- log (exp x) = x
    intro x hx
    have hx' : (x : Matrix (Fin N) (Fin N) ℂ) ∈ expSUNbhd N := hx
    have hV : ((expSU x : Matrix (Fin N) (Fin N) ℂ)) ∈ expSUV N :=
      Set.mem_image_of_mem (expChart N) hx'
    have hli : (expChart N).symm ((expChart N) x.1) = x.1 :=
      (expChart N).left_inv hx'.1.1.1
    exact (suNLog_eq N (expSU x) hV).trans (Subtype.ext hli)
  · -- exp (log g) = g
    intro g hg
    have hri : (expChart N) ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
        = (g : Matrix (Fin N) (Fin N) ℂ) :=
      (expChart N).right_inv (expSUV_subset_target N hg)
    refine Subtype.ext ?_
    show NormedSpace.exp ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ)
        = (g : Matrix (Fin N) (Fin N) ℂ)
    rw [congrArg Subtype.val (suNLog_eq N g hg)]
    show NormedSpace.exp ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
        = (g : Matrix (Fin N) (Fin N) ℂ)
    rw [show NormedSpace.exp ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
        = (expChart N) ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ)) from rfl, hri]
  · -- nhds condition
    intro x hx O hO hxO
    obtain ⟨O', hO'open, hxO', hO'sub⟩ :
        ∃ O' : Set (Matrix (Fin N) (Fin N) ℂ), IsOpen O' ∧
          ((x : Matrix (Fin N) (Fin N) ℂ) ∈ O') ∧
          ((fun X : suN N => (X : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' O') ⊆ O := by
      have hmem : O ∈ nhds x := hO.mem_nhds hxO
      obtain ⟨u, hu, husub⟩ := (mem_nhds_subtype _ _ _).mp hmem
      obtain ⟨O', hO'sub, hO'open, hxO'⟩ := mem_nhds_iff.mp hu
      exact ⟨O', hO'open, hxO', fun y hy => husub (hO'sub hy)⟩
    refine mem_nhds_subtype _ _ _ |>.2
      ⟨(expChart N) '' (expSUNbhd N ∩ O'), ?_, ?_⟩
    · have hopen : IsOpen ((expChart N) '' (expSUNbhd N ∩ O')) :=
        (expChart N).isOpen_image_of_subset_source
          (IsOpen.inter (expSUNbhd_open N) hO'open) (fun Y hY => hY.1.1.1.1)
      exact hopen.mem_nhds (Set.mem_image_of_mem (expChart N) ⟨hx, hxO'⟩)
    · intro g hg
      obtain ⟨X, hXmem, hXeq⟩ := hg
      have hval : NormedSpace.exp X = (g : Matrix (Fin N) (Fin N) ℂ) := hXeq
      have hsk : IsSkewHerm X := by
        refine isSkewHerm_of_mem_expSUNbhd N hXmem.1 ?_
        rw [hval]; exact g.prop.1
      have htr : Matrix.trace X = 0 := by
        refine trace_zero_of_mem_expSUNbhd N hXmem.1 ?_
        rw [hval]; exact g.prop
      exact ⟨⟨X, ⟨hsk, htr⟩⟩, ⟨hXmem.1, hO'sub hXmem.2⟩, Subtype.ext hXeq⟩

end LocalHomeo

end Judge.DeepMindSUNLie
