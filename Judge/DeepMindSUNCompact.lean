module

import Mathlib
import Judge.DeepMindYangMills
import Judge.DeepMindSUNLie
import Judge.DeepMindSUNBundle
import Judge.LieGroupPresentation

/-!
# Capstone: the compact simple Lie group structure on `SU(N)`

Assembles the judge's `CompactSimpleLieGroup (SUN N)` instantiation from the
concrete `su(N)` layer (`Judge.DeepMindSUNLie`, `Judge.DeepMindSUNBundle`):

* `sun_has_lie_algebra`: the full `has_lie_algebra` conjunction for `G = SUN N`,
  discharged conjunct-by-conjunct from `suNLieBundle` (carrier `su(N)`, adjoint
  action `suNconjMap`, exponential `expSU`, logarithm `suNLog`);
* the `SU(N)`/`SU(2)`/`SU(3)` mass-gap specializations, which require the
  `CompactSimpleLieGroup (SUN N)` instance and therefore live here rather than
  in `Judge.DeepMindYangMills`.

The remaining fields of `sun_compactSimpleLieGroup`
(`normal_subgroups_central`, `admits_lie_group`) are developed in later chunks;
until then the specialization theorems rest on the interim instance in
`Judge.DeepMindYangMills`.
-/

open scoped Real InnerProductSpace Topology Matrix BigOperators
open scoped SchwartzMap
open MeasureTheory
open TopologicalSpace

namespace DMYangMills

/-! ### `has_lie_algebra` for `SU(N)` -/

/-- The judge's `has_lie_algebra` conjunction realized concretely for
`G = SUN N`: carrier `su(N)` (skew-Hermitian traceless matrices), adjoint
action by conjugation, matrix exponential and its local logarithm. -/
theorem sun_has_lie_algebra (N : ℕ) (hN : 2 ≤ N) :
    ∃ (Lie : Type) (LR : LieRing Lie) (LA : LieAlgebra ℝ Lie) (_ : FiniteDimensional ℝ Lie)
      (NAG : NormedAddCommGroup Lie) (_ : NormedSpace ℝ Lie) (_ : ContinuousSMul ℝ Lie)
      (adjoint_action : SUN N → Lie →ₗ[ℝ] Lie)
      (exp : Lie → SUN N) (log : SUN N → Lie),
      1 < Module.finrank ℝ Lie ∧
      Continuous exp ∧ exp 0 = 1 ∧
      (∀ (x : Lie) (s t : ℝ), exp ((s + t) • x) = exp (s • x) * exp (t • x)) ∧
      adjoint_action 1 = LinearMap.id ∧
      (∀ (g h : SUN N) (X : Lie), adjoint_action (g * h) X = adjoint_action g (adjoint_action h X)) ∧
      (∀ (g : SUN N) (X Y : Lie), adjoint_action g ⁅X, Y⁆ = ⁅adjoint_action g X, adjoint_action g Y⁆) ∧
      (∀ (g : SUN N) (X : Lie), exp (adjoint_action g X) = g * exp X * g⁻¹) ∧
      (∀ X Y : Lie, HasDerivAt (fun t : ℝ => adjoint_action (exp (t • X)) Y) ⁅X, Y⁆ 0) ∧
      (∀ X Y : Lie, LR.toAddCommGroup.add X Y = NAG.toAddCommGroup.add X Y) ∧
      (∀ (t : ℝ) (X Y : Lie), ⁅X, t • Y⁆ = t • ⁅X, Y⁆) ∧
      (∀ (t : ℝ) (X Y : Lie), ⁅t • X, Y⁆ = t • ⁅X, Y⁆) ∧
      ∃ (U : Set Lie) (V : Set (SUN N)),
        IsOpen U ∧ (0 : Lie) ∈ U ∧ IsOpen V ∧ (1 : SUN N) ∈ V ∧
        Set.BijOn exp U V ∧ ContinuousOn log V ∧
        (∀ x ∈ U, log (exp x) = x) ∧ (∀ g ∈ V, exp (log g) = g) ∧
        ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set Lie⦄, IsOpen O → x ∈ O →
          exp '' (U ∩ O) ∈ nhds (exp x) := by
  have B := Judge.DeepMindSUNBundle.suNLieBundle (N := N) hN
  exact ⟨B.carrier, B.lieRing, B.lieAlgebra, B.finiteDim, B.normed, B.normedSpace,
    B.contSmul, B.adj, B.exp, B.log, B.props⟩

/-! ### Diagonalization of unitary matrices by unitary conjugation -/

theorem unitary_diagonalizable {N : ℕ} [DecidableEq (Fin N)] (k : Matrix (Fin N) (Fin N) ℂ)
    (hk : star k * k = 1) :
    ∃ (U : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ),
      star U * U = 1 ∧ (∀ j, ‖w j‖ = 1) ∧
      star U * k * U = Matrix.diagonal w := by
  classical
  have hdet : Matrix.det k ≠ 0 := by
    have h1 : Matrix.det (star k) * Matrix.det k = 1 := by
      rw [← Matrix.det_mul, hk, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1.symm
  have hkinv : star k = k⁻¹ := by
    have h1 : k⁻¹ * k = 1 := Matrix.nonsing_inv_mul k (isUnit_iff_ne_zero.mpr hdet)
    have h2 : k * k⁻¹ = 1 := Matrix.mul_nonsing_inv k (isUnit_iff_ne_zero.mpr hdet)
    calc star k = star k * (k * k⁻¹) := by rw [h2, mul_one]
      _ = (star k * k) * k⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = k⁻¹ := by rw [hk, one_mul]
  have hks : k * star k = 1 := by
    rw [hkinv]; exact Matrix.mul_nonsing_inv k (isUnit_iff_ne_zero.mpr hdet)
  -- a circle point off the spectrum of `-k`
  have hIoc : (Set.Ioc (-Real.pi) Real.pi).Infinite := Set.Ioc_infinite (by linarith [Real.pi_pos])
  have hexpInj : Set.InjOn (Circle.exp : ℝ → Circle) (Set.Ioc (-Real.pi) Real.pi) := by
    intro x hx y hy hxy
    rw [Circle.exp_eq_exp] at hxy
    obtain ⟨m, hm⟩ := hxy
    have h3 : (m:ℝ) * (2 * Real.pi) = x - y := by rw [hm]; ring
    have h1 : x - y < 2 * Real.pi := by linarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : -2 * Real.pi < x - y := by linarith [hx.1, hx.2, hy.1, hy.2]
    have key : m < 1 := by
      by_cases h : m < 1
      · exact h
      · push_neg at h
        exfalso
        have h4 : ((1:ℝ)) * (2 * Real.pi) ≤ (m:ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith [Real.pi_pos])
        linarith [h4, h3, h1]
    have key2 : -1 < m := by
      by_cases h : -1 < m
      · exact h
      · push_neg at h
        exfalso
        have h4 : (m:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith [Real.pi_pos])
        linarith [h4, h3, h2]
    have hm0 : m = 0 := by linarith
    rw [hm0] at hm
    simpa using hm
  have hcirc : Infinite Circle := by
    have h1 : ((Circle.exp : ℝ → Circle) '' (Set.Ioc (-Real.pi) Real.pi)).Infinite :=
      Set.Infinite.image hexpInj hIoc
    exact Set.infinite_univ_iff.mp (Set.Infinite.mono (fun z _ => Set.mem_univ z) h1)
  have hmon := Matrix.charpoly_monic (-k)
  have hq0 : (-k).charpoly ≠ 0 := by
    intro h
    rw [h] at hmon
    simp at hmon
  obtain ⟨c, hcne⟩ : ∃ c : Circle, (-k).charpoly.eval (c : ℂ) ≠ 0 := by
    by_contra hall
    push_neg at hall
    refine hq0 (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    have himg : ((fun z : Circle => (z : ℂ)) '' (Set.univ : Set Circle)).Infinite := by
      refine Set.Infinite.image ?_ (Set.infinite_univ_iff.mpr hcirc)
      intro x _ y _ h
      exact Subtype.coe_injective h
    exact Set.Infinite.mono (fun z hz => by
      obtain ⟨y, -, rfl⟩ := hz
      simpa using hall y) himg
  have hn1 : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
  have hcn : (c : ℂ) * star (c : ℂ) = 1 := by
    have h2 : Complex.normSq (c : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn1]; norm_num
    have hmc := Complex.mul_conj (c : ℂ)
    rwa [h2] at hmc
  have hcn2 : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [mul_comm]; exact hcn
  have hc0 : star (c : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hcn
    simp at hcn
  obtain ⟨k', hk'def⟩ : ∃ k' : Matrix (Fin N) (Fin N) ℂ, k' = (star (c : ℂ)) • k := ⟨_, rfl⟩
  have hk'u : star k' * k' = 1 := by
    rw [hk'def]
    rw [show star ((star (c : ℂ)) • k) = (c : ℂ) • star k by rw [star_smul, star_star]]
    rw [smul_mul_assoc, mul_smul_comm, hk, smul_smul, hcn, one_smul]
  have hdetk' : Matrix.det k' ≠ 0 := by
    have h1 : Matrix.det (star k') * Matrix.det k' = 1 := by
      rw [← Matrix.det_mul, hk'u, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1.symm
  have hk'inv : star k' = k'⁻¹ := by
    have h1 : k'⁻¹ * k' = 1 := Matrix.nonsing_inv_mul k' (isUnit_iff_ne_zero.mpr hdetk')
    have h2 : k' * k'⁻¹ = 1 := Matrix.mul_nonsing_inv k' (isUnit_iff_ne_zero.mpr hdetk')
    calc star k' = star k' * (k' * k'⁻¹) := by rw [h2, mul_one]
      _ = (star k' * k') * k'⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = k'⁻¹ := by rw [hk'u, one_mul]
  have hks' : k' * star k' = 1 := by
    rw [hk'inv]; exact Matrix.mul_nonsing_inv k' (isUnit_iff_ne_zero.mpr hdetk')
  -- `(1 + k')` is invertible
  have heval : (-k).charpoly.eval (c : ℂ)
      = Matrix.det ((c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + k) := by
    rw [Matrix.eval_charpoly]
    congr 1
    have hEq : (Matrix.scalar (Fin N) (c : ℂ) - (-k))
        = ((c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + k) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      · simp [Matrix.scalar_apply, Matrix.diagonal_apply, h]
    rw [hEq]
  have hsplit : (1 : Matrix (Fin N) (Fin N) ℂ) + k'
      = (star (c : ℂ)) • ((c : ℂ) • 1 + k) := by
    rw [hk'def, smul_add, smul_smul, hcn2, one_smul]
  have hdet2 : Matrix.det (1 + k')
      = ((star (c : ℂ)) ^ Fintype.card (Fin N)) * (-k).charpoly.eval (c : ℂ) := by
    rw [hsplit, Matrix.det_smul, ← heval]
  have hdetIk : Matrix.det (1 + k') ≠ 0 := by
    intro h0
    have h1 : ((star (c : ℂ)) ^ Fintype.card (Fin N)) * (-k).charpoly.eval (c : ℂ) = 0 := by
      rw [← hdet2, h0]
    rw [mul_eq_zero] at h1
    rcases h1 with h | h
    · exact pow_ne_zero (Fintype.card (Fin N)) hc0 h
    · exact hcne h
  -- Cayley transform
  obtain ⟨H, hHdef⟩ : ∃ H : Matrix (Fin N) (Fin N) ℂ,
      H = Complex.I • ((1 - k') * ((1 + k')⁻¹)) := ⟨_, rfl⟩
  have hIk1 : ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ) * (1 + k') = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetIk)
  have hIk2 : ((1 + k') * ((1 + k')⁻¹) : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetIk)
  have hcomm1 : k' * ((1 + k')⁻¹) = (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 + k')⁻¹) := by
    have h6 : (k' + 1) * ((1 + k')⁻¹) = 1 := by
      rw [add_comm, hIk2]
    rw [Matrix.add_mul, one_mul] at h6
    exact eq_sub_iff_add_eq.mpr h6
  have h1' : (k'⁻¹) * k' = 1 := Matrix.nonsing_inv_mul k' (isUnit_iff_ne_zero.mpr hdetk')
  have h3 : (1 : Matrix (Fin N) (Fin N) ℂ) + star k' = (k'⁻¹) * (1 + k') := by
    rw [hk'inv, Matrix.mul_add, Matrix.mul_one, h1', add_comm]
  have hstarIk : star (((1 + k')⁻¹) : Matrix (Fin N) (Fin N) ℂ)
      = (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 + k')⁻¹) := by
    have hkmul : k' * k'⁻¹ = 1 := Matrix.mul_nonsing_inv k' (isUnit_iff_ne_zero.mpr hdetk')
    have e2 : star (1 + k') * star ((1 + k')⁻¹) = 1 := by
      rw [← Matrix.star_mul, hIk1, star_one]
    have e3 : (k'⁻¹ * (1 + k')) * star ((1 + k')⁻¹) = 1 := by
      have e2' : star (1 + k') * star ((1 + k')⁻¹) = 1 := by
        rw [← Matrix.star_mul, hIk1, star_one]
      rwa [star_add, star_one, h3] at e2'
    have e4 : (1 + k') * star ((1 + k')⁻¹) = k' := by
      have e5 : k' * ((k'⁻¹ * (1 + k')) * star ((1 + k')⁻¹)) = k' * 1 := by
        rw [e3]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc k' (k'⁻¹) (1 + k'), hkmul, Matrix.one_mul,
        mul_one] at e5
      exact e5
    have e6 : star ((1 + k')⁻¹) = ((1 + k')⁻¹) * k' := by
      have e7 : ((1 + k')⁻¹) * ((1 + k') * star ((1 + k')⁻¹)) = ((1 + k')⁻¹) * k' := by
        rw [e4]
      rw [← Matrix.mul_assoc, hIk1, Matrix.one_mul] at e7
      exact e7
    have hXk' : ((1 + k')⁻¹) * k' = (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 + k')⁻¹) := by
      have e8 : ((1 + k')⁻¹) * k' = ((1 + k')⁻¹) * ((1 + k') - 1) := by
        rw [add_sub_cancel_left]
      rw [e8, mul_sub, hIk1, mul_one]
    rw [e6, hXk']
  have hAform : ((1 : Matrix (Fin N) (Fin N) ℂ) - k') * ((1 + k')⁻¹)
      = ((2:ℂ) • ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ)) - (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have h5 : (1 : Matrix (Fin N) (Fin N) ℂ) - k' = (1 + k') - ((2:ℂ) • k') := by
      rw [two_smul ℂ k']
      abel
    calc ((1 : Matrix (Fin N) (Fin N) ℂ) - k') * ((1 + k')⁻¹)
        = ((1 + k') - ((2:ℂ) • k')) * ((1 + k')⁻¹) := by rw [h5]
      _ = ((1 + k') * ((1 + k')⁻¹)) - (((2:ℂ) • k') * ((1 + k')⁻¹)) := Matrix.sub_mul _ _ _
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) - ((2:ℂ) • (k' * ((1 + k')⁻¹))) := by
            rw [hIk2, smul_mul_assoc]
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) - ((2:ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ)
            - ((1 + k')⁻¹))) := by rw [hcomm1]
      _ = ((2:ℂ) • ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ)) - (1 : Matrix (Fin N) (Fin N) ℂ) := by
            rw [smul_sub]
            module
  have hHform : H
      = (((2:ℂ) * Complex.I) • ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ)
        - (Complex.I:ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [hHdef, hAform, smul_sub, smul_smul, mul_comm Complex.I 2]
  have hstI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hHherm : H.IsHermitian := by
    have h2s : star (2:ℂ) = 2 := by
      exact Complex.conj_ofReal 2
    have hscD : star (((2:ℂ) * Complex.I)) = -(((2:ℂ) * Complex.I)) := by
      rw [star_mul, h2s, hstI]; ring
    have hstarH : star H = H := by
      rw [hHform, star_sub, star_smul, star_smul, star_one, hstarIk, hscD, hstI]
      module
    exact hstarH
  have hIe : (Complex.I:ℂ) • H
      = ((-2:ℂ) • ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ)) + (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hHdef, hAform, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
      show (((Complex.I:ℂ) * Complex.I) * 2) = (-2:ℂ) from by rw [Complex.I_mul_I]; ring,
      show ((Complex.I:ℂ) * Complex.I) = (-1:ℂ) from Complex.I_mul_I]
    module
  have hImiH : ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • H)
      = (2:ℂ) • ((1 + k')⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hIe]
    module
  have hIpiH : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • H)
      = (2:ℂ) • (k' * ((1 + k')⁻¹)) := by
    rw [hcomm1, hIe]
    module
  have hkw : k' * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • H)
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • H) := by
    rw [hImiH, hIpiH, mul_smul_comm]
  -- spectral theorem
  have hspec := hHherm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨D, hDdef⟩ : ∃ D : Matrix (Fin N) (Fin N) ℂ,
      D = Matrix.diagonal (fun j => ((hHherm.eigenvalues j : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hDco : (Matrix.diagonal (fun j => ((hHherm.eigenvalues j : ℝ) : ℂ)))
      = Matrix.diagonal (RCLike.ofReal ∘ hHherm.eigenvalues) := rfl
  obtain ⟨V, hVHD⟩ : ∃ V : ↥(unitary (Matrix (Fin N) (Fin N) ℂ)),
      H = (((V : Matrix (Fin N) (Fin N) ℂ) * D) * star (V : Matrix (Fin N) (Fin N) ℂ)) := by
    refine ⟨hHherm.eigenvectorUnitary, ?_⟩
    rw [hDdef, hDco]
    exact hspec
  have hVsu : star ((V : Matrix (Fin N) (Fin N) ℂ)) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    (Unitary.mem_iff.mp V.prop).1
  have hVvs : ((V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
    (Unitary.mem_iff.mp V.prop).2
  have hVconj : ∀ X : Matrix (Fin N) (Fin N) ℂ,
      (((star (V : Matrix (Fin N) (Fin N) ℂ) * (((V : Matrix (Fin N) (Fin N) ℂ) * X)
          * star (V : Matrix (Fin N) (Fin N) ℂ))) * (V : Matrix (Fin N) (Fin N) ℂ))) = X := by
    intro X
    rw [Matrix.mul_assoc (V:Matrix (Fin N) (Fin N) ℂ) X (star (V:Matrix (Fin N) (Fin N) ℂ)),
      ← Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) (V:Matrix (Fin N) (Fin N) ℂ)
        (X * star (V:Matrix (Fin N) (Fin N) ℂ)),
      hVsu, Matrix.one_mul,
      Matrix.mul_assoc X (star (V:Matrix (Fin N) (Fin N) ℂ)) (V:Matrix (Fin N) (Fin N) ℂ),
      hVsu, Matrix.mul_one]
  have hVpair : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      ((((star (V : Matrix (Fin N) (Fin N) ℂ) * X) * (V : Matrix (Fin N) (Fin N) ℂ))
          * ((star (V : Matrix (Fin N) (Fin N) ℂ) * Y) * (V : Matrix (Fin N) (Fin N) ℂ))))
      = (((star (V : Matrix (Fin N) (Fin N) ℂ) * (X * Y)) * (V : Matrix (Fin N) (Fin N) ℂ))) := by
    intro X Y
    rw [Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ) * X) (V:Matrix (Fin N) (Fin N) ℂ)
        ((star (V:Matrix (Fin N) (Fin N) ℂ) * Y) * (V:Matrix (Fin N) (Fin N) ℂ))]
    rw [Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) Y (V:Matrix (Fin N) (Fin N) ℂ)]
    rw [← Matrix.mul_assoc (V:Matrix (Fin N) (Fin N) ℂ) (star (V:Matrix (Fin N) (Fin N) ℂ))
        (Y * (V:Matrix (Fin N) (Fin N) ℂ)), hVvs, Matrix.one_mul]
    rw [Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) X (Y * (V:Matrix (Fin N) (Fin N) ℂ))]
    rw [← Matrix.mul_assoc X Y (V:Matrix (Fin N) (Fin N) ℂ)]
    rw [← Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) (X * Y) (V:Matrix (Fin N) (Fin N) ℂ)]
  have hconj1 : ((((V : Matrix (Fin N) (Fin N) ℂ) * ((1 : Matrix (Fin N) (Fin N) ℂ)
          + Complex.I • D)) * star (V : Matrix (Fin N) (Fin N) ℂ)))
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • H) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm, Matrix.add_mul, hVvs, smul_mul_assoc,
      ← hVHD]
  have hconj2 : ((((V : Matrix (Fin N) (Fin N) ℂ) * ((1 : Matrix (Fin N) (Fin N) ℂ)
          - Complex.I • D)) * star (V : Matrix (Fin N) (Fin N) ℂ)))
      = ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • H) := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, Matrix.sub_mul, hVvs, smul_mul_assoc,
      ← hVHD]
  have hMkey : (((star (V : Matrix (Fin N) (Fin N) ℂ) * k') * (V : Matrix (Fin N) (Fin N) ℂ))
      * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D))
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) := by
    have e1 : ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
        = (((star (V : Matrix (Fin N) (Fin N) ℂ) * ((1 : Matrix (Fin N) (Fin N) ℂ)
            - Complex.I • H)) * (V : Matrix (Fin N) (Fin N) ℂ))) := by
      rw [← hVconj ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D), ← hconj2]
    have e2 : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D)
        = (((star (V : Matrix (Fin N) (Fin N) ℂ) * ((1 : Matrix (Fin N) (Fin N) ℂ)
            + Complex.I • H)) * (V : Matrix (Fin N) (Fin N) ℂ))) := by
      rw [← hVconj ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D), ← hconj1]
    rw [e1, hVpair, hkw, e2]
  -- diagonals
  have hDadd : ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D)
      = Matrix.diagonal (fun j => ((1:ℂ) + Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ))) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hDdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [hDdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, h]
  have hDsub : ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
      = Matrix.diagonal (fun j => ((1:ℂ) - Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ))) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hDdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [hDdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, h]
  have hsN : ∀ x : ℝ, Complex.normSq (((1:ℂ) + Complex.I * (x:ℂ)))
      = ((1:ℝ) + x^2) := by
    intro x
    have hform : ((1:ℂ) + Complex.I * (x:ℂ)) = ((1:ℝ):ℂ) + (x:ℂ) * Complex.I := by
      rw [mul_comm (Complex.I:ℂ) ((x:ℝ):ℂ), Complex.ofReal_one]
    rw [hform, Complex.normSq_add_mul_I]; ring
  have hzz : ∀ x : ℝ, (((1:ℂ) - Complex.I * (x:ℂ)) * ((1:ℂ) + Complex.I * (x:ℂ)))
      = ((1:ℂ) + ((x^2 : ℝ) : ℂ)) := by
    intro x
    have hI2 : Complex.I * Complex.I = (-1:ℂ) := Complex.I_mul_I
    rw [show (((1:ℂ) - Complex.I * (x:ℂ)) * ((1:ℂ) + Complex.I * (x:ℂ)))
        = (1:ℂ) - (Complex.I * Complex.I) * ((x:ℂ) * (x:ℂ)) from by ring, hI2]
    push_cast
    ring
  have hsqA : ∀ x : ℝ, ‖((1:ℂ) + Complex.I * (x:ℂ))‖ ^ 2 = ((1:ℝ) + x^2) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, hsN x]
  have hsqB : ∀ x : ℝ, ‖((1:ℂ) - Complex.I * (x:ℂ))‖ ^ 2 = ((1:ℝ) + x^2) := by
    intro x
    have hnc : ‖star ((1:ℂ) - Complex.I * (x:ℂ))‖ = ‖((1:ℂ) - Complex.I * (x:ℂ))‖ :=
      Complex.norm_conj _
    have hconjN : star ((1:ℂ) - Complex.I * (x:ℂ)) = (1:ℂ) + Complex.I * (x:ℂ) := by
      rw [star_sub, star_mul, star_one, hstI,
        show star ((x:ℝ):ℂ) = ((x:ℝ):ℂ) from Complex.conj_ofReal x]
      ring
    rw [← hnc, hconjN, hsqA x]
  have habs : ∀ x : ℝ, ‖((1:ℂ) + Complex.I * (x:ℂ))‖ = ‖((1:ℂ) - Complex.I * (x:ℂ))‖ := by
    intro x
    have e1 := hsqA x
    have e2 := hsqB x
    rw [pow_two, pow_two] at e1 e2
    rcases mul_self_eq_mul_self_iff.mp (e1.trans e2.symm) with h | h
    · exact h
    · linarith [norm_nonneg ((1:ℂ) + Complex.I * (x:ℂ)),
        norm_nonneg ((1:ℂ) - Complex.I * (x:ℂ)), h]
  have hbne : ∀ x : ℝ, ‖((1:ℂ) - Complex.I * (x:ℂ))‖ ≠ 0 := by
    intro x h0
    have hh := hsqB x
    rw [h0] at hh
    norm_num at hh
    linarith [sq_nonneg x]
  have hne : ∀ j : Fin N, ((1:ℂ) - Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ)) ≠ 0 := by
    intro j h0
    have h1' : (1:ℂ) = Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ) := sub_eq_zero.mp h0
    have hre : (Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ)).re = (1:ℂ).re := by rw [h1']
    have him : (Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ)).im = (1:ℂ).im := by rw [h1']
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re] at hre
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im] at him
    simp at hre him
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin N) (Fin N) ℂ, W = Matrix.diagonal
      (fun j => (((1:ℂ) + Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ))
        * (((1:ℂ) - Complex.I * ((hHherm.eigenvalues j : ℝ) : ℂ))⁻¹))) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Matrix (Fin N) (Fin N) ℂ, R = Matrix.diagonal
      (fun j => (((1:ℂ) + (((hHherm.eigenvalues j : ℝ)^2 : ℝ) : ℂ))⁻¹)) := ⟨_, rfl⟩
  have hWkey : W * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
      = ((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) := by
    rw [hWdef, hDsub, Matrix.diagonal_mul_diagonal, hDadd]
    congr 1
    funext j
    field_simp [hne j]
  have hIr : (((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
      * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R)) = 1 := by
    rw [hDsub, hDadd, hRdef, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext j
    have hpos : ((1:ℂ) + (((hHherm.eigenvalues j)^2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      have h2 : (((1:ℂ) + (((hHherm.eigenvalues j)^2 : ℝ) : ℂ))).re
          = ((0:ℂ)).re := by rw [h0]
      simp [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_pow] at h2
      linarith [sq_nonneg (hHherm.eigenvalues j)]
    rw [← mul_assoc, hzz (hHherm.eigenvalues j), mul_inv_cancel₀ hpos]
  have hMeq : (((star (V : Matrix (Fin N) (Fin N) ℂ) * k') * (V : Matrix (Fin N) (Fin N) ℂ))) = W := by
    have s1 : ((((star (V : Matrix (Fin N) (Fin N) ℂ) * k') * (V : Matrix (Fin N) (Fin N) ℂ))
        * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D))
        * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R))
        = (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D)
          * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R)) :=
      congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ =>
        Z * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R)) hMkey
    rw [Matrix.mul_assoc ((star (V:Matrix (Fin N) (Fin N) ℂ) * k') * (V:Matrix (Fin N) (Fin N) ℂ))
        ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
        (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R), hIr, Matrix.mul_one] at s1
    have s2 : ((W * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D))
        * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R))
        = (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D)
          * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R)) :=
      congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ =>
        Z * (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R)) hWkey
    rw [Matrix.mul_assoc W ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.I • D)
        (((1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • D) * R), hIr, Matrix.mul_one] at s2
    rw [s1, ← s2]
  refine ⟨((V : Matrix (Fin N) (Fin N) ℂ)), (fun j => (c:ℂ) * W j j), hVsu, ?_, ?_⟩
  · intro j
    rw [norm_mul, Circle.norm_coe, one_mul, hWdef, Matrix.diagonal_apply, if_pos rfl,
      norm_mul, norm_inv, habs (hHherm.eigenvalues j)]
    exact mul_inv_cancel₀ (hbne (hHherm.eigenvalues j))
  · show ((star (V : Matrix (Fin N) (Fin N) ℂ)) * k * (V : Matrix (Fin N) (Fin N) ℂ))
      = Matrix.diagonal (fun j => (c:ℂ) * W j j)
    have hkc : k = ((c:ℂ) • k') := by
      rw [hk'def, smul_smul, hcn, one_smul]
    have hk'W : k' = (((V : Matrix (Fin N) (Fin N) ℂ) * W)
        * star (V : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [← hMeq,
        ← Matrix.mul_assoc (V:Matrix (Fin N) (Fin N) ℂ) (star (V:Matrix (Fin N) (Fin N) ℂ) * k')
          (V:Matrix (Fin N) (Fin N) ℂ),
        ← Matrix.mul_assoc (V:Matrix (Fin N) (Fin N) ℂ) (star (V:Matrix (Fin N) (Fin N) ℂ)) k',
        hVvs, Matrix.one_mul,
        Matrix.mul_assoc k' (V:Matrix (Fin N) (Fin N) ℂ) (star (V:Matrix (Fin N) (Fin N) ℂ)),
        hVvs, Matrix.mul_one]
    rw [hkc, hk'W, Matrix.mul_smul,
      ← Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) ((V:Matrix (Fin N) (Fin N) ℂ) * W)
        (star (V:Matrix (Fin N) (Fin N) ℂ)),
      ← Matrix.mul_assoc (star (V:Matrix (Fin N) (Fin N) ℂ)) (V:Matrix (Fin N) (Fin N) ℂ) W,
      hVsu, Matrix.one_mul,
      smul_mul_assoc,
      Matrix.mul_assoc W (star (V:Matrix (Fin N) (Fin N) ℂ)) (V:Matrix (Fin N) (Fin N) ℂ),
      hVsu, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hWdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [hWdef, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hij]


/-! ### Chunk 6k part 2: supporting algebra for `normal_subgroups_central` -/

open scoped ComplexConjugate

/-- Complex exponential converts multiplication by a natural to a power. -/
private theorem cexp_pow_nat (x : ℂ) : ∀ n : ℕ, (Complex.exp x) ^ n = Complex.exp ((n : ℝ) * x)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, cexp_pow_nat x n]
      push_cast
      rw [add_mul, one_mul, Complex.exp_add]

/-- Every nonzero complex number has an `n`-th root for `n > 0`. -/
private theorem exists_croot (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) :
    ∃ w : ℂ, w ^ n = z := by
  refine ⟨Complex.exp (Complex.log z / (n : ℝ)), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hn0c : ((n : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact hn0 (Complex.ofReal_eq_zero.mp h)
  have hmid : Complex.exp ((n : ℝ) * (Complex.log z / (n : ℝ))) = Complex.exp (Complex.log z) := by
    congr 1
    field_simp [hn0c]
  rw [cexp_pow_nat, hmid, Complex.exp_log hz]

/-- A two-point support sum over `Fin N`. -/
private theorem sum_two_if {N : ℕ} (i j : Fin N) (hij : i ≠ j) (A B : ℂ) :
    ∑ r : Fin N, (if r = i then A else if r = j then B else 0) = A + B := by
  classical
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero (fun r hr => by
    obtain ⟨hj, hin⟩ := Finset.mem_erase.mp hr
    obtain ⟨hi, _⟩ := Finset.mem_erase.mp hin
    simp [hj, hi])]
  simp [hij, Ne.symm hij]

/-- Pointwise product of two 2-point supported families, one with a tail. -/
private theorem mul_if2tail {N : ℕ} {i j : Fin N} (hij : i ≠ j) {r : Fin N}
    (X1 X2 Y1 Y2 T : ℂ) :
    ((if r = i then X1 else if r = j then X2 else (0 : ℂ)) *
      (if r = i then Y1 else if r = j then Y2 else T))
      = (if r = i then X1 * Y1 else if r = j then X2 * Y2 else (0 : ℂ)) := by
  by_cases h : r = i
  · subst h; simp [hij]
  · by_cases h2 : r = j
    · subst h2; simp [Ne.symm hij]
    · simp [h, h2]

/-- Pointwise product killing a two-point family against a vanishing one. -/
private theorem mul_if2_zero {N : ℕ} {i j : Fin N} {r : Fin N} (X1 X2 T : ℂ) :
    ((if r = i then X1 else if r = j then X2 else (0 : ℂ)) *
      (if r = i then (0 : ℂ) else if r = j then 0 else T)) = 0 := by
  by_cases h : r = i
  · subst h; simp
  · by_cases h2 : r = j
    · subst h2; simp
    · simp [h, h2]

/-- The embedded blocks multiply inside the block family. -/
private theorem block_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b a' b' : ℂ) :
    blockMatrix i j a b * blockMatrix i j a' b'
      = blockMatrix i j (a * a' - conj b * b') (conj a * b' + b * a') := by
  ext p q
  rw [blockMatrix_mul_apply hij a b _ p q]
  by_cases hp : p = i
  · rw [hp, if_pos rfl]
    by_cases hq : q = i
    · rw [hq, blockMatrix_diag_row_i a' b', blockMatrix_off_row_j hij a' b',
        blockMatrix_diag_row_i]
      ring
    · by_cases hq2 : q = j
      · rw [hq2, blockMatrix_off_row_i hij a' b', blockMatrix_diag_row_j hij a' b',
          blockMatrix_off_row_i hij]
        simp
        ring
      · rw [blockMatrix_row_i_zero a' b' hq hq2, blockMatrix_row_j_zero hij a' b' hq hq2,
          blockMatrix_row_i_zero (a * a' - conj b * b') (conj a * b' + b * a') hq hq2]
        ring
  · by_cases hp2 : p = j
    · rw [if_neg hp, hp2, if_pos rfl]
      by_cases hq : q = i
      · rw [hq, blockMatrix_diag_row_i a' b', blockMatrix_off_row_j hij a' b',
          blockMatrix_off_row_j hij]
        ring
      · by_cases hq2 : q = j
        · rw [hq2, blockMatrix_off_row_i hij a' b', blockMatrix_diag_row_j hij a' b',
            blockMatrix_diag_row_j hij]
          simp
          ring
        · rw [blockMatrix_row_i_zero a' b' hq hq2, blockMatrix_row_j_zero hij a' b' hq hq2,
            blockMatrix_row_j_zero hij (a * a' - conj b * b') (conj a * b' + b * a') hq hq2]
          ring
    · rw [if_neg hp, if_neg hp2]
      by_cases hpq : p = q
      · rw [blockMatrix_apply_row_out a' b' hp hp2 q, if_pos hpq,
          blockMatrix_apply_row_out (a * a' - conj b * b') (conj a * b' + b * a') hp hp2 q,
          if_pos hpq]
      · rw [blockMatrix_apply_row_out a' b' hp hp2 q, if_neg hpq,
          blockMatrix_apply_row_out (a * a' - conj b * b') (conj a * b' + b * a') hp hp2 q,
          if_neg hpq]

/-- Powers of the diagonal torus block stay torus blocks. -/
private theorem block_pow_torus {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a : ℂ) :
    ∀ k : ℕ, (blockMatrix i j a 0) ^ k = blockMatrix i j (a ^ k) 0
  | 0 => by rw [pow_zero, pow_zero, blockMatrix_one_zero hij]
  | k + 1 => by
      rw [pow_succ, block_pow_torus hij a k, block_mul hij (a ^ k) 0 a 0, pow_succ]
      simp

/-- A unitary 2x2 matrix with determinant 1 is an embedded block. -/
private theorem su2_block_form (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : star V * V = 1) (hdet : V.det = 1) :
    ∃ x y : ℂ, x * conj x + y * conj y = 1 ∧
      V = blockMatrix (0 : Fin 2) (1 : Fin 2) x y := by
  classical
  have hd0 : V.det ≠ 0 := by simp [hdet]
  have hdU : IsUnit V.det := isUnit_iff_ne_zero.mpr hd0
  have hVinv : V⁻¹ = star V := by
    rw [← mul_one (star V), ← Matrix.mul_nonsing_inv V hdU, ← mul_assoc, hV, one_mul]
  have hVs : V * star V = 1 := by
    rw [← hVinv, Matrix.mul_nonsing_inv V hdU]
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hVs
  have e01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hVs
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hVs
  have e11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hVs
  simp [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Fin.sum_univ_two] at e00 e01 e10 e11
  have hdet2 : V 0 0 * V 1 1 - V 0 1 * V 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have key1 : V 0 0 = conj (V 1 1) := by
    linear_combination conj (V 1 1) * hdet2 + (V 1 0 : ℂ) * e01 - (V 0 0 : ℂ) * e11
  have key2 : V 0 1 = -conj (V 1 0) := by
    by_cases h11 : V 1 1 = 0
    · have h00 : V 0 0 = 0 := by rw [key1, h11]; simp
      have hv01 : V 0 1 * conj (V 0 1) = 1 := by rw [← e00, h00]; simp
      have hv01n : V 0 1 ≠ 0 := by
        intro h0
        rw [h0] at hv01
        simp at hv01
      have hprod : V 0 1 * V 1 0 = -1 := by
        have h2 := hdet2
        rw [h00, h11, zero_mul, zero_sub] at h2
        linear_combination -h2
      have hcj : conj (V 0 1) * conj (V 1 0) = -1 := by
        have h := congrArg conj hprod
        simpa [star_neg] using h
      have h5 : (V 0 1 : ℂ) * (conj (V 0 1) * conj (V 1 0)) = (V 0 1 : ℂ) * (-1) :=
        congrArg (fun z : ℂ => (V 0 1 : ℂ) * z) hcj
      rw [← mul_assoc, hv01, one_mul, mul_neg] at h5
      linear_combination h5
    · have h10 := e10
      rw [key1, Complex.conj_conj] at h10
      have hsplit : V 1 1 * (V 1 0 + conj (V 0 1)) = 0 := by
        linear_combination h10
      have hsum : V 1 0 + conj (V 0 1) = 0 := by
        rcases mul_eq_zero.mp hsplit with h | h
        · exact absurd h h11
        · exact h
      have hb : conj (V 1 0) + V 0 1 = 0 := by
        have h0 : star (V 1 0 + conj (V 0 1)) = star (0 : ℂ) := congrArg star hsum
        rw [star_add, star_zero] at h0
        rwa [RCLike.star_def, Complex.conj_conj] at h0
      linear_combination hb
  refine ⟨V 0 0, V 1 0, ?_, ?_⟩
  · have hN0 : V 0 1 * conj (V 0 1) = V 1 0 * conj (V 1 0) := by
      rw [key2]
      simp
      ring
    linear_combination e00 - hN0
  · ext p q
    by_cases hp0 : p = 0
    · subst hp0
      by_cases hq0 : q = 0
      · subst hq0
        simp [blockMatrix_apply, key1]
      · have hq1 : q = 1 := by
          have hqv0 : (q : ℕ) ≠ 0 := fun h => hq0 (Fin.val_injective h)
          have := q.isLt
          omega
        subst hq1
        simp [blockMatrix_apply, key2]
    · have hp1 : p = 1 := by
        have hpv0 : (p : ℕ) ≠ 0 := fun h => hp0 (Fin.val_injective h)
        have := p.isLt
        omega
      subst hp1
      by_cases hq0 : q = 0
      · subst hq0
        simp [blockMatrix_apply]
      · have hq1 : q = 1 := by
          have hqv0 : (q : ℕ) ≠ 0 := fun h => hq0 (Fin.val_injective h)
          have := q.isLt
          omega
        subst hq1
        simp [blockMatrix_apply, key1, Complex.conj_conj]


/-! ### Chunk 6k part 3: normal subgroups of `SUN N` are trivial or central -/

section Chunk6kPart3Helpers

private theorem fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  by_cases h : r = 0
  · exact Or.inl h
  · refine Or.inr (Fin.ext ?_)
    have := r.isLt
    have : r.val ≠ 0 := by intro hh; exact h (Fin.ext hh)
    omega

private theorem star_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : star A * A = 1) : A.det ≠ 0 := by
  have hAd1 : (star A).det * A.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  intro hh
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hh] at hAd1
  simpa using hAd1

set_option maxHeartbeats 1000000 in
private theorem star_eq_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (h : star A * A = 1) : A⁻¹ = star A := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (star_det_ne_zero h)
  have h3 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have h4 : A⁻¹ = star A * A * A⁻¹ := by rw [h, one_mul]
  rw [h4, Matrix.mul_assoc, h3, mul_one]

private theorem star_mul_self_of_star {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : star A * A = 1) : A * star A = 1 := by
  rw [← star_eq_inv h, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (star_det_ne_zero h))]

private theorem unit_block_inv {N : ℕ} {i j : Fin N} (hij : i ≠ j) {z : ℂ}
    (hz : z * conj z = 1) :
    (blockMatrix i j z 0)⁻¹ = blockMatrix i j (conj z) 0 := by
  rw [star_eq_inv (blockMatrix_star_mul_self hij z 0 (by rw [hz]; simp)),
    blockMatrix_star_eq hij z 0]
  simp

/-! ### Reverse-pair identity -/

private theorem blockMatrix_swap_pair {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (a b : ℂ) :
    blockMatrix q p a b = blockMatrix p q (conj a) (-conj b) := by
  ext r s
  rw [blockMatrix_apply, blockMatrix_apply]
  by_cases hrq : r = q
  · by_cases hsq : s = q
    · rw [hrq, hsq]
      simp [hpq, Ne.symm hpq]
    · by_cases hsp : s = p
      · rw [hrq, hsp]
        simp [hpq, Ne.symm hpq]
      · rw [hrq]
        simp [hsq, hsp, Ne.symm hpq, hpq]
  · by_cases hrp : r = p
    · by_cases hsq : s = q
      · rw [hrp, hsq]
        simp [hpq, Ne.symm hpq]
      · by_cases hsp : s = p
        · rw [hrp, hsp]
          simp [hpq, Ne.symm hpq]
        · rw [hrp]
          simp [hsq, hsp, hpq, Ne.symm hpq]
    · by_cases hsq : s = q
      · rw [hsq]
        simp [hrq, hrp, Ne.symm hpq, hpq]
      · by_cases hsp : s = p
        · rw [hsp]
          simp [hrq, hrp, Ne.symm hpq, hpq]
        · simp [hrq, hrp, hsq, hsp, Ne.symm hpq, hpq]

/-! ### Relabeling: conjugation by a corner swap sharing one index -/

set_option maxHeartbeats 1000000 in
private theorem block_conj_relabel1 {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (a b : ℂ) :
    blockMatrix j k 0 1 * blockMatrix i j a b * star (blockMatrix j k 0 1)
      = blockMatrix i k a b := by
  classical
  have hstar : star (blockMatrix j k 0 1) = blockMatrix j k 0 (-1) := by
    rw [blockMatrix_star_eq hjk 0 1]
    ext r s
    simp
  rw [hstar, Matrix.mul_assoc]
  set C := blockMatrix j k 0 (-1) with hCdef
  set A := blockMatrix i j a b with hAdef
  -- rows of `C`
  have Ci : ∀ q, C i q = if i = q then 1 else 0 := fun q =>
    blockMatrix_apply_row_out 0 (-1) hij hik q
  have Cj : ∀ q, C j q = if q = k then 1 else 0 := by
    intro q
    rw [hCdef, blockMatrix_apply, if_pos rfl]
    by_cases h : q = k
    · have h1 : q ≠ j := fun hc => hjk (hc ▸ h)
      simp [h, h1, hjk.symm]
    · by_cases h2 : q = j
      · simp [h, h2, hjk]
      · simp [h, h2]
  have Ck : ∀ q, C k q = if q = j then -(1 : ℂ) else 0 := by
    intro q
    rw [hCdef, blockMatrix_apply, if_neg (show (k : Fin N) ≠ j from hjk.symm), if_pos rfl]
    by_cases h : q = j
    · simp [h]
    · by_cases h2 : q = k
      · simp [h, h2]
      · simp [h, h2]
  have Co : ∀ p, p ≠ j → p ≠ k → ∀ q, C p q = if p = q then 1 else 0 := fun p hp hpk q =>
    blockMatrix_apply_row_out 0 (-1) hp hpk q
  -- rows of `A * C`
  have ACi : ∀ q, (A * C) i q
      = a * (if i = q then 1 else 0) + -conj b * (if q = k then 1 else 0) := by
    intro q
    rw [hAdef, blockMatrix_mul_apply hij a b _ i q, if_pos rfl, Ci, Cj]
  have ACj : ∀ q, (A * C) j q
      = b * (if i = q then 1 else 0) + conj a * (if q = k then 1 else 0) := by
    intro q
    rw [hAdef, blockMatrix_mul_apply hij a b _ j q,
      if_neg (show (j : Fin N) ≠ i from fun hc => hij hc.symm), if_pos rfl, Ci, Cj]
  have ACk : ∀ q, (A * C) k q = if q = j then -(1 : ℂ) else 0 := by
    intro q
    rw [hAdef, blockMatrix_mul_apply hij a b _ k q,
      if_neg (show (k : Fin N) ≠ i from fun hc => hik hc.symm),
      if_neg (show (k : Fin N) ≠ j from fun hc => hjk hc.symm), Ck]
  have ACo : ∀ p, p ≠ i → p ≠ j → p ≠ k → ∀ q, (A * C) p q = if p = q then 1 else 0 := by
    intro p hp hpj hpk q
    rw [hAdef, blockMatrix_mul_apply hij a b _ p q, if_neg (show p ≠ i from hp),
      if_neg (show p ≠ j from hpj), Co p hpj hpk q]
  -- main case analysis
  ext p q
  rw [blockMatrix_mul_apply hjk 0 1 _ p q]
  by_cases hpj : p = j
  · rw [hpj, if_pos rfl]
    simp only [zero_mul, zero_add, neg_mul, star_one]
    rw [ACk]
    by_cases hq : q = j
    · simp [hq, blockMatrix_apply_row_out a b (show j ≠ i from fun hc => hij hc.symm) hjk]
    · have hq' : (j : Fin N) ≠ q := fun hc => hq hc.symm
      simp [hq, hq', blockMatrix_apply_row_out a b (show j ≠ i from fun hc => hij hc.symm) hjk]
  · by_cases hpk : p = k
    · rw [hpk, if_pos rfl, if_neg (show (k : Fin N) ≠ j from hjk.symm)]
      simp only [one_mul, map_zero, zero_mul, zero_add]
      rw [ACj]
      by_cases hq : q = i
      · simp [hq, hik, blockMatrix_off_row_j hik]
      · by_cases hq2 : q = k
        · simp [hq, hq2, hik, blockMatrix_diag_row_j hik]
        · have hq3 : (k : Fin N) ≠ q := fun hc => hq2 hc.symm
          have hq4 : (i : Fin N) ≠ q := fun hc => hq hc.symm
          simp [hq, hq2, hq4, blockMatrix_row_j_zero hik a b hq hq2]
    · by_cases hpi : p = i
      · rw [hpi, if_neg hij, if_neg hik, ACi]
        by_cases hq : q = i
        · simp [hq, hik, blockMatrix_diag_row_i]
        · by_cases hq2 : q = k
          · simp [hq, hq2, hik, blockMatrix_off_row_i hik]
          · have hq4 : (i : Fin N) ≠ q := fun hc => hq hc.symm
            simp [hq, hq2, hq4, blockMatrix_row_i_zero a b hq hq2]
      · rw [if_neg (show p ≠ j from hpj), if_neg (show p ≠ k from hpk), ACo p hpi hpj hpk,
          blockMatrix_apply_row_out a b hpi hpk q]

/-- Conjugation by a corner swap on the FIRST index: `(i,j)`-block goes to `(k,j)`-block. -/
private theorem block_conj_relabel2 {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b : ℂ) :
    blockMatrix i k 0 1 * blockMatrix i j a b * star (blockMatrix i k 0 1)
      = blockMatrix k j a b := by
  have h1 := block_conj_relabel1 (i := j) (j := i) (k := k) (Ne.symm hij) hik hjk (conj a) (-conj b)
  rw [← blockMatrix_swap_pair (Ne.symm hij) a b,
    blockMatrix_swap_pair (Ne.symm hjk) (conj a) (-conj b)] at h1
  simpa using h1

/-- Transport of a 2x2 block conjugation identity to any embedded pair. -/
private theorem block_conj_transport {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b x y ν : ℂ)
    (h2 : star (blockMatrix (0 : Fin 2) (1 : Fin 2) x y) * blockMatrix (0 : Fin 2) (1 : Fin 2) a b
        * blockMatrix (0 : Fin 2) (1 : Fin 2) x y
      = blockMatrix (0 : Fin 2) (1 : Fin 2) ν 0) :
    star (blockMatrix i j x y) * blockMatrix i j a b * blockMatrix i j x y
      = blockMatrix i j ν 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [blockMatrix_star_eq h01 x y, block_mul h01 (conj x) (-y) a b, block_mul h01 _ _ x y] at h2
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h2
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h2
  simp only [blockMatrix_diag_row_i, blockMatrix_off_row_j h01] at e00 e10
  rw [blockMatrix_star_eq hij x y, block_mul hij (conj x) (-y) a b, block_mul hij _ _ x y]
  rw [← e00, ← e10]

/-- Diagonalize a unit 2x2 block inside SU(2) up to conjugation by an SU(2) element,
    producing a torus block with the same trace. -/
private theorem block_spectral {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℂ)
    (hnorm : a * conj a + b * conj b = 1) :
    ∃ x y ν : ℂ, x * conj x + y * conj y = 1 ∧ ν * conj ν = 1 ∧
      ν + conj ν = a + conj a ∧
      star (blockMatrix i j x y) * blockMatrix i j a b * blockMatrix i j x y
        = blockMatrix i j ν 0 := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hP2u : star (blockMatrix (0 : Fin 2) (1 : Fin 2) a b)
      * blockMatrix (0 : Fin 2) (1 : Fin 2) a b = 1 :=
    blockMatrix_star_mul_self h01 a b hnorm
  obtain ⟨U, w, hUU, hwn, hdiag⟩ := unitary_diagonalizable _ hP2u
  have hUdet : conj (Matrix.det U) * Matrix.det U = 1 := by
    have h1 : Matrix.det (star U) * Matrix.det U = 1 := by
      rw [← Matrix.det_mul, hUU, Matrix.det_one]
    rwa [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h1
  have hd1 : ‖(Matrix.det U : ℂ)‖ = 1 := by
    have h2 : ‖(Matrix.det U : ℂ)‖ * ‖(Matrix.det U : ℂ)‖ = 1 := by
      have h3 : ‖conj (Matrix.det U) * Matrix.det U‖ = ‖(1 : ℂ)‖ :=
        congrArg (fun z : ℂ => ‖z‖) hUdet
      rw [norm_mul, Complex.norm_conj, norm_one] at h3
      exact h3
    have hn : 0 ≤ ‖(Matrix.det U : ℂ)‖ := norm_nonneg _
    rcases sq_eq_one_iff.mp (show ‖(Matrix.det U : ℂ)‖ ^ 2 = 1 by rw [pow_two]; exact h2) with h | h
    · exact h
    · linarith
  have hdU0 : (Matrix.det U : ℂ) ≠ 0 := by
    intro hc
    rw [hc] at hd1
    norm_num at hd1
  obtain ⟨ζ, hζ⟩ := exists_croot 2 (by norm_num) (inv_ne_zero hdU0)
  have hζ1 : ‖ζ‖ = 1 := by
    have h2 : ‖ζ ^ 2‖ = ‖((Matrix.det U : ℂ)⁻¹)‖ := by rw [hζ]
    rw [norm_pow, norm_inv, hd1, inv_one] at h2
    have hn : 0 ≤ ‖ζ‖ := norm_nonneg _
    rcases sq_eq_one_iff.mp h2 with h | h
    · exact h
    · linarith
  have hζmul : conj ζ * ζ = 1 := by
    have hns : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ1]
      norm_num
    have key : ζ * conj ζ = ((Complex.normSq ζ : ℝ) : ℂ) := Complex.mul_conj ζ
    rw [mul_comm, key, hns, Complex.ofReal_one]
  have hζstar : star ζ * ζ = 1 := hζmul
  have hVunit : star (ζ • U) * (ζ • U) = 1 := by
    rw [star_smul, Complex.star_def, Matrix.mul_smul, smul_mul_assoc, smul_smul,
      mul_comm ζ (conj ζ), hζmul, hUU, one_smul]
  have hVdet : Matrix.det (ζ • U) = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hζ, inv_mul_cancel₀ hdU0]
  have hVmem : (ζ • U) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    exact ⟨hVunit, hVdet⟩
  obtain ⟨x, y, hxyn, hVeq⟩ := su2_eq_blockMatrix _ hVmem
  have hVdiag : star (ζ • U) * blockMatrix (0 : Fin 2) (1 : Fin 2) a b * (ζ • U)
      = Matrix.diagonal w := by
    have h1 : star (ζ • U) * blockMatrix (0 : Fin 2) (1 : Fin 2) a b * (ζ • U)
        = (ζ * conj ζ) • (star U * blockMatrix (0 : Fin 2) (1 : Fin 2) a b * U) := by
      rw [star_smul, Complex.star_def, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc,
        smul_smul]
    rw [h1, mul_comm ζ (conj ζ), hζmul, one_smul, hdiag]
  have hBstarB : blockMatrix (0 : Fin 2) (1 : Fin 2) x y
      * star (blockMatrix (0 : Fin 2) (1 : Fin 2) x y) = 1 := by
    rw [blockMatrix_star_eq h01, block_mul h01 x y (conj x) (-y)]
    have e1 : x * conj x - conj y * (-y) = x * conj x + y * conj y := by ring
    have e2 : conj x * (-y) + y * conj x = 0 := by ring
    rw [e1, hxyn, e2, blockMatrix_one_zero h01]
  have hdetB1 : w 0 * w 1 = 1 := by
    have h1 : Matrix.det (star (ζ • U) * blockMatrix (0 : Fin 2) (1 : Fin 2) a b * (ζ • U))
        = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, blockMatrix_det h01, hnorm, mul_one,
        Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hVdet]
      simp
    have h2 : Matrix.det (Matrix.diagonal w) = 1 := by rw [← hVdiag]; exact h1
    rw [Matrix.det_diagonal, Fin.prod_univ_two] at h2
    exact h2
  have hwtrace : w 0 + w 1 = a + conj a := by
    have h2 := congrArg Matrix.trace hVdiag
    rw [hVeq, Matrix.trace_mul_cycle, hBstarB, Matrix.one_mul,
      Matrix.trace_fin_two, blockMatrix_diag_row_i, blockMatrix_diag_row_j h01,
      Matrix.trace_diagonal, Fin.sum_univ_two] at h2
    exact h2.symm
  have hw0 : w 0 * conj (w 0) = 1 := by
    have hns : Complex.normSq (w 0) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hwn 0]
      norm_num
    rw [Complex.mul_conj, hns, Complex.ofReal_one]
  have hw0ne : w 0 ≠ 0 := by
    intro hc
    rw [hc] at hw0
    norm_num at hw0
  have hw1 : w 1 = conj (w 0) := by
    apply mul_left_cancel₀ hw0ne
    rw [hdetB1, hw0]
  have hdiagw : Matrix.diagonal w = blockMatrix (0 : Fin 2) (1 : Fin 2) (w 0) 0 := by
    ext p q
    rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
    · rw [Matrix.diagonal_apply, if_pos rfl, blockMatrix_diag_row_i]
    · rw [Matrix.diagonal_apply, if_neg (by decide), blockMatrix_off_row_i h01, map_zero,
        neg_zero]
    · rw [Matrix.diagonal_apply, if_neg (by decide), blockMatrix_off_row_j h01]
    · rw [Matrix.diagonal_apply, if_pos rfl, blockMatrix_diag_row_j h01, hw1]
  refine ⟨x, y, w 0, hxyn, hw0, ?_, ?_⟩
  · rw [hw1] at hwtrace
    exact hwtrace
  · have h2 : star (blockMatrix (0 : Fin 2) (1 : Fin 2) x y)
        * blockMatrix (0 : Fin 2) (1 : Fin 2) a b * blockMatrix (0 : Fin 2) (1 : Fin 2) x y
      = blockMatrix (0 : Fin 2) (1 : Fin 2) (w 0) 0 := by
      rw [← hVeq, hVdiag, hdiagw]
    exact block_conj_transport hij a b x y (w 0) h2

/-- A unit complex number times its conjugate is `1`. -/
private theorem mul_conj_of_norm (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, h]
    norm_num
  rw [Complex.mul_conj, hns, Complex.ofReal_one]

/-- A unitary matrix's inverse is its star. -/
private theorem inv_eq_star_of_unit {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (h : star M * M = 1) : M⁻¹ = star M := by
  have hdet : conj (Matrix.det M) * Matrix.det M = 1 := by
    have h1 : Matrix.det (star M) * Matrix.det M = 1 := by
      rw [← Matrix.det_mul, h, Matrix.det_one]
    rwa [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h1
  have hd0 : Matrix.det M ≠ 0 := by
    intro hc
    rw [hc] at hdet
    norm_num at hdet
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd0
  have h2 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd0)
  calc M⁻¹ = 1 * M⁻¹ := (one_mul _).symm
    _ = star M * M * M⁻¹ := by rw [h]
    _ = star M * (M * M⁻¹) := mul_assoc _ _ _
    _ = star M := by rw [h2, mul_one]

/-- General corner rotation: conjugation-rescaling of an arbitrary embedded block by the
    diagonal `diag w` produces the angle-family block. -/
private theorem block_corner_gen {N : ℕ} {i j : Fin N} (hij : i ≠ j) (w : Fin N → ℂ)
    (hwn : ∀ k, ‖w k‖ = 1) (c s : ℝ) :
    Matrix.diagonal w * blockMatrix i j (c : ℂ) (s : ℂ)
      * Matrix.diagonal (fun k => conj (w k)) * blockMatrix i j (c : ℂ) (-(s : ℂ))
      = blockMatrix i j ((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) * (w i * conj (w j)))
        ((s : ℂ) * (c : ℂ) * (conj (w i * conj (w j)) - 1)) := by
  ext p q
  have h1 : ∀ r : Fin N, (Matrix.diagonal w * blockMatrix i j (c : ℂ) (s : ℂ)
      * Matrix.diagonal (fun k => conj (w k))) p r
      * blockMatrix i j (c : ℂ) (-(s : ℂ)) r q
      = (w p : ℂ) * blockMatrix i j (c : ℂ) (s : ℂ) p r * conj (w r)
        * blockMatrix i j (c : ℂ) (-(s : ℂ)) r q := by
    intro r
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [h1]
  set ρ : ℂ := w i * conj (w j) with hρdef
  have hρu : ρ * conj ρ = 1 := by
    apply mul_conj_of_norm
    rw [norm_mul, Complex.norm_conj, hwn i, hwn j, mul_one]
  have hwpc : ∀ k : Fin N, (w k : ℂ) * conj (w k) = 1 := fun k => mul_conj_of_norm _ (hwn k)
  have hwjci : (w j : ℂ) * conj (w i) = conj ρ := by
    rw [hρdef, map_mul, Complex.conj_conj, mul_comm]
  have hβii : blockMatrix i j (c : ℂ) (s : ℂ) i i = (c : ℂ) := blockMatrix_diag_row_i _ _
  have hβjj : blockMatrix i j (c : ℂ) (s : ℂ) j j = (c : ℂ) := by
    rw [blockMatrix_diag_row_j hij]; simp
  have hβij : blockMatrix i j (c : ℂ) (s : ℂ) i j = -(s : ℂ) := by
    rw [blockMatrix_off_row_i hij]; simp
  have hβji : blockMatrix i j (c : ℂ) (s : ℂ) j i = (s : ℂ) := blockMatrix_off_row_j hij _ _
  have hβ'ii : blockMatrix i j (c : ℂ) (-(s : ℂ)) i i = (c : ℂ) := blockMatrix_diag_row_i _ _
  have hβ'jj : blockMatrix i j (c : ℂ) (-(s : ℂ)) j j = (c : ℂ) := by
    rw [blockMatrix_diag_row_j hij]; simp
  have hβ'ij : blockMatrix i j (c : ℂ) (-(s : ℂ)) i j = (s : ℂ) := by
    rw [blockMatrix_off_row_i hij]; simp
  have hβ'ji : blockMatrix i j (c : ℂ) (-(s : ℂ)) j i = -(s : ℂ) := blockMatrix_off_row_j hij _ _
  by_cases hpi : p = i
  · rw [hpi]
    by_cases hqj : q = j
    · rw [hqj]
      -- (i, j)
      have hpt : ∀ r : Fin N, (w i : ℂ) * blockMatrix i j (c : ℂ) (s : ℂ) i r * conj (w r)
          * blockMatrix i j (c : ℂ) (-(s : ℂ)) r j
        = (if r = i then (c : ℂ) * (s : ℂ) else 0)
          + (if r = j then -(ρ * (s : ℂ) * (c : ℂ)) else 0) := by
        intro r
        rcases eq_or_ne r i with hr1 | hr1
        · rcases eq_or_ne r j with hr2 | hr2
          · exact absurd (hr1.symm.trans hr2) hij
          · rw [hr1, if_pos rfl, if_neg hij, hβii, mul_right_comm (w i : ℂ) _ (conj (w i)),
              hwpc i, one_mul, hβ'ij, add_zero]
        · rcases eq_or_ne r j with hr2 | hr2
          · rw [if_neg hr1, if_pos hr2, hr2, hβij, hβ'jj, zero_add, hρdef]; ring
          · rw [if_neg hr1, if_neg hr2, blockMatrix_row_i_zero (c : ℂ) (s : ℂ) hr1 hr2]; simp
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [blockMatrix_off_row_i hij]
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · by_cases hqi : q = i
      · rw [hqi]
        -- (i, i)
        have hpt : ∀ r : Fin N, (w i : ℂ) * blockMatrix i j (c : ℂ) (s : ℂ) i r * conj (w r)
            * blockMatrix i j (c : ℂ) (-(s : ℂ)) r i
          = (if r = i then (c : ℂ) * (c : ℂ) else 0)
            + (if r = j then ρ * (s : ℂ) * (s : ℂ) else 0) := by
          intro r
          rcases eq_or_ne r i with hr1 | hr1
          · rcases eq_or_ne r j with hr2 | hr2
            · exact absurd (hr1.symm.trans hr2) hij
            · rw [hr1, if_pos rfl, if_neg hij, hβii, mul_right_comm (w i : ℂ) _ (conj (w i)),
                hwpc i, one_mul, hβ'ii, add_zero]
          · rcases eq_or_ne r j with hr2 | hr2
            · rw [if_neg hr1, if_pos hr2, hr2, hβij, hβ'ji, zero_add, hρdef]; ring
            · rw [if_neg hr1, if_neg hr2, blockMatrix_row_i_zero (c : ℂ) (s : ℂ) hr1 hr2]; simp
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [blockMatrix_diag_row_i]
        ring
      · -- (i, q), q outside {i, j}
        rw [blockMatrix_row_i_zero _ _ hqi hqj]
        refine Finset.sum_eq_zero (fun r => ?_)
        rcases eq_or_ne r i with hr1 | hr1
        · rw [hr1, blockMatrix_row_i_zero (c : ℂ) (-(s : ℂ)) hqi hqj]; simp
        · rcases eq_or_ne r j with hr2 | hr2
          · rw [hr2, blockMatrix_row_j_zero hij (c : ℂ) (-(s : ℂ)) hqi hqj]; simp
          · rw [blockMatrix_row_i_zero (c : ℂ) (s : ℂ) hr1 hr2]; simp
  · by_cases hpj : p = j
    · rw [hpj]
      by_cases hqi : q = i
      · rw [hqi]
        -- (j, i)
        have hpt : ∀ r : Fin N, (w j : ℂ) * blockMatrix i j (c : ℂ) (s : ℂ) j r * conj (w r)
            * blockMatrix i j (c : ℂ) (-(s : ℂ)) r i
          = (if r = i then conj ρ * (s : ℂ) * (c : ℂ) else 0)
            + (if r = j then -((c : ℂ) * (s : ℂ)) else 0) := by
          intro r
          rcases eq_or_ne r i with hr1 | hr1
          · rcases eq_or_ne r j with hr2 | hr2
            · exact absurd (hr1.symm.trans hr2) hij
            · rw [hr1, if_pos rfl, if_neg hij, hβji, mul_right_comm (w j : ℂ) _ (conj (w i)),
                hwjci, hβ'ii, add_zero]
          · rcases eq_or_ne r j with hr2 | hr2
            · rw [if_neg hr1, if_pos hr2, hr2, hβjj, mul_right_comm (w j : ℂ) (c : ℂ) (conj (w j)),
                hwpc j, one_mul, hβ'ji, zero_add]; ring
            · rw [if_neg hr1, if_neg hr2, blockMatrix_row_j_zero hij (c : ℂ) (s : ℂ) hr1 hr2]; simp
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [blockMatrix_off_row_j hij]
        ring
      · by_cases hqj : q = j
        · rw [hqj]
          -- (j, j)
          have hpt : ∀ r : Fin N, (w j : ℂ) * blockMatrix i j (c : ℂ) (s : ℂ) j r * conj (w r)
              * blockMatrix i j (c : ℂ) (-(s : ℂ)) r j
            = (if r = i then conj ρ * (s : ℂ) * (s : ℂ) else 0)
              + (if r = j then (c : ℂ) * (c : ℂ) else 0) := by
            intro r
            rcases eq_or_ne r i with hr1 | hr1
            · rcases eq_or_ne r j with hr2 | hr2
              · exact absurd (hr1.symm.trans hr2) hij
              · rw [hr1, if_pos rfl, if_neg hij, hβji, mul_right_comm (w j : ℂ) _ (conj (w i)),
                  hwjci, hβ'ij, add_zero]
            · rcases eq_or_ne r j with hr2 | hr2
              · rw [if_neg hr1, if_pos hr2, hr2, hβjj, mul_right_comm (w j : ℂ) (c : ℂ) (conj (w j)),
                  hwpc j, one_mul, hβ'jj, zero_add]
              · rw [if_neg hr1, if_neg hr2, blockMatrix_row_j_zero hij (c : ℂ) (s : ℂ) hr1 hr2]; simp
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [blockMatrix_diag_row_j hij]
          simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
        · -- (j, q), q outside {i, j}
          rw [blockMatrix_row_j_zero hij _ _ hqi hqj]
          refine Finset.sum_eq_zero (fun r => ?_)
          rcases eq_or_ne r i with hr1 | hr1
          · rw [hr1, blockMatrix_row_i_zero (c : ℂ) (-(s : ℂ)) hqi hqj]; simp
          · rcases eq_or_ne r j with hr2 | hr2
            · rw [hr2, blockMatrix_row_j_zero hij (c : ℂ) (-(s : ℂ)) hqi hqj]; simp
            · rw [blockMatrix_row_j_zero hij (c : ℂ) (s : ℂ) hr1 hr2]; simp
    · -- p outside {i, j}
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · rw [blockMatrix_apply_row_out (c : ℂ) (s : ℂ) hpi hpj, if_pos rfl, mul_one, hwpc p,
          one_mul, blockMatrix_apply_row_out (c : ℂ) (-(s : ℂ)) hpi hpj,
          blockMatrix_apply_row_out _ _ hpi hpj]
      · intro r _ hrp
        rw [blockMatrix_apply_row_out (c : ℂ) (s : ℂ) hpi hpj, if_neg (fun h => hrp h.symm)]
        simp

/-! ### Chunk 6k part 3: normal subgroups of SU(N) -/


end Chunk6kPart3Helpers

section Chunk6kPart3Main
set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem norm_one_of_mul_conj {z : ℂ} (h : z * conj z = 1) : ‖z‖ = 1 := by
  have h2 : Complex.normSq z = 1 := by
    have h1 : ((Complex.normSq z : ℝ) : ℂ) = (1:ℂ) := by rw [← Complex.mul_conj]; exact h
    exact Complex.ofReal_injective h1
  have h4 : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact h2
  rcases sq_eq_one_iff.mp h4 with h' | h'
  · exact h'
  · linarith [norm_nonneg z]

private theorem re_sq_im_sq {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  have h1 : z * conj z = (1:ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]
  have h2 : (z * conj z).re = z.re * z.re + z.im * z.im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [h1, Complex.one_re] at h2
  exact h2.symm

private theorem re_eq_unit_eq_or_conj {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h : z₁.re = z₂.re) : z₁ = z₂ ∨ z₁ = conj z₂ := by
  have e1 := re_sq_im_sq h₁
  have e2 := re_sq_im_sq h₂
  rw [h] at e1
  have him2 : z₁.im * z₁.im = z₂.im * z₂.im := by linarith
  rcases eq_or_eq_neg_of_sq_eq_sq z₁.im z₂.im
      (by rw [pow_two, pow_two]; exact him2) with him | him
  · exact Or.inl (Complex.ext h him)
  · exact Or.inr (Complex.ext h (by rw [him, Complex.conj_im]))

private theorem unit_exp_cases {θ : ℝ} {z : ℂ} (hzre : z.re = Real.cos θ)
    (hzu : z * conj z = 1) : z = Complex.exp (Complex.I * θ) ∨ z = Complex.exp (-(Complex.I * θ)) := by
  have h1 : Complex.exp (Complex.I * θ)
      = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show (Complex.I:ℂ) * θ = θ * Complex.I from by ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (-(Complex.I * θ))
      = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show -(Complex.I * θ) = (-(θ:ℂ)) * Complex.I from by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hre1 : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
    rw [h1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_sub, neg_zero, add_zero]
  have him1 : (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
    rw [h1]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, zero_add, add_zero]
  have hre2 : (Complex.exp (-(Complex.I * θ))).re = Real.cos θ := by
    rw [h2]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_sub, neg_zero, sub_zero]
  have him2 : (Complex.exp (-(Complex.I * θ))).im = -Real.sin θ := by
    rw [h2]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, zero_sub, neg_zero, add_zero]
  have hee : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsum : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) = z + conj z := by
    apply Complex.ext
    · rw [Complex.add_re, hre1, hre2, Complex.add_re, Complex.conj_re, hzre]
    · rw [Complex.add_im, him1, him2, Complex.add_im, Complex.conj_im]
      ring
  have hkey : (z - Complex.exp (Complex.I * θ)) * (z - Complex.exp (-(Complex.I * θ))) = 0 := by
    have expand : (z - Complex.exp (Complex.I * θ)) * (z - Complex.exp (-(Complex.I * θ)))
        = z * z - z * (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)))
          + Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) := by ring
    rw [expand, hsum, mul_add, hee, hzu]
    ring
  rcases mul_eq_zero.mp hkey with hc | hc
  · exact Or.inl (eq_of_sub_eq_zero hc)
  · exact Or.inr (eq_of_sub_eq_zero hc)

set_option maxHeartbeats 1000000 in
theorem sun_normal_subgroups_central (N : ℕ) (hN : 2 ≤ N) :
    ∀ (M : Subgroup (SUN N)), M.Normal →
      M = ⊤ ∨ (M ≤ Subgroup.center (SUN N) ∧ Finite M) := by
  intro M hMn
  have hnN : 0 < N := by omega
  by_cases hcent : ∀ g ∈ M, g ∈ Subgroup.center (SUN N)
  · refine Or.inr ⟨fun g hg => hcent g hg, ?_⟩
    haveI hfin : Finite (Subgroup.center (SUN N)) := sun_finite_center hN
    have hinj : Function.Injective
        (fun g : M => (⟨(g : SUN N), hcent g g.2⟩ : Subgroup.center (SUN N))) := by
      intro a b h
      refine Subtype.ext ?_
      show (⟨(a : SUN N), hcent a a.2⟩ : Subgroup.center (SUN N)).val
          = (⟨(b : SUN N), hcent b b.2⟩ : Subgroup.center (SUN N)).val
      exact congrArg Subtype.val h
    exact Finite.of_injective _ hinj
  · push_neg at hcent
    obtain ⟨g, hgM, hgnc⟩ := hcent
    rw [Subgroup.mem_center_iff] at hgnc
    push_neg at hgnc
    obtain ⟨k, hkg⟩ := hgnc
    have hg1 : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        ((g : Matrix (Fin N) (Fin N) ℂ)).det = 1 :=
      Matrix.mem_specialUnitaryGroup_iff.1 g.2
    have hgu : star (g : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 hg1.1
    obtain ⟨U, w, hUU, hwn, hdiag⟩ := unitary_diagonalizable _ hgu
    have r₀ : Fin N := ⟨0, hnN⟩
    by_cases hwconst : ∀ r, w r = w r₀
    · -- g is central: contradiction
      exfalso
      apply hkg
      have hgd0 : Matrix.diagonal w = (w r₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext p q
        by_cases hpq : p = q
        · simp [hpq, Matrix.diagonal_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul,
            hwconst q]
        · simp [Matrix.diagonal_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul, hpq]
      have hgd : (g : Matrix (Fin N) (Fin N) ℂ) = (w r₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        have h1 : U * (star U * (g : Matrix (Fin N) (Fin N) ℂ) * U) * star U
            = (w r₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          rw [hdiag, hgd0, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc,
            star_mul_self_of_star hUU]
        calc (g : Matrix (Fin N) (Fin N) ℂ)
            = (U * star U) * (g : Matrix (Fin N) (Fin N) ℂ) * (U * star U) := by
              rw [star_mul_self_of_star hUU, one_mul, mul_one]
          _ = U * (star U * (g : Matrix (Fin N) (Fin N) ℂ) * U) * star U := by
              simp only [Matrix.mul_assoc]
          _ = (w r₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := h1
      have hcomm : (k : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)
          = (g : Matrix (Fin N) (Fin N) ℂ) * (k : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hgd, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul]
      exact Subtype.ext hcomm
    · -- some eigenvalue differs: build the torus
      push_neg at hwconst
      obtain ⟨i, hwij⟩ := hwconst
      have hij : i ≠ r₀ := fun h => hwij (by rw [h])
      set ρ : ℂ := w i * conj (w r₀) with hρdef
      have hρne : ρ ≠ 1 := by
        intro h1
        rw [hρdef] at h1
        apply hwij
        have h2 : (w i * conj (w r₀)) * w r₀ = (1:ℂ) * w r₀ := by rw [h1]
        rw [mul_assoc, mul_comm (conj (w r₀)) (w r₀), mul_conj_of_norm (w r₀) (hwn r₀),
          mul_one, one_mul] at h2
        exact h2
      have hρu : ρ * conj ρ = 1 := by
        apply mul_conj_of_norm
        rw [hρdef, norm_mul, Complex.norm_conj, hwn i, hwn r₀, mul_one]
      have hρn : ‖ρ‖ = 1 := norm_one_of_mul_conj hρu
      have hρsq : ρ.re * ρ.re + ρ.im * ρ.im = 1 := re_sq_im_sq hρn
      have hρle1 : ρ.re ≤ 1 := by nlinarith [sq_nonneg (ρ.re - 1)]
      have hρge : -1 ≤ ρ.re := by nlinarith [sq_nonneg (ρ.re + 1)]
      have hρlt1 : ρ.re < 1 := by
        rcases lt_or_eq_of_le hρle1 with hlt | heq
        · exact hlt
        · exfalso
          rcases re_eq_unit_eq_or_conj hρn norm_one (by rw [heq, Complex.one_re]) with h1 | h1
          · exact hρne h1
          · exact hρne (by rw [h1, map_one (starRingEnd ℂ)])
      -- determinant-phase adjust U into SU(N)
      have hUdet : conj (Matrix.det U) * Matrix.det U = 1 := by
        have h1 : Matrix.det (star U) * Matrix.det U = 1 := by
          rw [← Matrix.det_mul, hUU, Matrix.det_one]
        rwa [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h1
      have hd1 : ‖(Matrix.det U : ℂ)‖ = 1 := by
        have h2 : ‖(Matrix.det U : ℂ)‖ * ‖(Matrix.det U : ℂ)‖ = 1 := by
          have h3 : ‖conj (Matrix.det U) * Matrix.det U‖ = ‖(1 : ℂ)‖ :=
            congrArg (fun z : ℂ => ‖z‖) hUdet
          rw [norm_mul, Complex.norm_conj, norm_one] at h3
          exact h3
        rcases sq_eq_one_iff.mp (show ‖(Matrix.det U : ℂ)‖ ^ 2 = 1 by rw [pow_two]; exact h2) with h | h
        · exact h
        · linarith [norm_nonneg (Matrix.det U : ℂ)]
      have hdU0 : (Matrix.det U : ℂ) ≠ 0 := by
        intro hc
        rw [hc] at hd1
        norm_num at hd1
      obtain ⟨ζ, hζ⟩ := exists_croot N hnN (inv_ne_zero hdU0)
      have hζ1 : ‖ζ‖ = 1 := by
        have h2 : ‖ζ‖ ^ N = 1 := by
          have h3 : ‖ζ ^ N‖ = ‖((Matrix.det U : ℂ))⁻¹‖ := by rw [hζ]
          rwa [norm_pow, norm_inv, hd1, inv_one] at h3
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd h2 (by have := pow_lt_one₀ (norm_nonneg ζ) hlt (ne_of_gt hnN); linarith)
        · exact absurd h2 (by have := one_lt_pow₀ hgt (by omega : N ≠ 0); linarith)
      have hζmul : ζ * conj ζ = 1 := mul_conj_of_norm ζ hζ1
      have hζmul' : conj ζ * ζ = 1 := by rw [mul_comm]; exact hζmul
      have hVunit : star (ζ • U) * (ζ • U) = 1 := by
        rw [star_smul, Complex.star_def, smul_mul_assoc, Matrix.mul_smul, smul_smul,
          hζmul', one_smul, hUU]
      have hVdet : Matrix.det (ζ • U) = 1 := by
        rw [Matrix.det_smul, Fintype.card_fin, hζ, inv_mul_cancel₀ hdU0]
      have hstarVmem : star (ζ • U) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
        refine ⟨?_, ?_⟩
        · rw [star_star]
          exact star_mul_self_of_star hVunit
        · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hVdet]
          simp
      -- conjugate g into the diagonal torus
      have hDmem' : ((⟨star (ζ • U), hstarVmem⟩ : SUN N) * g *
          (⟨star (ζ • U), hstarVmem⟩ : SUN N)⁻¹) ∈ M :=
        hMn.conj_mem g hgM (⟨star (ζ • U), hstarVmem⟩ : SUN N)
      obtain ⟨D, hDinM, hDval⟩ : ∃ D : SUN N, D ∈ M ∧
          (D : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal w :=
        ⟨_, hDmem', by
          show (star (ζ • U)) * (g : Matrix (Fin N) (Fin N) ℂ) * star (star (ζ • U)) = _
          rw [star_star, star_smul, Complex.star_def, smul_mul_assoc, smul_mul_assoc,
            Matrix.mul_smul, smul_smul, hζmul', one_smul, hdiag]⟩
      have hDinvval : D⁻¹.val = Matrix.diagonal (fun k => conj (w k)) := by
        show star D.val = _
        rw [hDval, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        refine congrArg Matrix.diagonal ?_
        funext k
        simp only [Pi.star_apply, Complex.star_def]
      -- angle family: D * β(c,s) * D⁻¹ * β(c,s)⁻¹ lands in blockMatrix i r₀ (c² + s² ρ) (sc(conj ρ - 1))
      have hFmem : ∀ (c s : ℝ), c * c + s * s = 1 → ∃ F : SUN N, F ∈ M ∧
          (F : Matrix (Fin N) (Fin N) ℂ) = blockMatrix i r₀
            ((c:ℂ) * (c:ℂ) + (s:ℂ) * (s:ℂ) * ρ) ((s:ℂ) * (c:ℂ) * (conj ρ - 1)) := by
        intro c s hcs
        have hcsC : ((c:ℂ)) * conj ((c:ℂ)) + ((s:ℂ)) * conj ((s:ℂ)) = 1 := by
          have e1 : ((c:ℂ)) * conj ((c:ℂ)) + ((s:ℂ)) * conj ((s:ℂ))
              = ((c * c + s * s : ℝ) : ℂ) := by
            rw [Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
              ← Complex.ofReal_mul, ← Complex.ofReal_add]
          rw [e1, hcs, Complex.ofReal_one]
        have hBcs : blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
          blockMatrix_mem hij _ _ hcsC
        refine ⟨D * ((⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N) * D⁻¹ *
            (⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N)⁻¹),
          Subgroup.mul_mem M hDinM (hMn.conj_mem D⁻¹ (Subgroup.inv_mem M hDinM)
            (⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N)),
          ?_⟩
        show D.val * ((⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N).val * D⁻¹.val *
            (⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N)⁻¹.val) = _
        have hβinv : (⟨blockMatrix i r₀ ((c:ℂ)) ((s:ℂ)), hBcs⟩ : SUN N)⁻¹.val
            = blockMatrix i r₀ ((c:ℂ)) (-(s:ℂ)) := by
          show star (blockMatrix i r₀ ((c:ℂ)) ((s:ℂ))) = _
          rw [blockMatrix_star_eq hij, Complex.conj_ofReal]
        rw [hDval, hDinvval, hβinv, hρdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact block_corner_gen hij w hwn c s
      -- every unit torus block at the pair (i, r₀) lies in M
      have htorus : ∀ ν₀ : ℂ, (hν₀u : ν₀ * conj ν₀ = 1) →
          (⟨blockMatrix i r₀ ν₀ 0, blockMatrix_mem hij ν₀ 0 (by rw [hν₀u]; simp)⟩ : SUN N) ∈ M := by
        intro ν₀ hν₀u
        have hν₀n : ‖ν₀‖ = 1 := norm_one_of_mul_conj hν₀u
        have hν₀sq : ν₀.re * ν₀.re + ν₀.im * ν₀.im = 1 := re_sq_im_sq hν₀n
        have hν₀le : ν₀.re ≤ 1 := by nlinarith [sq_nonneg (ν₀.re - 1)]
        have hν₀ge : -1 ≤ ν₀.re := by nlinarith [sq_nonneg (ν₀.re + 1)]
        by_cases hν₀re : ν₀.re = 1
        · -- ν₀ = 1
          rcases re_eq_unit_eq_or_conj hν₀n norm_one (by rw [hν₀re, Complex.one_re]) with h1 | h1
          · have hν₁ : ν₀ = 1 := h1
            have hme : (⟨blockMatrix i r₀ ν₀ 0,
                blockMatrix_mem hij ν₀ 0 (by rw [hν₀u]; simp)⟩ : SUN N) = 1 := by
              apply Subtype.ext
              show blockMatrix i r₀ ν₀ 0 = (1 : SUN N).val
              rw [hν₁, blockMatrix_one_zero hij, Submonoid.coe_one]
            rw [hme]
            exact Subgroup.one_mem M
          · have hν₁ : ν₀ = 1 := by rw [h1, map_one (starRingEnd ℂ)]
            have hme : (⟨blockMatrix i r₀ ν₀ 0,
                blockMatrix_mem hij ν₀ 0 (by rw [hν₀u]; simp)⟩ : SUN N) = 1 := by
              apply Subtype.ext
              show blockMatrix i r₀ ν₀ 0 = (1 : SUN N).val
              rw [hν₁, blockMatrix_one_zero hij, Submonoid.coe_one]
            rw [hme]
            exact Subgroup.one_mem M
        · -- the angle engine
          have hν₀lt : ν₀.re < 1 := by
            rcases lt_or_eq_of_le hν₀le with hlt | heq
            · exact hlt
            · exact absurd heq hν₀re
          set δ₀ : ℝ := Real.arccos ρ.re with hδ₀def
          have hδ₀pos : 0 < δ₀ := Real.arccos_pos.mpr hρlt1
          have hδ₀pi : δ₀ ≤ Real.pi := Real.arccos_le_pi ρ.re
          have hcosδ₀ : Real.cos δ₀ = ρ.re := Real.cos_arccos hρge hρle1
          set δt : ℝ := Real.arccos ν₀.re with hδtdef
          have hδtpos : 0 < δt := Real.arccos_pos.mpr hν₀lt
          have hδtpi : δt ≤ Real.pi := Real.arccos_le_pi ν₀.re
          set k : ℕ := Nat.ceil (δt / δ₀) with hkdef
          have hk1 : 1 ≤ k := by
            by_contra hc
            have hk0 : k = 0 := by omega
            have hz : δt / δ₀ ≤ 0 :=
              Nat.ceil_eq_zero.mp (by rw [← hkdef, hk0])
            have hpos : (0:ℝ) < δt / δ₀ := div_pos hδtpos hδ₀pos
            linarith
          have hkrat : (δt / δ₀ : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
          have hkd0 : δt ≤ (k:ℝ) * δ₀ := (div_le_iff₀ hδ₀pos).mp hkrat
          have hk0 : (k:ℝ) ≠ 0 := by
            intro hc
            have hkc : (k : ℕ) = 0 := by exact_mod_cast hc
            omega
          set δ : ℝ := δt / (k : ℝ) with hδdef
          have hδpos : 0 < δ := by
            rw [hδdef]
            exact div_pos hδtpos (by exact_mod_cast hk1)
          have hδle : δ ≤ δ₀ := by
            rw [hδdef, div_le_iff₀ (by exact_mod_cast hk1), mul_comm]
            exact hkd0
          have hkt : (k:ℝ) * δ = δt := by rw [hδdef]; field_simp
          have hcosge : ρ.re ≤ Real.cos δ := by
            rw [← hcosδ₀]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδpos) hδ₀pi hδle
          set u : ℝ := (1 - Real.cos δ) / (1 - ρ.re) with hudef
          have huden : (1 - ρ.re) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρlt1)
          have hunn : 0 ≤ u := by
            apply div_nonneg
            · linarith [Real.cos_le_one δ]
            · linarith
          have hun1 : u ≤ 1 := by
            rw [hudef, div_le_one (by linarith : (0:ℝ) < 1 - ρ.re)]
            linarith [hcosge, Real.cos_le_one δ]
          have hunum : u * (1 - ρ.re) = 1 - Real.cos δ := by rw [hudef]; field_simp
          have hc0sq : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u :=
            Real.mul_self_sqrt (by linarith)
          have hs0sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hunn
          have hsum1 : Real.sqrt (1 - u) * Real.sqrt (1 - u) + Real.sqrt u * Real.sqrt u = 1 := by
            rw [hc0sq, hs0sq]; linarith
          obtain ⟨F, hFinM, hFval⟩ := hFmem _ _ hsum1
          set a : ℂ := ((√(1-u) : ℝ):ℂ) * ((√(1-u) : ℝ):ℂ)
              + ((√u : ℝ):ℂ) * ((√u : ℝ):ℂ) * ρ with hadef
          set b : ℂ := ((√u : ℝ):ℂ) * ((√(1-u) : ℝ):ℂ) * (conj ρ - 1) with hbdef
          have hFdet : (F : Matrix (Fin N) (Fin N) ℂ).det = 1 :=
            (Matrix.mem_specialUnitaryGroup_iff.1 F.2).2
          have hnorm : a * conj a + b * conj b = 1 := by
            rw [hFval] at hFdet
            rwa [blockMatrix_det hij] at hFdet
          obtain ⟨x, y, ν, hxyn, hνu, hνsum, hbs⟩ := block_spectral hij a b hnorm
          have hνn : ‖ν‖ = 1 := norm_one_of_mul_conj hνu
          have hBsb : blockMatrix i r₀ x y * star (blockMatrix i r₀ x y) = 1 := by
            rw [blockMatrix_star_eq hij, block_mul hij x y (conj x) (-y)]
            have e1 : x * conj x - conj y * (-y) = x * conj x + y * conj y := by ring
            have e2 : conj x * (-y) + y * conj x = 0 := by ring
            rw [e1, hxyn, e2, blockMatrix_one_zero hij]
          have hνrea : ν.re = a.re := by
            have h := congrArg Complex.re hνsum
            simp only [Complex.add_re, Complex.conj_re] at h
            linarith
          have hsqre : a.re = Real.sqrt (1 - u) * Real.sqrt (1 - u)
              + Real.sqrt u * Real.sqrt u * ρ.re := by
            rw [hadef]
            simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im]
            ring
          have hνrecos : ν.re = Real.cos δ := by
            rw [hνrea, hsqre, hc0sq, hs0sq]
            have e2 : (1:ℝ) - u + u * ρ.re = 1 - (u * (1 - ρ.re)) := by ring
            rw [e2, hunum]
            ring
          have hrek : (ν ^ k).re = ν₀.re := by
            rcases unit_exp_cases hνrecos hνu with hνe | hνe
            · have hνkexp : ν ^ k = Complex.exp (Complex.I * δt) := by
                rw [hνe, cexp_pow_nat]
                have hmul : (k:ℝ) * (Complex.I * δ) = Complex.I * δt := by
                  rw [← hkt]; push_cast; ring
                rw [hmul]
              rw [hνkexp]
              have h1 : Complex.exp (Complex.I * δt)
                  = ((Real.cos δt : ℝ) : ℂ) + ((Real.sin δt : ℝ) : ℂ) * Complex.I := by
                rw [show (Complex.I:ℂ) * δt = δt * Complex.I from by ring, Complex.exp_mul_I,
                  Complex.ofReal_cos, Complex.ofReal_sin]
              rw [h1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              simp only [zero_mul, mul_zero, zero_sub, neg_zero, add_zero]
              rw [hδtdef, Real.cos_arccos hν₀ge hν₀le]
            · have hνkexp : ν ^ k = Complex.exp (-(Complex.I * δt)) := by
                rw [hνe, cexp_pow_nat]
                have hmul : (k:ℝ) * (-(Complex.I * δ)) = -(Complex.I * δt) := by
                  rw [← hkt]; push_cast; ring
                rw [hmul]
              rw [hνkexp]
              have h1 : Complex.exp (-(Complex.I * δt))
                  = ((Real.cos δt : ℝ) : ℂ) - ((Real.sin δt : ℝ) : ℂ) * Complex.I := by
                rw [show -(Complex.I * δt) = (-(δt:ℂ)) * Complex.I from by ring,
                  Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
                  Complex.ofReal_cos, Complex.ofReal_sin]
                ring
              rw [h1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              simp only [zero_mul, mul_zero, zero_sub, neg_zero, sub_zero]
              rw [hδtdef, Real.cos_arccos hν₀ge hν₀le]
          have hνkn : ‖ν ^ k‖ = 1 := by
            rw [norm_pow, hνn, one_pow]
          rcases re_eq_unit_eq_or_conj hνkn hν₀n hrek with hνkν | hνkν
          · -- ν ^ k = ν₀
            have hβν : blockMatrix i r₀ ν 0 ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
              blockMatrix_mem hij ν 0 (by rw [hνu]; simp)
            have hT : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ∈ M := by
              have hCxy : star (blockMatrix i r₀ x y) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
                rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
                refine ⟨?_, ?_⟩
                · rw [star_star]; exact hBsb
                · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
                    blockMatrix_det hij, hxyn]
                  simp
              have hconj := hMn.conj_mem F hFinM (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)
              have hTval : ((⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N) * F *
                  (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)⁻¹ : SUN N).val
                  = blockMatrix i r₀ ν 0 := by
                show star (blockMatrix i r₀ x y) * (F : Matrix (Fin N) (Fin N) ℂ) *
                  star (star (blockMatrix i r₀ x y)) = _
                rw [star_star, hFval, hbs]
              have h3 : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) =
                  ((⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N) * F *
                  (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)⁻¹ : SUN N) :=
                Subtype.ext (by show blockMatrix i r₀ ν 0 = _; exact hTval.symm)
              rw [h3]; exact hconj
            have hTpow : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k ∈ M :=
              Subgroup.pow_mem M hT k
            have hTpowval : ((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k : SUN N).val
                = blockMatrix i r₀ ν₀ 0 := by
              rw [SubmonoidClass.coe_pow, block_pow_torus hij ν k, hνkν]
            have h3 : (⟨blockMatrix i r₀ ν₀ 0,
                blockMatrix_mem hij ν₀ 0 (by rw [hν₀u]; simp)⟩ : SUN N) =
                ((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k : SUN N) :=
              Subtype.ext (by show blockMatrix i r₀ ν₀ 0 = _; exact hTpowval.symm)
            rw [h3]; exact hTpow
          · -- ν ^ k = conj ν₀
            have hβν : blockMatrix i r₀ ν 0 ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
              blockMatrix_mem hij ν 0 (by rw [hνu]; simp)
            have hT : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ∈ M := by
              have hCxy : star (blockMatrix i r₀ x y) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
                rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
                refine ⟨?_, ?_⟩
                · rw [star_star]; exact hBsb
                · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
                    blockMatrix_det hij, hxyn]
                  simp
              have hconj := hMn.conj_mem F hFinM (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)
              have hTval : ((⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N) * F *
                  (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)⁻¹ : SUN N).val
                  = blockMatrix i r₀ ν 0 := by
                show star (blockMatrix i r₀ x y) * (F : Matrix (Fin N) (Fin N) ℂ) *
                  star (star (blockMatrix i r₀ x y)) = _
                rw [star_star, hFval, hbs]
              have h3 : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) =
                  ((⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N) * F *
                  (⟨star (blockMatrix i r₀ x y), hCxy⟩ : SUN N)⁻¹ : SUN N) :=
                Subtype.ext (by show blockMatrix i r₀ ν 0 = _; exact hTval.symm)
              rw [h3]; exact hconj
            have hTpow : (⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k ∈ M :=
              Subgroup.pow_mem M hT k
            have hTpinv : ((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k)⁻¹ ∈ M :=
              Subgroup.inv_mem M hTpow
            have hTpinvval : (((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k)⁻¹ : SUN N).val
                = blockMatrix i r₀ ν₀ 0 := by
              show star (((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k : SUN N).val) = _
              rw [SubmonoidClass.coe_pow, block_pow_torus hij ν k, hνkν, blockMatrix_star_eq hij]
              simp
            have h3 : (⟨blockMatrix i r₀ ν₀ 0,
                blockMatrix_mem hij ν₀ 0 (by rw [hν₀u]; simp)⟩ : SUN N) =
                (((⟨blockMatrix i r₀ ν 0, hβν⟩ : SUN N) ^ k)⁻¹ : SUN N) :=
              Subtype.ext (by show blockMatrix i r₀ ν₀ 0 = _; exact hTpinvval.symm)
            rw [h3]; exact hTpinv
      -- relabeling: unit torus blocks at every pair lie in M
      have hBsun : ∀ (p q : Fin N) (hpq : p ≠ q) (μ : ℂ), μ * conj μ = 1 →
          blockMatrix p q μ 0 ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
        intro p q hpq μ hμ
        refine blockMatrix_mem hpq μ 0 ?_
        rw [hμ]; simp
      have hconjM : ∀ (p q : Fin N) (hpq : p ≠ q) (μ : ℂ) (hμ : μ * conj μ = 1)
          (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : Z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
          (_ : (⟨Z, hZ⟩ : SUN N) ∈ M)
          (C : Matrix (Fin N) (Fin N) ℂ) (hC : C ∈ Matrix.specialUnitaryGroup (Fin N) ℂ),
          blockMatrix p q μ 0 = C * Z * star C →
          (⟨blockMatrix p q μ 0, hBsun p q hpq μ hμ⟩ : SUN N) ∈ M := by
        intro p q hpq μ hμ Z hZ hZM C hC hid
        have h1 := hMn.conj_mem (⟨Z, hZ⟩ : SUN N) hZM (⟨C, hC⟩ : SUN N)
        have h2 : ((⟨C, hC⟩ : SUN N) * (⟨Z, hZ⟩ : SUN N) *
            (⟨C, hC⟩ : SUN N)⁻¹ : SUN N).val = blockMatrix p q μ 0 := by
          show C * Z * star C = _
          rw [hid]
        have h3 : (⟨blockMatrix p q μ 0, hBsun p q hpq μ hμ⟩ : SUN N) =
            ((⟨C, hC⟩ : SUN N) * (⟨Z, hZ⟩ : SUN N) * (⟨C, hC⟩ : SUN N)⁻¹ : SUN N) :=
          Subtype.ext (by show blockMatrix p q μ 0 = _; exact h2.symm)
        rw [h3]
        exact h1
      have hunitconj : ∀ μ : ℂ, μ * conj μ = 1 → conj μ * conj (conj μ) = 1 := by
        intro μ hμ
        rw [Complex.conj_conj, mul_comm]; exact hμ
      have htorusAll : ∀ (p q : Fin N) (hpq : p ≠ q) (μ : ℂ) (hμ : μ * conj μ = 1),
          (⟨blockMatrix p q μ 0, hBsun p q hpq μ hμ⟩ : SUN N) ∈ M := by
        intro p q hpq μ hμ
        by_cases hpi : p = i
        · have hpi' : i = p := hpi.symm
          subst hpi'
          by_cases hqj : q = r₀
          · have hqj1 : r₀ = q := hqj.symm
            subst hqj1
            exact htorus μ hμ
          · have hjq : r₀ ≠ q := fun h => hqj h.symm
            exact hconjM i q hpq μ hμ (blockMatrix i r₀ μ 0) (hBsun i r₀ hij μ hμ)
              (htorus μ hμ)
              (blockMatrix r₀ q 0 1) (blockMatrix_mem hjq (0:ℂ) (1:ℂ) (by simp))
              (block_conj_relabel1 hij hjq hpq μ 0).symm
        · by_cases hqi : q = i
          · have hqi' : i = q := hqi.symm
            subst hqi'
            by_cases hpj : p = r₀
            · have hpj1 : r₀ = p := hpj.symm
              subst hpj1
              have hv : blockMatrix r₀ i μ 0 = blockMatrix i r₀ (conj μ) 0 := by
                rw [blockMatrix_swap_pair hij μ 0]; simp
              have hmeq : (⟨blockMatrix r₀ i μ 0, hBsun r₀ i hpq μ hμ⟩ : SUN N)
                  = (⟨blockMatrix i r₀ (conj μ) 0,
                      hBsun i r₀ hij (conj μ) (hunitconj μ hμ)⟩ : SUN N) :=
                Subtype.ext hv
              rw [hmeq]
              exact htorus (conj μ) (hunitconj μ hμ)
            · have hjp : r₀ ≠ p := fun h => hpj h.symm
              have hv : blockMatrix p i μ 0 = blockMatrix i p (conj μ) 0 := by
                rw [blockMatrix_swap_pair (Ne.symm hpq) μ 0]; simp
              have hmeq : (⟨blockMatrix p i μ 0, hBsun p i hpq μ hμ⟩ : SUN N)
                  = (⟨blockMatrix i p (conj μ) 0,
                      hBsun i p (Ne.symm hpq) (conj μ) (hunitconj μ hμ)⟩ : SUN N) :=
                Subtype.ext hv
              rw [hmeq]
              exact hconjM i p (Ne.symm hpq) (conj μ) (hunitconj μ hμ)
                (blockMatrix i r₀ (conj μ) 0) (hBsun i r₀ hij (conj μ) (hunitconj μ hμ))
                (htorus (conj μ) (hunitconj μ hμ))
                (blockMatrix r₀ p 0 1) (blockMatrix_mem hjp (0:ℂ) (1:ℂ) (by simp))
                (block_conj_relabel1 hij hjp (Ne.symm hpq) (conj μ) 0).symm
          · by_cases hqj : q = r₀
            · have hqj' : r₀ = q := hqj.symm
              subst hqj'
              have hip : p ≠ i := fun h => hpi h
              exact hconjM p r₀ hpq μ hμ (blockMatrix i r₀ μ 0) (hBsun i r₀ hij μ hμ)
                (htorus μ hμ)
                (blockMatrix i p 0 1) (blockMatrix_mem (Ne.symm hip) (0:ℂ) (1:ℂ) (by simp))
                (block_conj_relabel2 hij (Ne.symm hip) (Ne.symm hpq) μ 0).symm
            · by_cases hpj : p = r₀
              · have hpj' : r₀ = p := hpj.symm
                subst hpj'
                have hiq : i ≠ q := Ne.symm hqi
                have hv : blockMatrix r₀ q μ 0 = blockMatrix q r₀ (conj μ) 0 := by
                  rw [blockMatrix_swap_pair (Ne.symm hpq) μ 0]; simp
                have hmeq : (⟨blockMatrix r₀ q μ 0, hBsun r₀ q hpq μ hμ⟩ : SUN N)
                    = (⟨blockMatrix q r₀ (conj μ) 0,
                        hBsun q r₀ (Ne.symm hpq) (conj μ) (hunitconj μ hμ)⟩ : SUN N) :=
                  Subtype.ext hv
                rw [hmeq]
                exact hconjM q r₀ (Ne.symm hpq) (conj μ) (hunitconj μ hμ)
                  (blockMatrix i r₀ (conj μ) 0) (hBsun i r₀ hij (conj μ) (hunitconj μ hμ))
                  (htorus (conj μ) (hunitconj μ hμ))
                  (blockMatrix i q 0 1) (blockMatrix_mem hiq (0:ℂ) (1:ℂ) (by simp))
                  (block_conj_relabel2 hij hiq hpq (conj μ) 0).symm
              · have hjp : r₀ ≠ p := fun h => hpj h.symm
                have hiq : i ≠ q := Ne.symm hqi
                have hip : p ≠ i := fun h => hpi h
                have hZp := hconjM i p (Ne.symm hip) μ hμ (blockMatrix i r₀ μ 0)
                  (hBsun i r₀ hij μ hμ) (htorus μ hμ)
                  (blockMatrix r₀ p 0 1) (blockMatrix_mem hjp (0:ℂ) (1:ℂ) (by simp))
                  (block_conj_relabel1 hij hjp (Ne.symm hip) μ 0).symm
                have hZq := hconjM i q hiq μ hμ (blockMatrix i p μ 0)
                  (hBsun i p (Ne.symm hip) μ hμ) hZp
                  (blockMatrix p q 0 1) (blockMatrix_mem hpq (0:ℂ) (1:ℂ) (by simp))
                  (block_conj_relabel1 (Ne.symm hip) hpq hiq μ 0).symm
                exact hconjM p q hpq μ hμ (blockMatrix i q μ 0) (hBsun i q hiq μ hμ) hZq
                  (blockMatrix i p 0 1) (blockMatrix_mem (Ne.symm hip) (0:ℂ) (1:ℂ) (by simp))
                  (block_conj_relabel2 hiq (Ne.symm hip) (Ne.symm hpq) μ 0).symm
      -- conclude: M contains all of S N, hence is everything
      have hsub : S N ⊆ (M : Set (SUN N)) := by
        intro g hg
        simp only [S, Set.mem_setOf_eq] at hg
        obtain ⟨i', j', a, b, hi'j', hab, hgeq⟩ := hg
        have gE : (⟨blockMatrix i' j' a b, blockMatrix_mem hi'j' a b hab⟩ : SUN N) = g :=
          Subtype.ext hgeq.symm
        obtain ⟨x, y, ν, hxyn, hνu, hνsum, hbs⟩ := block_spectral hi'j' a b hab
        have hβν' : blockMatrix i' j' ν 0 ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
          blockMatrix_mem hi'j' ν 0 (by rw [hνu]; simp)
        have hνM : (⟨blockMatrix i' j' ν 0, hβν'⟩ : SUN N) ∈ M := htorusAll i' j' hi'j' ν hνu
        have hBsb' : blockMatrix i' j' x y * star (blockMatrix i' j' x y) = 1 := by
          rw [blockMatrix_star_eq hi'j', block_mul hi'j' x y (conj x) (-y)]
          have e1 : x * conj x - conj y * (-y) = x * conj x + y * conj y := by ring
          have e2 : conj x * (-y) + y * conj x = 0 := by ring
          rw [e1, hxyn, e2, blockMatrix_one_zero hi'j']
        have hC' : star (blockMatrix i' j' x y) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
          rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
          refine ⟨?_, ?_⟩
          · rw [star_star]; exact hBsb'
          · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
              blockMatrix_det hi'j', hxyn]
            simp
        have hrev : blockMatrix i' j' a b
            = blockMatrix i' j' x y * blockMatrix i' j' ν 0
              * star (blockMatrix i' j' x y) := by
          have hmid : (blockMatrix i' j' x y * star (blockMatrix i' j' x y))
              * blockMatrix i' j' a b * (blockMatrix i' j' x y * star (blockMatrix i' j' x y))
              = blockMatrix i' j' x y * (star (blockMatrix i' j' x y)
                  * blockMatrix i' j' a b * blockMatrix i' j' x y)
                * star (blockMatrix i' j' x y) := by
            simp only [Matrix.mul_assoc]
          have hA : blockMatrix i' j' a b
              = (blockMatrix i' j' x y * star (blockMatrix i' j' x y))
                * blockMatrix i' j' a b * (blockMatrix i' j' x y * star (blockMatrix i' j' x y)) := by
            rw [hBsb', one_mul, mul_one]
          rw [hA, hmid, hbs]
        have hT' := hMn.conj_mem (⟨blockMatrix i' j' ν 0, hβν'⟩ : SUN N) hνM
          (⟨star (blockMatrix i' j' x y), hC'⟩ : SUN N)⁻¹
        have hT'val : ((⟨star (blockMatrix i' j' x y), hC'⟩ : SUN N)⁻¹ *
            (⟨blockMatrix i' j' ν 0, hβν'⟩ : SUN N) *
            ((⟨star (blockMatrix i' j' x y), hC'⟩ : SUN N)⁻¹)⁻¹ : SUN N).val
            = blockMatrix i' j' a b := by
          show star (star (blockMatrix i' j' x y)) * blockMatrix i' j' ν 0
            * star (star (star (blockMatrix i' j' x y))) = _
          simp only [star_star]
          exact hrev.symm
        have hgm : (⟨blockMatrix i' j' a b, blockMatrix_mem hi'j' a b hab⟩ : SUN N) ∈ M := by
          have h3 : (⟨blockMatrix i' j' a b, blockMatrix_mem hi'j' a b hab⟩ : SUN N) =
              ((⟨star (blockMatrix i' j' x y), hC'⟩ : SUN N)⁻¹ *
              (⟨blockMatrix i' j' ν 0, hβν'⟩ : SUN N) *
              ((⟨star (blockMatrix i' j' x y), hC'⟩ : SUN N)⁻¹)⁻¹ : SUN N) :=
            Subtype.ext (by show blockMatrix i' j' a b = _; exact hT'val.symm)
          rw [h3]; exact hT'
        rw [← gE]; exact hgm
      have hcle : Subgroup.closure (S N) ≤ M := (Subgroup.closure_le M).mpr hsub
      rw [sun_generated N hN] at hcle
      exact Or.inl (top_le_iff.mp hcle)

end Chunk6kPart3Main

/-! ### Chunk 6k part 4: real-analytic manifold and Lie group structure on `SU(N)`

Ported from the verified stage-3 scratch block: ambient analytic exponential
layer, exponential chart, atlas, analytic groupoid, manifold structure, and
the Lie group instance for `SU(N)`, plus the `AdmitsLieGroupStructure`
witness. Consumes `suN`, `expSU`, `suNLog`, `expChart` from
`Judge.DeepMindSUNLie`.
-/

section Chunk6kPart4Manifold

open Judge.DeepMindSUNLie
open scoped Manifold ContDiff

set_option maxHeartbeats 2000000

noncomputable section

variable (N : ℕ)

/-- The ambient exponential is analytic with invertible derivative near 0 -/

theorem expE_analytic (X : Matrix (Fin N) (Fin N) ℂ) :
    AnalyticAt ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :=
  NormedSpace.exp_analytic X

theorem expE_contDiffAt (X : Matrix (Fin N) (Fin N) ℂ) :
    ContDiffAt ℝ ω (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :=
  (expE_analytic N X).contDiffAt

theorem expE_contDiff :
    ContDiff ℝ ω (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) :=
  contDiff_iff_contDiffAt.2 fun X => expE_contDiffAt N X

/-- The Fréchet derivative of the ambient exponential is continuous. -/
theorem dexp_continuous :
    Continuous (fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y)) :=
  (expE_contDiff N).continuous_fderiv (by simp)

/-- Near `0` the derivative of the exponential is bijective: its determinant is
continuous, equals `1` at `0`, hence stays nonzero on a ball. -/
theorem dexp_bij_ball :
    ∃ ε > 0, ∀ X ∈ Metric.ball (0 : Matrix (Fin N) (Fin N) ℂ) ε,
      Function.Bijective
        ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
          Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) := by
  have h0 : fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) (0 : Matrix (Fin N) (Fin N) ℂ)
      = (ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ) :=
    (hasStrictFDerivAt_exp_refl N).hasFDerivAt.fderiv
  have hdet0 : LinearMap.det
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) (0 : Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) = 1 := by
    rw [h0]
    simp
  have hcont : Continuous fun X : Matrix (Fin N) (Fin N) ℂ =>
      LinearMap.det
        ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
          Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) :=
    (ContinuousLinearMap.continuous_det (E := Matrix (Fin N) (Fin N) ℂ)).comp (dexp_continuous N)
  have hopen : IsOpen {X : Matrix (Fin N) (Fin N) ℂ |
      LinearMap.det
        ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
          Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) ≠ 0} :=
    isOpen_ne.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (0 : Matrix (Fin N) (Fin N) ℂ) (by
    rw [Set.mem_setOf, hdet0]; simp)
  refine ⟨ε, hε, ?_⟩
  intro X hX
  have hdet : LinearMap.det
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) ≠ 0 := by
    have hm := hball hX
    simpa using hm
  have hker : LinearMap.ker
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) = ⊥ := by
    by_contra hk
    exact hdet ((LinearMap.det_eq_zero_iff_ker_ne_bot).2 hk)
  have hinj : Function.Injective
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) :=
    LinearMap.ker_eq_bot.1 hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
    (V := Matrix (Fin N) (Fin N) ℂ)).1 hinj⟩

/-! ### The shrunk ambient chart with analytic inverse -/

/-- The radius of a ball on which the derivative of the exponential is
bijective. -/
noncomputable def Wball (N : ℕ) : ℝ := (dexp_bij_ball N).choose

theorem Wball_pos : 0 < Wball N := (dexp_bij_ball N).choose_spec.1

theorem dexp_bij_of_ball (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : X ∈ Metric.ball (0 : Matrix (Fin N) (Fin N) ℂ) (Wball N)) :
    Function.Bijective
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y) X :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) :=
  (dexp_bij_ball N).choose_spec.2 X hX

/-- The good ambient neighborhood: the star/neg/trace-restricted chart source
part, intersected with a ball on which the derivative of the exponential is
bijective. -/
def Wset (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  Judge.DeepMindSUNLie.expSUNbhd N ∩ Metric.ball (0 : Matrix (Fin N) (Fin N) ℂ) (Wball N)

theorem Wset_open : IsOpen (Wset N) :=
  IsOpen.inter (Judge.DeepMindSUNLie.expSUNbhd_open N) (Metric.isOpen_ball)

theorem zero_mem_Wset : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ Wset N :=
  ⟨Judge.DeepMindSUNLie.zero_mem_expSUNbhd N,
    Metric.mem_ball_self (Wball_pos N)⟩

theorem Wset_subset_source : Wset N ⊆ (Judge.DeepMindSUNLie.expChart N).source :=
  fun _ hX => hX.1.1.1.1

/-- The ambient exponential chart, restricted to the good neighborhood. Its
inverse is real-analytic on its whole target. -/
def expWchart (N : ℕ) : OpenPartialHomeomorph (Matrix (Fin N) (Fin N) ℂ)
    (Matrix (Fin N) (Fin N) ℂ) :=
  (Judge.DeepMindSUNLie.expChart N).restrOpen (Wset N) (Wset_open N)

theorem expWchart_source : (expWchart N).source = Wset N := by
  show (Judge.DeepMindSUNLie.expChart N).source ∩ Wset N = Wset N
  exact Set.inter_eq_right.mpr (Wset_subset_source N)

theorem expWchart_coe : ⇑(expWchart N) = fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y := rfl

theorem expWchart_coe_symm : ⇑(expWchart N).symm = ⇑(Judge.DeepMindSUNLie.expChart N).symm := rfl

theorem expWchart_target_eq : (expWchart N).target
    = (expChart N).target ∩ (expChart N).symm ⁻¹' Wset N := by
  have h2 : (expWchart N).toPartialEquiv
      = (expChart N).toPartialEquiv.restr (Wset N) :=
    OpenPartialHomeomorph.restrOpen_toPartialEquiv
      (Judge.DeepMindSUNLie.expChart N) (Wset N) (Wset_open N)
  rw [show (expWchart N).target = (expWchart N).toPartialEquiv.target from rfl, h2,
    PartialEquiv.restr_target]
  rfl

theorem expWchart_target_mem_symm {a : Matrix (Fin N) (Fin N) ℂ}
    (ha : a ∈ (expWchart N).target) : (expChart N).symm a ∈ Wset N := by
  rw [expWchart_target_eq] at ha
  exact ha.2

theorem expWchart_target_mem_target {a : Matrix (Fin N) (Fin N) ℂ}
    (ha : a ∈ (expWchart N).target) : a ∈ (expChart N).target := by
  rw [expWchart_target_eq] at ha
  exact ha.1

theorem expWchart_target_subset_expSUV :
    (expWchart N).target ⊆ Judge.DeepMindSUNLie.expSUV N := by
  rintro a ha
  have hsymm : (expChart N).symm a ∈ Wset N := expWchart_target_mem_symm N ha
  have hva : ((fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y)
      ((expChart N).symm a)) = a :=
    (Judge.DeepMindSUNLie.expChart N).right_inv (expWchart_target_mem_target N ha)
  exact ⟨_, hsymm.1, hva⟩

/-- The key analyticity fact: the inverse of the restricted exponential chart is
real-analytic at every point of its target. -/
theorem expWchart_contDiffAt_symm (a : Matrix (Fin N) (Fin N) ℂ)
    (ha : a ∈ (expWchart N).target) :
    ContDiffAt ℝ ω ((expWchart N).symm : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) a := by
  have hsymmmem : ⇑(expChart N).symm a ∈ Metric.ball (0 : Matrix (Fin N) (Fin N) ℂ) (Wball N) :=
    (expWchart_target_mem_symm N ha).2
  have hbij := dexp_bij_of_ball N _ hsymmmem
  set e₀ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (LinearEquiv.ofBijective
      ((fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y)
        (⇑(expChart N).symm a) :
        Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)) hbij).toContinuousLinearEquiv
    with he₀
  have hcoe : (e₀ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)
      = fderiv ℝ (fun Y : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Y)
        (⇑(expChart N).symm a) := rfl
  have key : HasFDerivAt (⇑(expChart N))
      (e₀ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)
      (⇑(expChart N).symm a) := by
    rw [hcoe]
    exact (expE_contDiffAt N _).differentiableAt (by simp) |>.hasFDerivAt
  exact (Judge.DeepMindSUNLie.expChart N).contDiffAt_symm
    (expWchart_target_mem_target N ha) key (expE_contDiffAt N _)

/-! ### The `su(N)` and `SU(N)`-side chart neighborhoods -/

/-- The `su(N)`-side neighborhood: the preimage of the good ambient
neighborhood under the inclusion. -/
def suChartU (N : ℕ) : Set (suN N) :=
  (fun X : suN N => (X : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' Wset N

/-- The `SU(N)`-side neighborhood: the preimage of the restricted chart target
under the inclusion. -/
def suChartV (N : ℕ) : Set (SU N) :=
  (fun g : SU N => (g : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' (expWchart N).target

theorem suChartU_open : IsOpen (suChartU N) :=
  IsOpen.preimage continuous_subtype_val (Wset_open N)

theorem zero_mem_suChartU : (0 : suN N) ∈ suChartU N := by
  show ((0 : suN N) : Matrix (Fin N) (Fin N) ℂ) ∈ Wset N
  rw [Submodule.coe_zero]
  exact zero_mem_Wset N

theorem suChartV_open : IsOpen (suChartV N) :=
  IsOpen.preimage continuous_subtype_val (expWchart N).open_target

theorem one_mem_suChartV : (1 : SU N) ∈ suChartV N := by
  show ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target
  have h1 : ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := rfl
  rw [h1, expWchart_target_eq]
  refine ⟨?_, ?_⟩
  · exact Judge.DeepMindSUNLie.expSUV_subset_target N (Judge.DeepMindSUNLie.one_mem_expSUV N)
  · rw [Set.mem_preimage]
    have h0 : (expChart N) 0 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      show NormedSpace.exp (0 : Matrix (Fin N) (Fin N) ℂ) = 1
      exact NormedSpace.exp_zero
    have hli := (Judge.DeepMindSUNLie.expChart N).left_inv
      ((Judge.DeepMindSUNLie.zero_mem_expSUNbhd N).1.1.1)
    rw [h0] at hli
    rw [hli]
    exact zero_mem_Wset N

/-- The exponential maps the `su(N)`-side neighborhood bijectively onto the
`SU(N)`-side neighborhood. -/
theorem bijOn_expSU : Set.BijOn expSU (suChartU N) (suChartV N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    show ((expSU X) : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target
    have hXW : ((X : suN N) : Matrix (Fin N) (Fin N) ℂ) ∈ Wset N := hX
    rw [show ((expSU X) : Matrix (Fin N) (Fin N) ℂ)
        = (expWchart N) ((X : suN N) : Matrix (Fin N) (Fin N) ℂ) from by
      rw [expWchart_coe]
      exact expSU_apply X]
    exact (expWchart N).map_source ((expWchart_source N) ▸ hXW)
  · intro X hX Y hY hXY
    have h1 : ((expSU X) : Matrix (Fin N) (Fin N) ℂ)
        = ((expSU Y) : Matrix (Fin N) (Fin N) ℂ) := congrArg Subtype.val hXY
    rw [expSU_apply, expSU_apply] at h1
    exact Subtype.ext ((Judge.DeepMindSUNLie.expChart N).injOn
      (Wset_subset_source N hX) (Wset_subset_source N hY) h1)
  · rintro g hg
    have hgm : (g : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target := hg
    refine ⟨⟨(expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ),
      suNLog_val_mem N g (expWchart_target_subset_expSUV N hgm)⟩,
      Set.mem_preimage.2 (expWchart_target_mem_symm N hgm), Subtype.ext ?_⟩
    show NormedSpace.exp ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
        = (g : Matrix (Fin N) (Fin N) ℂ)
    exact (Judge.DeepMindSUNLie.expChart N).right_inv (expWchart_target_mem_target N hgm)

theorem suNLog_coe_eq (g : SU N) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target) :
    ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ) = (expWchart N).symm
      (g : Matrix (Fin N) (Fin N) ℂ) := by
  have h := suNLog_eq N g (expWchart_target_subset_expSUV N hg)
  rw [h]
  rfl

theorem expSU_suNLog (g : SU N) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target) :
    expSU (suNLog N g) = g := by
  have hval : ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ)
      = (expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ) := by
    rw [suNLog_coe_eq N g hg, expWchart_coe_symm]
  have hri : (expChart N) ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
      = (g : Matrix (Fin N) (Fin N) ℂ) :=
    (Judge.DeepMindSUNLie.expChart N).right_inv (expWchart_target_mem_target N hg)
  refine Subtype.ext ?_
  show NormedSpace.exp ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ)
      = (g : Matrix (Fin N) (Fin N) ℂ)
  rw [hval, show NormedSpace.exp ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ))
      = (expChart N) ((expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ)) from rfl, hri]

theorem suNLog_expSU (X : suN N) (hX : X ∈ suChartU N) : suNLog N (expSU X) = X := by
  have hXW : ((X : suN N) : Matrix (Fin N) (Fin N) ℂ) ∈ Wset N := hX
  have hV : ((expSU X) : Matrix (Fin N) (Fin N) ℂ) ∈ Judge.DeepMindSUNLie.expSUV N := by
    rw [expSU_apply]
    exact ⟨_, hXW.1, rfl⟩
  have hli : (expChart N).symm ((expChart N) ((X : suN N) : Matrix (Fin N) (Fin N) ℂ))
      = ((X : suN N) : Matrix (Fin N) (Fin N) ℂ) :=
    (Judge.DeepMindSUNLie.expChart N).left_inv hXW.1.1.1.1
  exact (suNLog_eq N (expSU X) hV).trans (Subtype.ext hli)

theorem continuousOn_suNLog : ContinuousOn (suNLog N) (suChartV N) := by
  have hsymm : ContinuousOn (fun g : SU N =>
      (expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ)) (suChartV N) :=
    (expWchart N).continuousOn_symm.comp' continuous_subtype_val.continuousOn
      (fun _y hy => hy)
  have heq : ∀ g ∈ suChartV N,
      ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ)
        = (expChart N).symm (g : Matrix (Fin N) (Fin N) ℂ) :=
    fun g hg => suNLog_coe_eq N g hg
  exact continuousOn_subtype_of_coe N (hsymm.congr heq)

/-! ### The linear identification `su(N) ≃ ℝ^n` -/

/-- The real dimension of `su(N)`. -/
def nSU (N : ℕ) : ℕ := Module.finrank ℝ (suN N)

/-- A real-linear homeomorphism `su(N) ≃ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eSU (N : ℕ) :
    suN N ≃L[ℝ] EuclideanSpace ℝ (Fin (nSU N)) :=
  ((Module.finBasis ℝ (suN N)).equivFun.trans
    ((EuclideanSpace.basisFun (Fin (nSU N)) ℝ).toBasis.equivFun.symm)).toContinuousLinearEquiv

/-! ### Stage 3: the real-analytic manifold and Lie group structure on `SU(N)` -/

section Manifold

/- #### Linear-algebra helpers -/

/-- A complement of `su(N)` in the ambient matrix space. -/
noncomputable def suCompl (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  (Submodule.exists_isCompl (suNRealSubmodule N)).choose

theorem suIsCompl (N : ℕ) :
    IsCompl (suNRealSubmodule N) (suCompl N) :=
  (Submodule.exists_isCompl (suNRealSubmodule N)).choose_spec

/-- Linear projection from the ambient matrix space onto `su(N)`. -/
noncomputable def suProj (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] suN N :=
  LinearMap.toContinuousLinearMap
    ((suNRealSubmodule N).linearProjOfIsCompl (suCompl N) (suIsCompl N))

theorem suProj_coe (N : ℕ) (X : suN N) :
    suProj N (X : Matrix (Fin N) (Fin N) ℂ) = X :=
  Submodule.linearProjOfIsCompl_apply_left (suIsCompl N) X

/-- The inclusion `su(N) → Mat(N)` as a continuous linear map. -/
noncomputable def coeCLM (N : ℕ) :
    suN N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (suNRealSubmodule N).subtypeL

theorem coeCLM_apply (N : ℕ) (X : suN N) :
    coeCLM N X = (X : Matrix (Fin N) (Fin N) ℂ) := rfl

/-- Two-sided matrix multiplication as a continuous linear map. -/
noncomputable def matMulLRCLM (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := fun X => A * X * B
  map_add' := by
    intro X Y
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro c X
    simp
  cont := by
    have h1 : Continuous fun X : Matrix (Fin N) (Fin N) ℂ => A * X :=
      Continuous.matrix_mul continuous_const continuous_id
    have h2 : Continuous fun X : Matrix (Fin N) (Fin N) ℂ => X * B :=
      Continuous.matrix_mul continuous_id continuous_const
    have h3 := h1.comp h2
    unfold Function.comp at h3
    convert h3 using 1
    funext X
    simp [mul_assoc]

theorem matMulLRCLM_apply (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) : matMulLRCLM N A B X = A * X * B := rfl

theorem contDiffAt_exp_mulLR (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    ContDiffAt ℝ ω (fun X : Matrix (Fin N) (Fin N) ℂ => A * NormedSpace.exp X * B) Y :=
  ContDiffAt.comp Y
    ((ContinuousLinearMap.contDiff (matMulLRCLM N A B)).contDiffAt) (expE_contDiffAt N Y)

/- #### Group-coercion and continuity helpers -/

theorem su_coe_mul (a b : SU N) :
    ((a * b : SU N) : Matrix (Fin N) (Fin N) ℂ) = a.1 * b.1 := rfl

theorem su_coe_inv (a : SU N) :
    ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star a.1 := rfl

theorem continuous_of_continuous_coe {F : SU N → SU N}
    (h : Continuous (fun x : SU N => ((F x : SU N) : Matrix (Fin N) (Fin N) ℂ))) :
    Continuous F :=
  continuous_induced_rng.mpr h

theorem continuous_mulLeftSU (k : SU N) :
    Continuous fun x : SU N => k * x :=
  continuous_induced_rng.mpr (by
    show Continuous fun x : SU N => k.1 * (x : Matrix (Fin N) (Fin N) ℂ)
    exact continuous_const.mul continuous_subtype_val)

theorem continuous_mulLeftSU_inv (k : SU N) :
    Continuous fun y : SU N => k⁻¹ * y :=
  continuous_induced_rng.mpr (by
    show Continuous fun y : SU N => star k.1 * (y : Matrix (Fin N) (Fin N) ℂ)
    exact continuous_const.mul continuous_subtype_val)

/-- Left multiplication on `SU(N)` as a permutation. -/
noncomputable def suMulLeftEquiv (k : SU N) : SU N ≃ SU N :=
  { toFun := fun x => k * x
    invFun := fun y => k⁻¹ * y
    left_inv := fun x => inv_mul_cancel_left k x
    right_inv := fun y => mul_inv_cancel_left k y }

/-- Left multiplication on `SU(N)` as a homeomorphism. -/
noncomputable def suMulLeftHomeo (k : SU N) : SU N ≃ₜ SU N :=
  { toEquiv := suMulLeftEquiv N k
    continuous_toFun := continuous_mulLeftSU N k
    continuous_invFun := continuous_mulLeftSU_inv N k }

/-- Left multiplication as an open partial homeomorphism. -/
noncomputable def suMulLeftOPH (k : SU N) : OpenPartialHomeomorph (SU N) (SU N) :=
  (suMulLeftHomeo N k).toOpenPartialHomeomorph

theorem suMulLeftOPH_apply (k y : SU N) : suMulLeftOPH N k y = k * y := rfl

theorem suMulLeftOPH_symm_apply (k y : SU N) :
    (suMulLeftOPH N k).symm y = k⁻¹ * y := rfl

/- #### Small logarithm facts -/

theorem suNLog_one : suNLog N (1 : SU N) = 0 := by
  rw [suNLog_eq N 1 (Judge.DeepMindSUNLie.one_mem_expSUV N)]
  refine Subtype.ext ?_
  show (expChart N).symm (1 : Matrix (Fin N) (Fin N) ℂ) = 0
  have h0 : (expChart N) (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    show NormedSpace.exp 0 = 1
    exact NormedSpace.exp_zero
  rw [← h0]
  exact (expChart N).left_inv (Judge.DeepMindSUNLie.hasStrictFDerivAt_exp_refl N
    |>.mem_toOpenPartialHomeomorph_source)

theorem expSU_inv (X : suN N) : (expSU X)⁻¹ = expSU (-X) := by
  refine Subtype.ext ?_
  show ((expSU X)⁻¹ : SU N).1 = (expSU (-X)).1
  rw [su_coe_inv]
  show star (NormedSpace.exp X.1) = NormedSpace.exp (-X.1)
  rw [exp_star_matrix, Matrix.star_eq_conjTranspose, X.2.1]

theorem suNLog_mem_suChartU (g : SU N) (hg : g ∈ suChartV N) : suNLog N g ∈ suChartU N := by
  show ((suNLog N g : suN N) : Matrix (Fin N) (Fin N) ℂ) ∈ Wset N
  rw [suNLog_coe_eq N g hg]
  exact expWchart_target_mem_symm N hg

/- #### The identity chart and translated charts -/

/-- The exponential coordinate chart of `SU(N)` at the identity. -/
def idChart (N : ℕ) :
    OpenPartialHomeomorph (SU N) (EuclideanSpace ℝ (Fin (nSU N))) where
  toPartialEquiv :=
    { toFun := fun g => eSU N (suNLog N g)
      invFun := fun u => expSU ((eSU N).symm u)
      source := suChartV N
      target := (fun X : suN N => (eSU N X : EuclideanSpace ℝ (Fin (nSU N)))) '' suChartU N
      map_source' := by
        intro g hg
        exact ⟨suNLog N g, suNLog_mem_suChartU N g hg, rfl⟩
      map_target' := by
        rintro u ⟨X, hX, rfl⟩
        show expSU ((eSU N).symm (eSU N X)) ∈ suChartV N
        rw [(eSU N).symm_apply_apply]
        exact (bijOn_expSU N).1 hX
      left_inv' := by
        intro g hg
        show expSU ((eSU N).symm (eSU N (suNLog N g))) = g
        rw [(eSU N).symm_apply_apply]
        exact expSU_suNLog N g hg
      right_inv' := by
        rintro u ⟨X, hX, rfl⟩
        show eSU N (suNLog N (expSU ((eSU N).symm (eSU N X)))) = eSU N X
        rw [(eSU N).symm_apply_apply, suNLog_expSU N X hX] }
  open_source := suChartV_open N
  open_target := (eSU N).toHomeomorph.isOpenMap _ (suChartU_open N)
  continuousOn_toFun := by
    show ContinuousOn (fun g : SU N => eSU N (suNLog N g)) (suChartV N)
    exact (eSU N).continuous.continuousOn.comp (continuousOn_suNLog N)
      (fun g _ => Set.mem_univ _)
  continuousOn_invFun := by
    show ContinuousOn (fun u : EuclideanSpace ℝ (Fin (nSU N)) => expSU ((eSU N).symm u))
        ((fun X : suN N => (eSU N X : EuclideanSpace ℝ (Fin (nSU N)))) '' suChartU N)
    exact (expSU_continuous N).continuousOn.comp
      ((eSU N).symm.continuous.continuousOn)
      (fun u hu => by
        rcases hu with ⟨X, hX, rfl⟩
        show (eSU N).symm (eSU N X) ∈ suChartU N
        rw [(eSU N).symm_apply_apply]
        exact hX)

theorem idChart_apply (g : SU N) :
    idChart N g = eSU N (suNLog N g) := rfl

theorem idChart_symm_apply (u : EuclideanSpace ℝ (Fin (nSU N))) :
    (idChart N).symm u = expSU ((eSU N).symm u) := rfl

/-- The preferred chart at `g`: exponential coordinates of `g⁻¹ · (-)`. -/
def suChartAt (g : SU N) :
    OpenPartialHomeomorph (SU N) (EuclideanSpace ℝ (Fin (nSU N))) :=
  (suMulLeftOPH N (g⁻¹)).trans (idChart N)

theorem suChartAt_apply (g w : SU N) :
    suChartAt N g w = eSU N (suNLog N (g⁻¹ * w)) := by
  show idChart N (suMulLeftOPH N (g⁻¹) w) = _
  rw [suMulLeftOPH_apply]
  rfl

theorem suChartAt_symm_apply (g : SU N) (u : EuclideanSpace ℝ (Fin (nSU N))) :
    (suChartAt N g).symm u = g * expSU ((eSU N).symm u) := by
  show ((suMulLeftOPH N (g⁻¹)).trans (idChart N)).symm u = _
  rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, suMulLeftOPH_symm_apply,
    idChart_symm_apply, inv_inv]

theorem suChartAt_self (g : SU N) : suChartAt N g g = 0 := by
  show eSU N (suNLog N (g⁻¹ * g)) = 0
  have hg : g⁻¹ * g = 1 := by group
  rw [hg, suNLog_one N]
  exact map_zero _

/-- The atlas of left-translated exponential charts. -/
def suAtlas (N : ℕ) :
    Set (OpenPartialHomeomorph (SU N) (EuclideanSpace ℝ (Fin (nSU N)))) :=
  {c | ∃ k : SU N, c = suChartAt N k}

instance instChartedSpaceSUN (N : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (nSU N))) (SU N) where
  atlas := suAtlas N
  chartAt := suChartAt N
  mem_chart_source := by
    intro g
    show g ∈ (suChartAt N g).source
    rw [show (suChartAt N g).source = ((suMulLeftOPH N (g⁻¹)).trans (idChart N)).source from rfl]
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨Set.mem_univ _, ?_⟩
    show suMulLeftOPH N (g⁻¹) g ∈ (idChart N).source
    show g⁻¹ * g ∈ suChartV N
    have hg : g⁻¹ * g = 1 := by group
    rw [hg]
    exact one_mem_suChartV N
  chart_mem_atlas := fun g => ⟨g, rfl⟩

/- #### Extended-chart reductions -/

theorem extChartAt_SU_apply (y w : SU N) :
    extChartAt (𝓡 (nSU N)) y w = suChartAt N y w := by
  rw [extChartAt_coe, modelWithCornersSelf_coe]
  rfl

theorem extChartAt_SU_symm_apply (y : SU N)
    (u : EuclideanSpace ℝ (Fin (nSU N))) :
    (extChartAt (𝓡 (nSU N)) y).symm u = (suChartAt N y).symm u := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm]
  rfl

theorem extChartAt_prod_symm_apply (p : SU N × SU N)
    (q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N))) :
    (extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p).symm q
      = ((suChartAt N p.1).symm q.1, (suChartAt N p.2).symm q.2) := by
  rw [extChartAt_coe_symm, prodChartedSpace_chartAt]
  show ((chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.1).prod
      (chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.2)).symm
      (((𝓡 (nSU N)).prod (𝓡 (nSU N))).symm q) = _
  have hid : ((𝓡 (nSU N)).prod (𝓡 (nSU N))).symm q
      = ((q.1 : EuclideanSpace ℝ (Fin (nSU N))), q.2) := rfl
  rw [hid]
  exact congrFun (PartialEquiv.prod_coe_symm _ _) (q.1, q.2)

theorem extChartAt_prod_self (p : SU N × SU N) :
    extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p p = (0, 0) := by
  rw [extChartAt_coe, prodChartedSpace_chartAt]
  show ((𝓡 (nSU N)).prod (𝓡 (nSU N)))
      ((chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.1).prod
        (chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.2) p) = (0, 0)
  have hcoe : ((chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.1).prod
      (chartAt (EuclideanSpace ℝ (Fin (nSU N))) p.2)) p
      = (suChartAt N p.1 p.1, suChartAt N p.2 p.2) := rfl
  rw [hcoe]
  show ((𝓡 (nSU N)) (suChartAt N p.1 p.1), (𝓡 (nSU N)) (suChartAt N p.2 p.2)) = (0, 0)
  rw [modelWithCornersSelf_coe, suChartAt_self N, suChartAt_self N]
  rfl

/- #### The analytic core: exp-log compositions -/

/-- Core one-variable fact: `X ↦ eSU (suNLog (K · exp X · L))` is analytic at every
point where the matrix lands in the good chart target. -/
theorem coreOne (k l : SU N) (X₀ : suN N)
    (h : ((k * expSU X₀ * l : SU N) : Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target) :
    ContDiffAt ℝ ω (fun X : suN N => eSU N (suNLog N (k * expSU X * l))) X₀ := by
  have hgcoe : ∀ X : suN N,
      ((k * expSU X * l : SU N) : Matrix (Fin N) (Fin N) ℂ)
        = k.1 * NormedSpace.exp X.1 * l.1 := by
    intro X
    rw [su_coe_mul, su_coe_mul, expSU_apply]
  set g : suN N → Matrix (Fin N) (Fin N) ℂ :=
    fun X => k.1 * NormedSpace.exp X.1 * l.1 with hgf
  have hgX0 : g X₀ ∈ (expWchart N).target := by
    show k.1 * NormedSpace.exp X₀.1 * l.1 ∈ (expWchart N).target
    rw [← hgcoe X₀]
    exact h
  have hgc : ContDiffAt ℝ ω g X₀ := by
    show ContDiffAt ℝ ω (fun X : suN N => k.1 * NormedSpace.exp X.1 * l.1) X₀
    exact ContDiffAt.comp X₀ (contDiffAt_exp_mulLR N k.1 l.1 (coeCLM N X₀))
      (coeCLM N).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ω (fun X : suN N => (expWchart N).symm (g X)) X₀ :=
    ContDiffAt.comp X₀ (expWchart_contDiffAt_symm N (g X₀) hgX0) hgc
  have hp : ContDiffAt ℝ ω
      (fun X : suN N => suProj N ((expWchart N).symm (g X))) X₀ :=
    ContDiffAt.comp X₀ ((ContinuousLinearMap.contDiff (suProj N)).contDiffAt) hs
  have hF : ContDiffAt ℝ ω
      (fun X : suN N => eSU N (suProj N ((expWchart N).symm (g X)))) X₀ :=
    ContDiffAt.comp X₀ ((eSU N).contDiff.contDiffAt) hp
  have hgcont : Continuous g := by
    show Continuous fun X : suN N => k.1 * NormedSpace.exp X.1 * l.1
    exact ((matMulLRCLM N k.1 l.1).continuous).comp
      ((NormedSpace.exp_continuous (𝔸 := Matrix (Fin N) (Fin N) ℂ)).comp
        (coeCLM N).continuous)
  have hopen : IsOpen (g ⁻¹' (expWchart N).target) :=
    (expWchart N).open_target.preimage hgcont
  have hmem : X₀ ∈ g ⁻¹' (expWchart N).target := hgX0
  have hagree : ∀ X ∈ g ⁻¹' (expWchart N).target,
      eSU N (suNLog N (k * expSU X * l))
        = eSU N (suProj N ((expWchart N).symm (g X))) := by
    intro X hX
    have hz : ((k * expSU X * l : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∈ (expWchart N).target := hX
    have hproj : suProj N ((expWchart N).symm (g X))
        = suNLog N (k * expSU X * l) := by
      have hgx : g X = ((k * expSU X * l : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
        rw [su_coe_mul N, su_coe_mul N, expSU_apply]
      rw [hgx, ← suNLog_coe_eq N (k * expSU X * l) hz]
      exact suProj_coe N _
    rw [hproj]
  refine ContDiffAt.congr_of_eventuallyEq hF ?_
  filter_upwards [hopen.mem_nhds hmem] with X hX
  exact hagree X hX

/-- Core two-variable fact: `(X, Y) ↦ eSU (suNLog (K · exp X · L · exp Y))` is
analytic at every point where the matrix lands in the good chart target. -/
theorem coreTwo (k l : SU N) (P₀ : suN N × suN N)
    (h : ((k * expSU P₀.1 * l * expSU P₀.2 : SU N) : Matrix (Fin N) (Fin N) ℂ)
      ∈ (expWchart N).target) :
    ContDiffAt ℝ ω
      (fun p : suN N × suN N => eSU N (suNLog N (k * expSU p.1 * l * expSU p.2))) P₀ := by
  have hgcoe : ∀ p : suN N × suN N,
      ((k * expSU p.1 * l * expSU p.2 : SU N) : Matrix (Fin N) (Fin N) ℂ)
        = k.1 * NormedSpace.exp p.1.1 * l.1 * NormedSpace.exp p.2.1 := by
    intro p
    rw [su_coe_mul, su_coe_mul, su_coe_mul, expSU_apply, expSU_apply]
  set g : suN N × suN N → Matrix (Fin N) (Fin N) ℂ :=
    fun p => k.1 * NormedSpace.exp p.1.1 * l.1 * NormedSpace.exp p.2.1 with hgf
  have hgX0 : g P₀ ∈ (expWchart N).target := by
    show k.1 * NormedSpace.exp P₀.1.1 * l.1 * NormedSpace.exp P₀.2.1
      ∈ (expWchart N).target
    rw [← hgcoe P₀]
    exact h
  have hpair : ContDiffAt ℝ ω
      (fun p : suN N × suN N => (coeCLM N p.1, coeCLM N p.2)) P₀ :=
    (((coeCLM N).comp (ContinuousLinearMap.fst ℝ (suN N) (suN N))).contDiff.contDiffAt
      ).prodMk
      (((coeCLM N).comp (ContinuousLinearMap.snd ℝ (suN N) (suN N))).contDiff.contDiffAt)
  have he : ContDiff ℝ ω
      (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        NormedSpace.exp q.2) :=
    (expE_contDiff N).comp
      (ContinuousLinearMap.snd ℝ (Matrix (Fin N) (Fin N) ℂ)
        (Matrix (Fin N) (Fin N) ℂ)).contDiff
  have hL : ContDiff ℝ ω
      (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (matMulLRCLM N k.1 l.1) (NormedSpace.exp q.1)) := by
    have h0 : ContDiff ℝ ω (⇑(matMulLRCLM N k.1 l.1) ∘
        (NormedSpace.exp (𝔸 := Matrix (Fin N) (Fin N) ℂ)) ∘ ⇑(ContinuousLinearMap.fst ℝ
          (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ))) :=
      ContDiff.comp (ContinuousLinearMap.contDiff (matMulLRCLM N k.1 l.1))
        ((expE_contDiff N).comp
          (ContinuousLinearMap.contDiff (ContinuousLinearMap.fst ℝ
            (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ))))
    exact h0
  have h2 : ContDiff ℝ ω
      (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (matMulLRCLM N k.1 l.1) (NormedSpace.exp q.1) * NormedSpace.exp q.2) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ) (n := ω)).comp (hL.prodMk he)
  have hamb : ContDiff ℝ ω
      (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        k.1 * NormedSpace.exp q.1 * l.1 * NormedSpace.exp q.2) := by
    have hmeq : (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
          k.1 * NormedSpace.exp q.1 * l.1 * NormedSpace.exp q.2)
        = (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
          (matMulLRCLM N k.1 l.1) (NormedSpace.exp q.1) * NormedSpace.exp q.2) := by
      funext q
      rw [matMulLRCLM_apply]
    rw [hmeq]
    exact h2
  have hmeq2 : g = (fun p : suN N × suN N =>
      (matMulLRCLM N k.1 l.1) (NormedSpace.exp (coeCLM N p.1)) * NormedSpace.exp (coeCLM N p.2)) := by
    funext p
    rw [hgf, matMulLRCLM_apply, coeCLM_apply, coeCLM_apply]
  have hgc : ContDiffAt ℝ ω g P₀ := by
    rw [hmeq2]
    have hfeq : (fun p : suN N × suN N =>
        (matMulLRCLM N k.1 l.1) (NormedSpace.exp (coeCLM N p.1))
          * NormedSpace.exp (coeCLM N p.2))
        = (fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
            (matMulLRCLM N k.1 l.1) (NormedSpace.exp q.1) * NormedSpace.exp q.2)
            ∘ (fun p : suN N × suN N => (coeCLM N p.1, coeCLM N p.2)) := rfl
    rw [hfeq]
    exact ContDiffAt.comp P₀ (h2.contDiffAt) hpair
  have hgcont : Continuous g := by
    rw [hmeq2]
    exact ((matMulLRCLM N k.1 l.1).continuous.comp
        (((expE_contDiff N).continuous).comp
          (((coeCLM N).continuous).comp continuous_fst))).mul
      (((expE_contDiff N).continuous).comp
        (((coeCLM N).continuous).comp continuous_snd))
  have hopen : IsOpen (g ⁻¹' (expWchart N).target) :=
    (expWchart N).open_target.preimage hgcont
  have hmem : P₀ ∈ g ⁻¹' (expWchart N).target := hgX0
  have hs : ContDiffAt ℝ ω (fun p : suN N × suN N => (expWchart N).symm (g p)) P₀ :=
    ContDiffAt.comp P₀ (expWchart_contDiffAt_symm N (g P₀) hgX0) hgc
  have hp : ContDiffAt ℝ ω
      (fun p : suN N × suN N => suProj N ((expWchart N).symm (g p))) P₀ :=
    ContDiffAt.comp P₀ ((ContinuousLinearMap.contDiff (suProj N)).contDiffAt) hs
  have hF : ContDiffAt ℝ ω
      (fun p : suN N × suN N => eSU N (suProj N ((expWchart N).symm (g p)))) P₀ :=
    ContDiffAt.comp P₀ ((eSU N).contDiff.contDiffAt) hp
  have hagree : ∀ p ∈ g ⁻¹' (expWchart N).target,
      eSU N (suNLog N (k * expSU p.1 * l * expSU p.2))
        = eSU N (suProj N ((expWchart N).symm (g p))) := by
    intro p hp
    have hz : ((k * expSU p.1 * l * expSU p.2 : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∈ (expWchart N).target := hp
    have hproj : suProj N ((expWchart N).symm (g p))
        = suNLog N (k * expSU p.1 * l * expSU p.2) := by
      have hgx : g p
          = ((k * expSU p.1 * l * expSU p.2 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
        rw [su_coe_mul N, su_coe_mul N, su_coe_mul N, expSU_apply, expSU_apply]
      rw [hgx, ← suNLog_coe_eq N (k * expSU p.1 * l * expSU p.2) hz]
      exact suProj_coe N _
    rw [hproj]
  refine ContDiffAt.congr_of_eventuallyEq hF ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact hagree p hp

/-- The change-of-coordinates maps between translated charts are analytic on
their source. -/
theorem contDiffOn_transition_aux (K : SU N)
    (T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (nSU N)))
      (EuclideanSpace ℝ (Fin (nSU N))))
    (hcoe : ⇑T = fun u => eSU N (suNLog N (K * expSU ((eSU N).symm u) * 1)))
    (hpt : ∀ u ∈ T.source,
      ((K * expSU ((eSU N).symm u) * 1 : SU N) : Matrix (Fin N) (Fin N) ℂ)
        ∈ (expWchart N).target) :
    ContDiffOn ℝ ω ⇑T T.source := by
  intro u hu
  have h1 := coreOne N K 1 ((eSU N).symm u) (hpt u hu)
  have hcomp : ((fun X : suN N => eSU N (suNLog N (K * expSU X * 1))) ∘ ⇑(eSU N).symm)
      = fun u => eSU N (suNLog N (K * expSU ((eSU N).symm u) * 1)) := rfl
  rw [hcoe, ← hcomp]
  exact (ContDiffAt.comp u h1 ((eSU N).symm.contDiff.contDiffAt)).contDiffWithinAt.mono
    (fun x _ => Set.mem_univ x)

/- #### The groupoid, manifold, and Lie group instances -/

instance instHasGroupoidSUN (N : ℕ) :
    HasGroupoid (SU N) (contDiffGroupoid ω (𝓡 (nSU N))) := by
  constructor
  intro e e' he he'
  obtain ⟨k, rfl⟩ : e ∈ suAtlas N := he
  obtain ⟨m, rfl⟩ : e' ∈ suAtlas N := he'
  rw [contDiffGroupoid, contDiffPregroupoid, mem_groupoid_of_pregroupoid]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.inter_univ, Set.range_id]
  constructor
  · refine contDiffOn_transition_aux N (m⁻¹ * k) _ ?_ ?_
    · funext u
      show suChartAt N m ((suChartAt N k).symm u) = _
      rw [suChartAt_apply N, suChartAt_symm_apply N, ← mul_assoc, mul_one]
    · intro u hu
      rw [OpenPartialHomeomorph.trans_source] at hu
      obtain ⟨-, hm⟩ := hu
      rw [Set.mem_preimage, suChartAt_symm_apply N] at hm
      rw [show (suChartAt N m).source = ((suMulLeftOPH N (m⁻¹)).trans (idChart N)).source
        from rfl, OpenPartialHomeomorph.trans_source] at hm
      obtain ⟨-, hm'⟩ := hm
      rw [Set.mem_preimage] at hm'
      rw [suMulLeftOPH_apply N] at hm'
      rw [mul_one, mul_assoc]
      exact hm'
  · refine contDiffOn_transition_aux N (k⁻¹ * m) _ ?_ ?_
    · funext w
      show suChartAt N k ((suChartAt N m).symm w) = _
      rw [suChartAt_apply N, suChartAt_symm_apply N, ← mul_assoc, mul_one]
    · intro w hw
      rw [OpenPartialHomeomorph.symm_source] at hw
      rw [OpenPartialHomeomorph.trans_target] at hw
      obtain ⟨-, hm⟩ := hw
      rw [Set.mem_preimage, OpenPartialHomeomorph.symm_target, suChartAt_symm_apply N] at hm
      rw [show (suChartAt N k).source = ((suMulLeftOPH N (k⁻¹)).trans (idChart N)).source
        from rfl, OpenPartialHomeomorph.trans_source] at hm
      obtain ⟨-, hm'⟩ := hm
      rw [Set.mem_preimage] at hm'
      rw [suMulLeftOPH_apply N] at hm'
      rw [mul_one, mul_assoc]
      exact hm'

instance instIsManifoldSUN (N : ℕ) :
    IsManifold (𝓡 (nSU N)) ω (SU N) :=
  IsManifold.mk' (𝓡 (nSU N)) ω (SU N)

theorem contMDiffAt_mul_SU (p : SU N × SU N) :
    ContMDiffAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) (𝓡 (nSU N)) ω
      (fun q : SU N × SU N => q.1 * q.2) p := by
  rw [contMDiffAt_iff]
  refine ⟨(continuous_mul (M := SU N)).continuousAt, ?_⟩
  have hpt : extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p p = (0, 0) :=
    extChartAt_prod_self N p
  have hfun : ∀ q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N)),
      (extChartAt (𝓡 (nSU N)) (p.1 * p.2) ∘ (fun q : SU N × SU N => q.1 * q.2)
        ∘ ⇑(extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p).symm) q
      = eSU N (suNLog N (p.2⁻¹ * expSU ((eSU N).symm q.1) * p.2
          * expSU ((eSU N).symm q.2))) := by
    intro q
    rw [Function.comp_apply, Function.comp_apply, extChartAt_prod_symm_apply N,
      extChartAt_SU_apply N, suChartAt_apply N, suChartAt_symm_apply N,
      suChartAt_symm_apply N]
    congr 1
    congr 1
    group
  have hpair : ContDiffAt ℝ ω
      (fun q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N)) =>
        ((eSU N).symm q.1, (eSU N).symm q.2)) (0, 0) :=
    (((eSU N).symm.contDiff.comp
        (ContinuousLinearMap.contDiff
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (nSU N)))
            (EuclideanSpace ℝ (Fin (nSU N)))))).contDiffAt).prodMk
      (((eSU N).symm.contDiff.comp
        (ContinuousLinearMap.contDiff
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (nSU N)))
            (EuclideanSpace ℝ (Fin (nSU N)))))).contDiffAt)
  have hcond : ((p.2⁻¹ * expSU ((eSU N).symm 0) * p.2 * expSU ((eSU N).symm 0) : SU N) :
      Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target := by
    have hz : (eSU N).symm (0 : EuclideanSpace ℝ (Fin (nSU N))) = 0 := map_zero _
    rw [hz, expSU_zero]
    have h3 : (p.2⁻¹ * 1 * p.2 * 1 : SU N) = 1 := by group
    rw [h3]
    exact one_mem_suChartV N
  have hsmooth : ContDiffAt ℝ ω
      (fun q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N)) =>
        eSU N (suNLog N (p.2⁻¹ * expSU ((eSU N).symm q.1) * p.2
          * expSU ((eSU N).symm q.2)))) (0, 0) := by
    show ContDiffAt ℝ ω
      ((fun X : suN N × suN N =>
          eSU N (suNLog N (p.2⁻¹ * expSU X.1 * p.2 * expSU X.2))) ∘
        (fun q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N)) =>
          ((eSU N).symm q.1, (eSU N).symm q.2))) (0, 0)
    exact ContDiffAt.comp (0, 0)
      (coreTwo N p.2⁻¹ p.2 (((eSU N).symm (0 : EuclideanSpace ℝ (Fin (nSU N))),
        (eSU N).symm (0 : EuclideanSpace ℝ (Fin (nSU N))))) hcond) hpair
  refine ContDiffWithinAt.congr (𝕜 := ℝ) ?_ (fun q _ => hfun q) ?_
  · have hd : ContDiffAt ℝ ω
        (fun q : EuclideanSpace ℝ (Fin (nSU N)) × EuclideanSpace ℝ (Fin (nSU N)) =>
          eSU N (suNLog N (p.2⁻¹ * expSU ((eSU N).symm q.1) * p.2
            * expSU ((eSU N).symm q.2))))
        (extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p p) := by
      rw [hpt]
      exact hsmooth
    exact hd.contDiffWithinAt.mono (fun x _ => Set.mem_univ x)
  · exact hfun (extChartAt ((𝓡 (nSU N)).prod (𝓡 (nSU N))) p p)

theorem contMDiffAt_inv_SU (g : SU N) :
    ContMDiffAt (𝓡 (nSU N)) (𝓡 (nSU N)) ω (fun x : SU N => x⁻¹) g := by
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt, ?_⟩
  have hfun : ∀ u : EuclideanSpace ℝ (Fin (nSU N)),
      (extChartAt (𝓡 (nSU N)) g⁻¹ ∘ (fun x : SU N => x⁻¹)
        ∘ ⇑(extChartAt (𝓡 (nSU N)) g).symm) u
      = eSU N (suNLog N (g * expSU (-((eSU N).symm u)) * g⁻¹)) := by
    intro u
    rw [Function.comp_apply, Function.comp_apply, extChartAt_SU_symm_apply N,
      suChartAt_symm_apply N, extChartAt_SU_apply N, suChartAt_apply N]
    congr 1
    congr 1
    calc (g⁻¹)⁻¹ * ((g * expSU ((eSU N).symm u))⁻¹)
        = g * ((expSU ((eSU N).symm u))⁻¹ * g⁻¹) := by
          rw [inv_inv, mul_inv_rev]
      _ = g * (expSU (-((eSU N).symm u)) * g⁻¹) := by rw [expSU_inv N]
      _ = g * expSU (-((eSU N).symm u)) * g⁻¹ := (mul_assoc _ _ _).symm
  have hinner : ContDiffAt ℝ ω (fun u : EuclideanSpace ℝ (Fin (nSU N)) =>
      -((eSU N).symm u)) 0 :=
    ((eSU N).symm.contDiff.contDiffAt).neg
  have hcond : ((g * expSU (-((eSU N).symm 0)) * g⁻¹ : SU N) :
      Matrix (Fin N) (Fin N) ℂ) ∈ (expWchart N).target := by
    have hz : (eSU N).symm (0 : EuclideanSpace ℝ (Fin (nSU N))) = 0 := map_zero _
    rw [hz, neg_zero, expSU_zero]
    have h3 : (g * 1 * g⁻¹ : SU N) = 1 := by group
    rw [h3]
    exact one_mem_suChartV N
  have hsmooth : ContDiffAt ℝ ω
      (fun u : EuclideanSpace ℝ (Fin (nSU N)) =>
        eSU N (suNLog N (g * expSU (-((eSU N).symm u)) * g⁻¹)))
      (extChartAt (𝓡 (nSU N)) g g) := by
    have hpt : extChartAt (𝓡 (nSU N)) g g = 0 := by
      rw [extChartAt_SU_apply]
      exact suChartAt_self N g
    rw [hpt]
    show ContDiffAt ℝ ω
      ((fun X : suN N => eSU N (suNLog N (g * expSU X * g⁻¹))) ∘
        (fun u : EuclideanSpace ℝ (Fin (nSU N)) => -((eSU N).symm u))) 0
    exact ContDiffAt.comp 0 (coreOne N g g⁻¹ (-((eSU N).symm 0)) hcond) hinner
  refine ContDiffWithinAt.congr (𝕜 := ℝ) ?_ (fun u _ => hfun u) ?_
  exact hsmooth.contDiffWithinAt.mono (fun x _ => Set.mem_univ x)
  exact hfun (extChartAt (𝓡 (nSU N)) g g)

instance instLieGroupSUN (N : ℕ) :
    LieGroup (𝓡 (nSU N)) ω (SU N) := by
  have hmul : ContMDiffMul (𝓡 (nSU N)) ω (SU N) :=
    { toIsManifold := instIsManifoldSUN N
      contMDiff_mul := fun p => contMDiffAt_mul_SU N p }
  exact { toContMDiffMul := hmul,
          contMDiff_inv := fun g => contMDiffAt_inv_SU N g }

theorem sun_admits_lie_group (N : ℕ) :
    AdmitsLieGroupStructure (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
  admitsLieGroupStructure_of_lieGroup (n := nSU N)
end Manifold

end  -- noncomputable section

end Chunk6kPart4Manifold

/-- Standard Lie-theoretic theorem: For every `N ≥ 2`, the special unitary group `SU(N)`
is a compact, connected, non-abelian simple Lie group with finite center `Z/NZ`,
Lie algebra `su(N)`, and trace character of dimension `N ≥ 2`. -/
theorem sun_compactSimpleLieGroup (N : ℕ) [Fact (2 ≤ N)] :
    CompactSimpleLieGroup (SUN N) :=
  have hN : 2 ≤ N := Fact.out
  { toIsTopologicalGroup := sun_isTopologicalGroup N
    is_compact := sun_is_compact N
    is_connected := sun_isConnected N hN
    non_abelian := sun_non_abelian N hN
    normal_subgroups_central := sun_normal_subgroups_central N hN
    finite_center := sun_finite_center hN
    has_fundamental_character := sun_has_fundamental_character N hN
    admits_lie_group := sun_admits_lie_group N
    has_lie_algebra := sun_has_lie_algebra N hN }

attribute [instance] sun_compactSimpleLieGroup

/-- Canonical Specialization to $\mathrm{SU}(N)$ for any $N \ge 2$ -/
theorem yang_mills_sun_mass_gap (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      Curv.casimir_adjoint = N ∧
      HasMassGap (SUN N) ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(2)$ Pure Yang–Mills Gauge Theory -/
theorem yang_mills_su2_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU2)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU2 ℋ Curv),
      Curv.casimir_adjoint = 2 ∧
      HasMassGap SU2 ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(3)$ (Quantum Chromodynamics Gluon Sector) -/
theorem yang_mills_su3_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU3)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU3 ℋ Curv),
      Curv.casimir_adjoint = 3 ∧
      HasMassGap SU3 ℋ theory := by
  sorry

/-- Derivation of Canonical Specialization to $\mathrm{SU}(N)$ from Universal Existence -/
theorem yang_mills_sun_mass_gap_of_universal.{u} (N : ℕ) [Fact (2 ≤ N)]
    (h_univ : ∀ (G : Type) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G],
      ∃ (Curv : CurvaturePolynomialAlgebra G)
        (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
        (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
        (theory : WightmanQuantumYangMills G ℋ Curv),
        HasMassGap G ℋ theory) :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      HasMassGap (SUN N) ℋ theory :=
  h_univ (SUN N)

end DMYangMills
