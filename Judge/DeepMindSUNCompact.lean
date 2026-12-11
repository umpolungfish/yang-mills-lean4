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
    ∃ (Lie : Type) (_ : LieRing Lie) (_ : LieAlgebra ℝ Lie) (_ : FiniteDimensional ℝ Lie)
      (_ : NormedAddCommGroup Lie) (_ : NormedSpace ℝ Lie) (_ : ContinuousSMul ℝ Lie)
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
