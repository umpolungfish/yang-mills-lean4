module

import Mathlib
import Judge.DeepMindYangMills
import Imscribing.YangMills.ClayStatement
import Imscribing.YangMills.OSCompletion
import Imscribing.YangMills.ContinuumClosure

/-!
# Bridges between the Imscribing mass gap and the DeepMind statement layer

Bridge 1: a quadratic-form mass gap (`Δ·‖ψ‖² ≤ Re⟪ψ, Hψ⟫` on the vacuum-orthogonal
complement, with `H` symmetric) implies the operator-norm mass gap
(`Δ·‖ψ‖ ≤ ‖Hψ‖`) demanded by `YangMills.HasMassGap` in the DeepMind
formalization (google-deepmind/formal-conjectures PR #7636). The argument is
Cauchy-Schwarz and needs nothing else.
-/

namespace Judge.DeepMindBridges

open YangMills
open scoped InnerProductSpace

/-- **Bridge 1 (generic).** A symmetric Hamiltonian on a submodule whose
quadratic form dominates `Δ·‖ψ‖²` on the vacuum-orthogonal states dominates
`Δ·‖ψ‖` in operator norm on the same states. This is the first conjunct of
`YangMills.HasMassGap` (PR #7636) derived from the Imscribing
`HasStrictMassGap` shape. -/
theorem normGap_of_quadGap
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {D : Submodule ℂ ℋ} {Ω : ℋ} {Δ : ℝ} (H : D →ₗ[ℂ] ℋ)
    (hsymm : ∀ ψ φ : D, (inner ℂ (H ψ) (φ : ℋ) : ℂ) = inner ℂ (ψ : ℋ) (H φ))
    (hgap : ∀ ψ : D, inner ℂ Ω (ψ : ℋ) = (0 : ℂ) →
      Δ * ‖(ψ : ℋ)‖ ^ 2 ≤ (inner ℂ (ψ : ℋ) (H ψ)).re) :
    ∀ ψ : D, inner ℂ Ω (ψ : ℋ) = (0 : ℂ) → Δ * ‖(ψ : ℋ)‖ ≤ ‖H ψ‖ := by
  intro ψ horth
  by_cases hψ : (ψ : ℋ) = 0
  · rw [hψ]
    simp [norm_nonneg (H ψ)]
  · have h₁ := hgap ψ horth
    have h₂ : (inner ℂ (ψ : ℋ) (H ψ)).re ≤ ‖(ψ : ℋ)‖ * ‖H ψ‖ :=
      re_inner_le_norm (𝕜 := ℂ) (ψ : ℋ) (H ψ)
    have h₄ : 0 < ‖(ψ : ℋ)‖ := norm_pos_iff.mpr hψ
    nlinarith

/-- **Bridge 1 (specialization).** The Imscribing `HasStrictMassGap` on
`WightmanQFT4D` implies the operator-norm gap shape of DeepMind's
`HasMassGap` first conjunct, for the same Hamiltonian and vacuum. -/
theorem normGap_of_hasStrictMassGap (Q : Imscribing.YangMills.ClaySpec.WightmanQFT4D) {Δ : ℝ}
    (h : Imscribing.YangMills.ClaySpec.HasStrictMassGap Q Δ) :
    ∀ ψ : Q.hamDomain, ⟪Q.Ω, (ψ : Q.H)⟫_ℂ = (0 : ℂ) →
      Δ * ‖(ψ : Q.H)‖ ≤ ‖Q.H_op ψ‖ := by
  have hgap : ∀ ψ : Q.hamDomain, ⟪Q.Ω, (ψ : Q.H)⟫_ℂ = (0 : ℂ) →
      Δ * ‖(ψ : Q.H)‖ ^ 2 ≤ (⟪(ψ : Q.H), Q.H_op ψ⟫_ℂ).re := h.2.2
  exact normGap_of_quadGap Q.H_op (fun ψ φ => (Q.H_symm ψ φ).symm) hgap

/-! ### Bridge 2: the Hamiltonian of the reconstructed Wightman theory

`WightmanQFT4DStrict.IsHamiltonianPair` defines the Hamiltonian as a strong
right-derivative of the Euclidean contraction semigroup at `0`. The states
admitting such a derivative form a submodule, the derivative is linear and
symmetric on it, and DeepMind's norm-form spectral gap (conclusion [6] of
`osterwalder_schrader_reconstruction` in PR #7636) follows from Bridge 1. -/

section Bridge2

variable {Δ : ℝ} (W : WightmanQFT4DStrict Δ)

theorem isHamiltonianPair_zero : W.IsHamiltonianPair (0 : W.H) 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [map_zero]

theorem isHamiltonianPair_add {ψ₁ ψ₂ H₁ H₂ : W.H}
    (h₁ : W.IsHamiltonianPair ψ₁ H₁) (h₂ : W.IsHamiltonianPair ψ₂ H₂) :
    W.IsHamiltonianPair (ψ₁ + ψ₂) (H₁ + H₂) := by
  show Filter.Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((ψ₁ + ψ₂ : W.H) - W.T_E t (ψ₁ + ψ₂ : W.H)))
    _ _
  have hfun : (fun t : ℝ => (t : ℂ)⁻¹ • ((ψ₁ + ψ₂ : W.H) - W.T_E t (ψ₁ + ψ₂ : W.H)))
      = fun t : ℝ => (t : ℂ)⁻¹ • ((ψ₁ : W.H) - W.T_E t (ψ₁ : W.H))
          + (t : ℂ)⁻¹ • ((ψ₂ : W.H) - W.T_E t (ψ₂ : W.H)) := by
    funext t
    have h1 : (ψ₁ + ψ₂ : W.H) - (W.T_E t ψ₁ + W.T_E t ψ₂)
        = ((ψ₁ : W.H) - W.T_E t ψ₁) + ((ψ₂ : W.H) - W.T_E t ψ₂) := by
      rw [sub_add_eq_sub_sub]; abel
    rw [map_add, h1, smul_add]
  rw [hfun]
  exact h₁.add h₂

theorem isHamiltonianPair_smul {ψ Hψ : W.H} (c : ℂ) (h : W.IsHamiltonianPair ψ Hψ) :
    W.IsHamiltonianPair (c • ψ) (c • Hψ) := by
  show Filter.Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((c • ψ : W.H) - W.T_E t (c • ψ : W.H))) _ _
  have hfun : (fun t : ℝ => (t : ℂ)⁻¹ • ((c • ψ : W.H) - W.T_E t (c • ψ : W.H)))
      = fun t : ℝ => c • ((t : ℂ)⁻¹ • ((ψ : W.H) - W.T_E t (ψ : W.H))) := by
    funext t
    rw [map_smul, ← smul_sub, smul_comm]
  rw [hfun]
  exact h.const_smul c

/-- The states of the reconstructed Wightman theory on which the strong
derivative of `T_E` at `0` exists form a `ℂ`-submodule. -/
noncomputable def hamDomainOf : Submodule ℂ W.H where
  carrier := {ψ | ∃ Hψ, W.IsHamiltonianPair ψ Hψ}
  zero_mem' := ⟨0, isHamiltonianPair_zero W⟩
  add_mem' := by
    intro ψ φ hψ hφ
    exact ⟨Classical.choose hψ + Classical.choose hφ,
      isHamiltonianPair_add W (Classical.choose_spec hψ) (Classical.choose_spec hφ)⟩
  smul_mem' := by
    intro c ψ hψ
    exact ⟨c • Classical.choose hψ,
      isHamiltonianPair_smul W c (Classical.choose_spec hψ)⟩

/-- Uniqueness of the strong derivative: the Hamiltonian value is well defined. -/
theorem isHamiltonianPair_unique {ψ Hψ Hψ' : W.H}
    (h₁ : W.IsHamiltonianPair ψ Hψ) (h₂ : W.IsHamiltonianPair ψ Hψ') : Hψ = Hψ' :=
  tendsto_nhds_unique h₁ h₂

/-- The Hamiltonian of the reconstructed theory: the strong derivative of `T_E`
at `0`, as a `ℂ`-linear map on `hamDomainOf W`. -/
noncomputable def hamiltonianMap : hamDomainOf W →ₗ[ℂ] W.H where
  toFun ψ := Classical.choose ψ.2
  map_add' := by
    intro ψ φ
    refine isHamiltonianPair_unique W
      (Classical.choose_spec ((hamDomainOf W).add_mem ψ.2 φ.2)) ?_
    have := isHamiltonianPair_add W (Classical.choose_spec ψ.2) (Classical.choose_spec φ.2)
    simpa using this
  map_smul' := by
    intro c ψ
    refine isHamiltonianPair_unique W
      (Classical.choose_spec ((hamDomainOf W).smul_mem c ψ.2)) ?_
    have := isHamiltonianPair_smul W c (Classical.choose_spec ψ.2)
    simpa using this

theorem isHamiltonianPair_hamiltonianMap (ψ : hamDomainOf W) :
    W.IsHamiltonianPair (ψ : W.H) (hamiltonianMap W ψ) :=
  Classical.choose_spec ψ.2

/-- The Hamiltonian is symmetric on its domain (from self-adjointness of `T_E`). -/
theorem hamiltonianMap_symm (ψ φ : hamDomainOf W) :
    ⟪hamiltonianMap W ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), hamiltonianMap W φ⟫_ℂ := by
  have hψt : Filter.Tendsto
      (fun t : ℝ => ⟪(t : ℂ)⁻¹ • ((ψ : W.H) - W.T_E t (ψ : W.H)), (φ : W.H)⟫_ℂ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪hamiltonianMap W ψ, (φ : W.H)⟫_ℂ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp
      (isHamiltonianPair_hamiltonianMap W ψ)
  have hφt : Filter.Tendsto
      (fun t : ℝ => ⟪(ψ : W.H), (t : ℂ)⁻¹ • ((φ : W.H) - W.T_E t (φ : W.H))⟫_ℂ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪(ψ : W.H), hamiltonianMap W φ⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (isHamiltonianPair_hamiltonianMap W φ)
  have hev : (fun t : ℝ => ⟪(t : ℂ)⁻¹ • ((ψ : W.H) - W.T_E t (ψ : W.H)), (φ : W.H)⟫_ℂ)
      =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun t : ℝ => ⟪(ψ : W.H), (t : ℂ)⁻¹ • ((φ : W.H) - W.T_E t (φ : W.H))⟫_ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htre : ((t : ℂ)⁻¹ : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by push_cast; field_simp
    rw [inner_smul_left, inner_sub_left, W.T_E_sa t _ _ ht.le,
      inner_smul_right, inner_sub_right, htre, Complex.conj_ofReal]
  exact tendsto_nhds_unique_of_eventuallyEq hψt hφt hev

/-- **Bridge 2 (DeepMind conclusion [6], norm form).** For every state of the
reconstructed Wightman theory on which the Hamiltonian derivative exists and
which is orthogonal to the vacuum, the operator-norm gap holds:
`Δ·‖ψ‖ ≤ ‖Hψ‖`. This is exactly the shape of `YangMills.HasMassGap`'s first
conjunct in PR #7636, with `hamiltonianMap W` as the Hamiltonian. -/
theorem dmNormGap (ψ : hamDomainOf W) (horth : ⟪W.Ω_phys, (ψ : W.H)⟫_ℂ = (0 : ℂ)) :
    Δ * ‖(ψ : W.H)‖ ≤ ‖hamiltonianMap W ψ‖ := by
  exact normGap_of_quadGap (hamiltonianMap W) (hamiltonianMap_symm W)
    (fun ψ' horth' =>
      W.hamiltonian_gap_pair (isHamiltonianPair_hamiltonianMap W ψ')
        (by rw [← inner_conj_symm, horth', map_zero]))
    ψ horth

/-- The Hamiltonian does not annihilate any nonzero vacuum-orthogonal domain
state: if `Hψ = 0` the quadratic-form gap forces `ψ = 0`. -/
theorem hamiltonianMap_ne_zero_of_orth (ψ : hamDomainOf W)
    (horth : ⟪W.Ω_phys, (ψ : W.H)⟫_ℂ = (0 : ℂ)) (hne : (ψ : W.H) ≠ 0) :
    hamiltonianMap W ψ ≠ 0 := by
  intro h0
  have hgap := W.hamiltonian_gap_pair (isHamiltonianPair_hamiltonianMap W ψ)
    (by rw [← inner_conj_symm, horth, map_zero])
  rw [h0, inner_zero_right] at hgap
  have hpos : (0 : ℝ) < Δ * ‖(ψ : W.H)‖ ^ 2 := by
    have hΔ : (0 : ℝ) < Δ := W.Δ_pos
    have hsq : 0 < ‖(ψ : W.H)‖ ^ 2 := by
      have hnp := norm_pos_iff.mpr hne
      positivity
    nlinarith
  have hle : Δ * ‖(ψ : W.H)‖ ^ 2 ≤ 0 := by simpa using hgap
  exact absurd hle (not_le.mpr hpos)

/-- **Bridge 2b (DeepMind `HasMassGap` second conjunct).** Every nonzero
vacuum-orthogonal state of the derivative domain supplies the finite-energy
excitation demanded by the second conjunct of `YangMills.HasMassGap`
(PR #7636): with `M = ‖Hψ₀‖ / ‖ψ₀‖`, the excitation is nonzero, orthogonal,
and has `‖Hψ₀‖ ≤ M·‖ψ₀‖`. -/
theorem dmFiniteness (ψ₀ : hamDomainOf W)
    (horth : ⟪W.Ω_phys, (ψ₀ : W.H)⟫_ℂ = (0 : ℂ)) (hne : (ψ₀ : W.H) ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ‖hamiltonianMap W ψ₀‖ ≤ M * ‖(ψ₀ : W.H)‖ := by
  refine ⟨‖hamiltonianMap W ψ₀‖ / ‖(ψ₀ : W.H)‖, ?_, ?_⟩
  · have hnum : (0 : ℝ) < ‖hamiltonianMap W ψ₀‖ := by
      apply norm_pos_iff.mpr
      simpa using hamiltonianMap_ne_zero_of_orth W ψ₀ horth hne
    have hden : (0 : ℝ) < ‖(ψ₀ : W.H)‖ := norm_pos_iff.mpr hne
    positivity
  · field_simp
    exact le_rfl

/-- **Bridge 2 packaged.** Under the single excitation-inhabitance hypothesis
that the derivative domain contains a nonzero vacuum-orthogonal state, the
pair `(hamDomainOf W, hamiltonianMap W)` satisfies both conjuncts of
`YangMills.HasMassGap` (PR #7636) with `Δ = W.Δ_phys`: the norm gap on all
vacuum-orthogonal domain states, and a finite-energy excitation `ψ₀` with
`‖Hψ₀‖ ≤ M·‖ψ₀‖`. The remaining distance to the full DeepMind theorem is the
unconditional inhabitance of that excitation inside the reconstruction. -/
theorem dmHasMassGapConjuncts (ψ₀ : hamDomainOf W)
    (horth₀ : ⟪W.Ω_phys, (ψ₀ : W.H)⟫_ℂ = (0 : ℂ)) (hne₀ : (ψ₀ : W.H) ≠ 0) :
    ∃ Δ M : ℝ, 0 < Δ ∧ 0 < M ∧
      (∀ ψ : hamDomainOf W, ⟪W.Ω_phys, (ψ : W.H)⟫_ℂ = (0 : ℂ) →
        Δ * ‖(ψ : W.H)‖ ≤ ‖hamiltonianMap W ψ‖) ∧
      (⟪W.Ω_phys, (ψ₀ : W.H)⟫_ℂ = (0 : ℂ) ∧ (ψ₀ : W.H) ≠ 0 ∧
        ‖hamiltonianMap W ψ₀‖ ≤ M * ‖(ψ₀ : W.H)‖) := by
  obtain ⟨M, hMpos, hfin⟩ := dmFiniteness W ψ₀ horth₀ hne₀
  exact ⟨Δ, M, W.Δ_pos, hMpos, dmNormGap W,
    ⟨horth₀, hne₀, hfin⟩⟩

end Bridge2

end Judge.DeepMindBridges
