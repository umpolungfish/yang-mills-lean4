module

import Mathlib
import Judge.DeepMindPoincare
import Judge.DeepMindSemigroup

/-!
# Bridge 7: the joint derivative domain of the reconstructed theory

DeepMind's `WightmanQuantumYangMills` (PR #7636) carries the Hamiltonian and
the three momentum fields on ONE dense domain `D`. Bridges 2 and 6 built the
two unbounded fields of the reconstructed theory on separate derivative
domains: `hamDomainOf W` (strong derivative of the contraction semigroup
`T_E` at `0`) and `momDomain W` (strong derivatives of the Poincare
representation `W.U` along the three spatial axes). This file forms the joint
domain

    `jointDomain W = momDomain W ⊓ hamDomainOf W`,

restricts both generators to it, and packages every field requirement that is
provable unconditionally on the joint domain: linearity (by construction),
symmetry of both fields, DeepMind's Stone generator law for the momenta,
vacuum membership, vacuum annihilation of both fields, `vacuum_unique` for the
Hamiltonian kernel, the temporal spectral inequality, and the operator-norm
mass gap on vacuum-orthogonal states.

Open for the reconstruction, stated as explicit fields DeepMind additionally
demands: density of the joint domain, preservation of the joint domain by
both generators, mutual commutativity of the four generators, and the full
light-cone spectral condition for non-vacuum states.
-/

namespace Judge.DeepMindJointDomain

open scoped InnerProductSpace
open YangMills
open Judge.DeepMindBridges Judge.DeepMindPoincare Judge.DeepMindSemigroup

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- The joint derivative domain: the states of the reconstructed theory
carrying all three spatial momentum derivatives (Bridge 6) and the
Hamiltonian strong derivative (Bridge 2) simultaneously. -/
noncomputable def jointDomain : Submodule ℂ W.H :=
  momDomain W ⊓ hamDomainOf W

theorem jointDomain_mom_mem (ψ : jointDomain W) : (ψ : W.H) ∈ momDomain W :=
  (Submodule.mem_inf.mp ψ.2).1

theorem jointDomain_ham_mem (ψ : jointDomain W) : (ψ : W.H) ∈ hamDomainOf W :=
  (Submodule.mem_inf.mp ψ.2).2

/-- The vacuum as an element of the joint domain. -/
noncomputable def jointVacuum : jointDomain W :=
  ⟨W.Ω_phys, ⟨momDomain_vac_mem W, ⟨0, W.hamiltonian_vac⟩⟩⟩

theorem jointVacuum_val : (jointVacuum W : W.H) = W.Ω_phys := rfl

/-- The inclusion of the joint domain into the Hamiltonian domain. -/
noncomputable def jointToHam : jointDomain W →ₗ[ℂ] hamDomainOf W :=
  Submodule.inclusion (inf_le_right : jointDomain W ≤ hamDomainOf W)

theorem jointToHam_val (ψ : jointDomain W) : (jointToHam W ψ : W.H) = (ψ : W.H) := rfl

/-- The inclusion of the joint domain into the momentum domain. -/
noncomputable def jointToMom : jointDomain W →ₗ[ℂ] momDomain W :=
  Submodule.inclusion (inf_le_left : jointDomain W ≤ momDomain W)

theorem jointToMom_val (ψ : jointDomain W) : (jointToMom W ψ : W.H) = (ψ : W.H) := rfl

/-- The Hamiltonian of the reconstructed theory, restricted to the joint
domain. -/
noncomputable def jointHamiltonian : jointDomain W →ₗ[ℂ] W.H :=
  (hamiltonianMap W).comp (jointToHam W)

theorem jointHamiltonian_apply (ψ : jointDomain W) :
    jointHamiltonian W ψ = hamiltonianMap W (jointToHam W ψ) := rfl

/-- The spatial momentum fields of the reconstructed theory, restricted to
the joint domain. -/
noncomputable def jointMomentum (i : Fin 3) : jointDomain W →ₗ[ℂ] W.H :=
  (momMap W i).comp (jointToMom W)

theorem jointMomentum_apply (i : Fin 3) (ψ : jointDomain W) :
    jointMomentum W i ψ = momMap W i (jointToMom W ψ) := rfl

/-- Symmetry of the Hamiltonian on the joint domain. -/
theorem jointHamiltonian_symm (ψ φ : jointDomain W) :
    ⟪jointHamiltonian W ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), jointHamiltonian W φ⟫_ℂ :=
  hamiltonianMap_symm W (jointToHam W ψ) (jointToHam W φ)

/-- Symmetry of each momentum field on the joint domain. -/
theorem jointMomentum_symm (i : Fin 3) (ψ φ : jointDomain W) :
    ⟪jointMomentum W i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), jointMomentum W i φ⟫_ℂ :=
  momMap_symm W i (jointToMom W ψ) (jointToMom W φ)

/-- DeepMind's Stone generator law for the momenta on the joint domain. -/
theorem jointMomentum_generator (i : Fin 3) (ψ : jointDomain W) :
    HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
      (Complex.I • jointMomentum W i ψ) 0 :=
  momMap_generator W i (jointToMom W ψ)

/-- The Hamiltonian annihilates the vacuum on the joint domain. -/
theorem jointHamiltonian_vacuum : jointHamiltonian W (jointVacuum W) = 0 :=
  hamiltonianMap_vacuum W (jointToHam W (jointVacuum W)) rfl

/-- Each momentum field annihilates the vacuum on the joint domain. -/
theorem jointMomentum_vacuum (i : Fin 3) : jointMomentum W i (jointVacuum W) = 0 :=
  momMap_vacuum W i (jointToMom W (jointVacuum W)) rfl

/-- DeepMind's `vacuum_unique` field for the joint pair: the kernel of the
restricted Hamiltonian is the vacuum line. -/
theorem jointVacuumUnique (ψ : jointDomain W) (h0 : jointHamiltonian W ψ = 0) :
    ∃ c : ℂ, (ψ : W.H) = c • W.Ω_phys :=
  dmVacuumUnique W (jointToHam W ψ) h0

/-- The temporal spectral inequality on the joint domain. -/
theorem jointEnergyNonneg (ψ : jointDomain W) :
    0 ≤ (inner ℂ (ψ : W.H) (jointHamiltonian W ψ)).re :=
  dmEnergyNonneg W (jointToHam W ψ)

/-- The operator-norm mass gap on vacuum-orthogonal states of the joint
domain. -/
theorem jointNormGap (ψ : jointDomain W)
    (horth : ⟪W.Ω_phys, (ψ : W.H)⟫_ℂ = (0 : ℂ)) :
    Δ * ‖(ψ : W.H)‖ ≤ ‖jointHamiltonian W ψ‖ :=
  dmNormGap W (jointToHam W ψ) horth

/-- **Bridge 7 (joint domain package, unconditional).** On the single joint
domain `momDomain W ⊓ hamDomainOf W` the reconstructed theory supplies both
DeepMind translation-generator fields simultaneously: a linear Hamiltonian
and three linear momentum fields, all symmetric, the momenta satisfying
DeepMind's Stone generator law for the Poincare representation `W.U`, all
four annihilating the vacuum, the Hamiltonian kernel equal to the vacuum
line, and the temporal spectral inequality holding on every joint state. What
DeepMind additionally demands and the reconstruction does not yet supply:
density of the joint domain, preservation of the joint domain by the
generators, mutual commutativity of the four generators, and the full
light-cone spectral condition for non-vacuum states. -/
theorem dmJointFields_strict :
    ∃ H : jointDomain W →ₗ[ℂ] W.H,
      ∃ P : Fin 3 → (jointDomain W →ₗ[ℂ] W.H),
        (∀ ψ φ : jointDomain W,
          ⟪H ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), H φ⟫_ℂ) ∧
        (∀ (i : Fin 3) (ψ φ : jointDomain W),
          ⟪P i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), P i φ⟫_ℂ) ∧
        (∀ (i : Fin 3) (ψ : jointDomain W),
          HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
            (Complex.I • P i ψ) 0) ∧
        H (jointVacuum W) = 0 ∧
        (∀ i : Fin 3, P i (jointVacuum W) = 0) ∧
        (∀ ψ : jointDomain W, H ψ = 0 → ∃ c : ℂ, (ψ : W.H) = c • W.Ω_phys) ∧
        (∀ ψ : jointDomain W, 0 ≤ (inner ℂ (ψ : W.H) (H ψ)).re) :=
  ⟨jointHamiltonian W, jointMomentum W, jointHamiltonian_symm W, jointMomentum_symm W,
    jointMomentum_generator W, jointHamiltonian_vacuum W, jointMomentum_vacuum W,
    jointVacuumUnique W, jointEnergyNonneg W⟩

end Judge.DeepMindJointDomain
