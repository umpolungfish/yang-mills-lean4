module

import Mathlib
import Judge.DeepMindBridges
import Judge.DeepMindSpectral

/-!
# Bridge 5: the reconstructed Hamiltonian against DeepMind's field requirements

Bridge 2 (`Judge/DeepMindBridges.lean`) constructs the Hamiltonian of the
reconstructed theory as the strong right-derivative of the Euclidean
contraction semigroup `T_E` at `0`, on the submodule `hamDomainOf W` where
that derivative exists, with the norm gap on vacuum-orthogonal states
(DeepMind conclusion [6]). This file completes the unconditional comparison
of that data with DeepMind's `WightmanQuantumYangMills` field requirements:

* `hamiltonianMap_vacuum`: the vacuum is annihilated (`T_E_vac` plus
  uniqueness of the strong derivative).
* `dmEnergyNonneg`: the temporal half of DeepMind's `spectral_condition`
  (Bridge 4's `hE`) holds unconditionally for every state of `hamDomainOf W`:
  `0 ≤ (⟪ψ, Hψ⟫).re`, in fact the vacuum-orthogonal part satisfies the
  quadratic-form gap `Δ_phys ‖ψ⊥‖² ≤ (⟪ψ⊥, Hψ⊥⟫).re` where
  `ψ⊥ = ψ - ⟪Ω,ψ⟫Ω` is the vacuum-orthogonal part. The proof decomposes
  orthogonally against `Ω`, uses `HΩ = 0` and symmetry to move the inner
  product onto the orthogonal part, and applies `hamiltonian_gap_pair`.
* `dmVacuumUnique`: DeepMind's `vacuum_unique` field (`ker H ∩ D = ℂΩ`) for
  the reconstruction pair, from the gap and `HΩ = 0`.
* `dmSpectralCondition_of_strict`: with any spatial field data and the cone
  inequality, DeepMind's full spectral condition holds for the pair
  `(hamDomainOf W, hamiltonianMap W)`; the temporal input is now
  unconditional, only the cone inequality remains open.

Still open for the reconstruction: the spatial momentum fields (Stone
derivative of the Poincaré translation representation `W.U`), domain density
and domain preservation of the generator, and the cone inequality.
-/

namespace Judge.DeepMindSemigroup

open scoped InnerProductSpace
open DMYangMills
open Judge.DeepMindBridges Judge.DeepMindSpectral

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- The vacuum, as a state of the derivative domain (witness `hamiltonian_vac`). -/
noncomputable def vacuumState : hamDomainOf W :=
  ⟨W.Ω_phys, ⟨0, W.hamiltonian_vac⟩⟩

theorem vacuumState_val : (vacuumState W : W.H) = W.Ω_phys := rfl

/-- The vacuum-orthogonal part of a domain state, still in the domain. -/
noncomputable def vacOrth (ψ : hamDomainOf W) : hamDomainOf W :=
  ψ - inner ℂ W.Ω_phys (ψ : W.H) • vacuumState W

theorem vacOrth_val (ψ : hamDomainOf W) :
    (vacOrth W ψ : W.H)
      = (ψ : W.H) - inner ℂ W.Ω_phys (ψ : W.H) • W.Ω_phys := by
  simp [vacOrth, vacuumState_val]

/-- The vacuum-orthogonal part is orthogonal to the vacuum. -/
theorem vacOrth_inner_vac (ψ : hamDomainOf W) :
    inner ℂ (vacOrth W ψ : W.H) W.Ω_phys = (0 : ℂ) := by
  rw [vacOrth_val, inner_sub_left, inner_smul_left]
  have hc : (starRingEnd ℂ) (inner ℂ W.Ω_phys (ψ : W.H))
      = inner ℂ (ψ : W.H) W.Ω_phys := by
    rw [inner_conj_symm]
  rw [hc, inner_self_eq_norm_sq_to_K, W.Ω_unit]
  norm_num

/-- The vacuum-orthogonal part is orthogonal to the vacuum, other slot. -/
theorem vacOrth_inner_vac' (ψ : hamDomainOf W) :
    inner ℂ W.Ω_phys (vacOrth W ψ : W.H) = (0 : ℂ) := by
  rw [← inner_conj_symm, vacOrth_inner_vac W ψ, map_zero]

/-- **Bridge 5 (vacuum annihilation).** The reconstructed Hamiltonian
annihilates the vacuum: `hamiltonianMap W Ω = 0`, from `T_E_vac` and
uniqueness of the strong right-derivative. -/
theorem hamiltonianMap_vacuum (Ωdom : hamDomainOf W)
    (hΩ : (Ωdom : W.H) = W.Ω_phys) : hamiltonianMap W Ωdom = 0 := by
  refine isHamiltonianPair_unique W (isHamiltonianPair_hamiltonianMap W Ωdom) ?_
  rw [hΩ]
  exact W.hamiltonian_vac

/-- **Bridge 5 (temporal spectral inequality, unconditional).** For every
state of the derivative domain of the reconstructed theory,
`0 ≤ (⟪ψ, Hψ⟫).re`; the vacuum-orthogonal part satisfies the quadratic-form
gap `Δ_phys ‖ψ⊥‖² ≤ (⟪ψ, Hψ⟫).re`, and the vacuum-parallel part contributes
nothing because `HΩ = 0` and `H` is symmetric. This is the temporal conjunct
`hE` of Bridge 4's packaging of DeepMind's spectral condition. -/
theorem dmEnergyNonneg (ψ : hamDomainOf W) :
    0 ≤ (inner ℂ (ψ : W.H) (hamiltonianMap W ψ)).re := by
  have hHvac : hamiltonianMap W (vacuumState W) = 0 :=
    hamiltonianMap_vacuum W (vacuumState W) rfl
  have hHorth : hamiltonianMap W (vacOrth W ψ) = hamiltonianMap W ψ := by
    rw [vacOrth, map_sub, map_smul, hHvac]
    simp
  have hmove : inner ℂ (ψ : W.H) (hamiltonianMap W ψ)
      = inner ℂ (vacOrth W ψ : W.H) (hamiltonianMap W (vacOrth W ψ)) := by
    have hv : (ψ : W.H)
        = inner ℂ W.Ω_phys (ψ : W.H) • W.Ω_phys + (vacOrth W ψ : W.H) := by
      rw [vacOrth_val]; abel
    have h0 : inner ℂ W.Ω_phys (hamiltonianMap W (vacOrth W ψ)) = (0 : ℂ) := by
      have hs := hamiltonianMap_symm W (vacuumState W) (vacOrth W ψ)
      have h1 : inner ℂ (hamiltonianMap W (vacuumState W))
          ((vacOrth W ψ : W.H)) = (0 : ℂ) := by
        rw [hHvac, inner_zero_left]
      rw [hs] at h1
      exact h1
    rw [hv, ← hHorth, inner_add_left, inner_smul_left, h0]
    simp
  have hgap := W.hamiltonian_gap_pair (isHamiltonianPair_hamiltonianMap W (vacOrth W ψ))
    (vacOrth_inner_vac W ψ)
  rw [← hmove] at hgap
  have hΔ : (0 : ℝ) ≤ Δ := W.Δ_pos.le
  have hnorm : (0 : ℝ) ≤ Δ * ‖(vacOrth W ψ : W.H)‖ ^ 2 := by positivity
  linarith

/-- **Bridge 5 (DeepMind `vacuum_unique`).** The kernel of the reconstructed
Hamiltonian on its domain is exactly the vacuum line: if `Hψ = 0` then
`ψ = c Ω` for some scalar `c`. This is DeepMind's `vacuum_unique` field for
the pair `(hamDomainOf W, hamiltonianMap W)`, unconditionally. -/
theorem dmVacuumUnique (ψ : hamDomainOf W) (h0 : hamiltonianMap W ψ = 0) :
    ∃ c : ℂ, (ψ : W.H) = c • W.Ω_phys := by
  by_cases horth : (vacOrth W ψ : W.H) = 0
  · refine ⟨inner ℂ W.Ω_phys (ψ : W.H), ?_⟩
    have hdiff : (ψ : W.H) - inner ℂ W.Ω_phys (ψ : W.H) • W.Ω_phys
        = (vacOrth W ψ : W.H) := vacOrth_val W ψ
    rw [horth] at hdiff
    rwa [sub_eq_zero] at hdiff
  · exfalso
    have hHorth : hamiltonianMap W (vacOrth W ψ) = 0 := by
      simp only [vacOrth, map_sub, map_smul, hamiltonianMap_vacuum W (vacuumState W) rfl,
        h0, smul_zero, sub_zero]
    exact absurd hHorth
      (hamiltonianMap_ne_zero_of_orth W (vacOrth W ψ) (vacOrth_inner_vac' W ψ) horth)

/-- **Bridge 5 (spectral condition for the reconstruction pair).** With any
spatial field data `P` satisfying the cone inequality, DeepMind's
`spectral_condition` holds verbatim for `(hamDomainOf W, hamiltonianMap W)`:
the temporal inequality is supplied unconditionally by `dmEnergyNonneg`.
Only the cone inequality for non-vacuum states remains open. -/
theorem dmSpectralCondition_of_strict
    (P : Fin 3 → (hamDomainOf W →ₗ[ℂ] W.H))
    (hcone : ∀ ψ : hamDomainOf W,
      (inner ℂ (ψ : W.H) (hamiltonianMap W ψ)).re ^ 2
        ≥ (inner ℂ (ψ : W.H) (P 0 ψ)).re ^ 2
          + (inner ℂ (ψ : W.H) (P 1 ψ)).re ^ 2
          + (inner ℂ (ψ : W.H) (P 2 ψ)).re ^ 2)
    (ψ : hamDomainOf W) :
    ofCoords
      ![(inner ℂ (ψ : W.H) (hamiltonianMap W ψ)).re,
        (inner ℂ (ψ : W.H) (P 0 ψ)).re,
        (inner ℂ (ψ : W.H) (P 1 ψ)).re,
        (inner ℂ (ψ : W.H) (P 2 ψ)).re]
      ∈ ClosedForwardLightCone :=
  dmSpectralCondition_of_scalar (hamiltonianMap W) P
    (fun ψ' => dmEnergyNonneg W ψ') hcone ψ

end Judge.DeepMindSemigroup
