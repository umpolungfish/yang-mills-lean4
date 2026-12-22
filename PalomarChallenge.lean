module
/-
Palomar Challenge: exact constrained Choi factorization for the η spectral weld.

The constrained positive spectral factorization equation
  C_η ≥ 0,  (E_ηᵀ ⊗ I) C_η (E_ηᵀ ⊗ I)ᴴ = (I ⊗ T_W) C_η (I ⊗ T_W)
is equivalent to superoperator covariance Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W
for Hermitian T_W. This module states the equivalence against Mathlib alone;
the proof is supplied by PalomarSolution.
-/
public import Mathlib

@[expose] public section

namespace Palomar.EtaChoi

open Matrix
open scoped ComplexOrder BigOperators

noncomputable section Definitions

variable {d h m : ℕ}

/-- Completely positive map in Kraus form `Φ(X) = ∑_α K_α X K_αᴴ`. -/
def krausChannel (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  ∑ α : Fin m, K α * X * (K α)ᴴ

/-- Choi matrix `C_{ia, jb} = Φ(|e_i⟩⟨e_j|)_{a, b}`. -/
def choiOfChannel (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin h) (Fin h) ℂ) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Superoperator transfer covariance `Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W`. -/
def IsCovariant (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin h) (Fin h) ℂ) : Prop :=
  ∀ X : Matrix (Fin d) (Fin d) ℂ, Φ (Eη * X * Eηᴴ) = TW * Φ X * TW

/-- Linear Choi covariance residual:
    `(E_ηᵀ ⊗ I) C (E_ηᵀ ⊗ I)ᴴ - (I ⊗ T_W) C (I ⊗ T_W)ᴴ`. -/
def choiCovConstraint (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  let L := Matrix.kroneckerMap (· * ·) Eη.transpose (1 : Matrix (Fin h) (Fin h) ℂ)
  let R := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d) (Fin d) ℂ) TW
  L * C * Lᴴ - R * C * Rᴴ

/-- Exact equivalence between the Choi linear covariance equation and
    superoperator covariance `Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W` for Hermitian `T_W`. -/
theorem choiCovConstraint_eq_zero_iff
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ) :
    choiCovConstraint TW Eη (choiOfChannel Φ) = 0 ↔ IsCovariant TW Eη Φ := by
  sorry

end Definitions

end Palomar.EtaChoi
