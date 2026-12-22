module

import Imscribing.YangMills.NelsonStoneGeneratorDerivative

/-!
# Euclidean Skew Generator → Minkowski Boost Unitary Group Bridge

Wick rotation at the generator level: a skew-symmetric Euclidean generator
`J_euc` with a dense uniformly-analytic invariant core produces the Minkowski
boost generator `K = i J_euc` (symmetric by
`euclidean_skew_to_minkowski_boost_symm`), to which Nelson's global unitary
group theorem applies. `boostUnitaryOfEuclideanSkew` packages the resulting
1-parameter unitary group together with vacuum invariance.
-/

noncomputable section

namespace Imscribing.YangMills.BoostGeneratorBridge

open scoped InnerProductSpace
open Imscribing.YangMills.AnalyticVectorExp
open Imscribing.YangMills.PoincareNelson
open Imscribing.YangMills.PoincareUnitary
open Imscribing.YangMills.NelsonStoneDeriv

lemma iterA_smul_I
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (J : D →ₗ[ℂ] H) (hJ : ∀ ψ : D, J ψ ∈ D)
    (hK : ∀ ψ : D, (Complex.I • J) ψ ∈ D := fun ψ => D.smul_mem Complex.I (hJ ψ)) :
    ∀ (n : ℕ) (ψ : D),
      iterA D (Complex.I • J) hK n ψ = (Complex.I ^ n) • iterA D J hJ n ψ
  | 0, ψ => by rw [iterA_zero, iterA_zero, pow_zero, one_smul]
  | n + 1, ψ => by
      apply Subtype.ext
      rw [iterA_succ, Submodule.coe_smul, iterA_succ,
        iterA_smul_I D J hJ hK n ψ, LinearMap.smul_apply, map_smul, smul_smul, pow_succ']

/-- Analytic vectors for a Euclidean generator `J` remain analytic vectors
    for the Wick-rotated Minkowski boost generator `K = i • J` with the same radius `r`. -/
theorem isAnalyticVector_smul_I
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (J : D →ₗ[ℂ] H) (hJ : ∀ ψ : D, J ψ ∈ D)
    {ψ : D} {r : ℝ} (hψ : IsAnalyticVector D J hJ ψ r) :
    IsAnalyticVector D (Complex.I • J) (fun φ => D.smul_mem Complex.I (hJ φ)) ψ r := by
  rcases hψ with ⟨hr, M, hM, hbd⟩
  refine ⟨hr, M, hM, fun n => ?_⟩
  have hco : ((iterA D (Complex.I • J) (fun φ => D.smul_mem Complex.I (hJ φ)) n ψ : D) : H) =
      (Complex.I ^ n) • ((iterA D J hJ n ψ : D) : H) := by
    rw [iterA_smul_I D J hJ]
    rfl
  rw [hco, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact hbd n

/-- **Euclidean Skew Generator → Global Minkowski Boost Unitary Group:**
    Takes any skew-symmetric Euclidean rotation generator `J_euc` preserving a dense
    analytic-vector core `D` and annihilating `Ω ∈ D`, and produces a 1-parameter
    unitary group `U : ℝ → H →ₗᵢ[ℂ] H` fixing `Ω` for all `t : ℝ`. -/
noncomputable def boostUnitaryOfEuclideanSkew
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (h_dense : Dense (D : Set H))
    (J_euc : D →ₗ[ℂ] H) (hJ_mem : ∀ ψ : D, J_euc ψ ∈ D)
    (h_skew : ∀ ψ φ : D, ⟪(ψ : H), J_euc φ⟫_ℂ = -⟪J_euc ψ, (φ : H)⟫_ℂ)
    {r : ℝ} (hr : 0 < r) (h_unif : ∀ ψ : D, IsAnalyticVector D J_euc hJ_mem ψ r)
    (Ω : D) (hJΩ : J_euc Ω = 0) :
    { U : ℝ → H →ₗᵢ[ℂ] H //
      U 0 = LinearIsometry.id ∧
      (∀ s t : ℝ, ∀ x : H, U (s + t) x = U s (U t x)) ∧
      (∀ t : ℝ, U t (Ω : H) = (Ω : H)) } := by
  let K : D →ₗ[ℂ] H := Complex.I • J_euc
  let hK_mem : ∀ ψ : D, K ψ ∈ D := fun ψ => D.smul_mem Complex.I (hJ_mem ψ)
  have hK_symm : ∀ ψ φ : D, ⟪(ψ : H), K φ⟫_ℂ = ⟪K ψ, (φ : H)⟫_ℂ :=
    euclidean_skew_to_minkowski_boost_symm D J_euc h_skew
  have hK_unif : ∀ ψ : D, IsAnalyticVector D K hK_mem ψ r :=
    fun ψ => isAnalyticVector_smul_I D J_euc hJ_mem (h_unif ψ)
  have hKΩ : K Ω = 0 := by
    dsimp [K]
    simp [hJΩ]
  let g := nelson_global_unitary_group D h_dense K hK_mem hK_symm hr hK_unif
  refine ⟨g.1, g.2.1, g.2.2.1, ?_⟩
  exact nelson_unitary_fixes_vacuum D h_dense K hK_mem hK_symm hr hK_unif Ω hKΩ

end Imscribing.YangMills.BoostGeneratorBridge

#print axioms Imscribing.YangMills.BoostGeneratorBridge.iterA_smul_I
#print axioms Imscribing.YangMills.BoostGeneratorBridge.isAnalyticVector_smul_I
