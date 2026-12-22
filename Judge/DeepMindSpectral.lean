module

import Mathlib
import Judge.DeepMindYangMills
import Judge.DeepMindMomentum

/-!
# Bridge 4: DeepMind's spectral condition as scalar inequalities

DeepMind's `WightmanQuantumYangMills` (PR #7636) demands the relativistic
spectral condition in expectation form: for every state `ψ` of the domain, the
4-vector of expectation values `(⟪ψ, Hψ⟫.re, ⟪ψ, P i ψ⟫.re)` lies in the
closed forward light cone `V̄₊ = {p | 0 ≤ p⁰ ∧ 0 ≤ η(p,p)}`.

This file packages that condition into two scalar inequalities per state:

* the temporal inequality `0 ≤ ⟪ψ, Hψ⟫.re` (the energy expectation is
  nonnegative — this is exactly the `H_nonneg` shape of the Imscribing
  `WightmanQFT4D`), and
* the cone inequality `⟪ψ, Hψ⟫.re² ≥ Σᵢ ⟪ψ, P i ψ⟫.re²` (the expectation
  4-vector is timelike or null), which is the joint-spectrality input.

`dmSpectralCondition_of_scalar` shows DeepMind's spectral condition follows
from the two inequalities, with the cone membership computed coordinate-wise
from the definitions. `dmSpectralCondition_vacuum` discharges the condition at
the vacuum state unconditionally from the bounded-generator instantiation of
Bridge 3: both the Hamiltonian and each momentum annihilate `Ω`, so the
expectation 4-vector at `Ω` is the origin, which lies in the closed cone.
-/

namespace Judge.DeepMindSpectral

open DMYangMills Judge.DeepMindMomentum
open scoped InnerProductSpace

/-- Coordinate round-trip for the DeepMind spacetime model. -/
lemma toCoords_ofCoords (v : Fin 4 → ℝ) :
    DMYangMills.toCoords (DMYangMills.ofCoords v) = v :=
  Equiv.apply_symm_apply _ v

/-- The Minkowski inner product of two coordinate 4-vectors, computed
component-wise. -/
lemma minkowskiInner_vec4 (a b c d a' b' c' d' : ℝ) :
    minkowskiInner (vec4 a b c d) (vec4 a' b' c' d')
      = a * a' - (b * b' + c * c' + d * d') := by
  have h1 : toCoords (vec4 a b c d) = ![a, b, c, d] := toCoords_ofCoords _
  have h2 : toCoords (vec4 a' b' c' d') = ![a', b', c', d'] := toCoords_ofCoords _
  simp only [minkowskiInner, h1, h2]
  simp

/-- Closed forward light cone membership for a coordinate 4-vector, as two
scalar inequalities: nonnegative time component and nonspacelike norm. -/
lemma mem_closedForwardLightCone_vec4 (E p₀ p₁ p₂ : ℝ) :
    vec4 E p₀ p₁ p₂ ∈ ClosedForwardLightCone
      ↔ (0 : ℝ) ≤ E ∧ 0 ≤ E * E - (p₀ * p₀ + p₁ * p₁ + p₂ * p₂) := by
  constructor
  · intro h
    obtain ⟨ht, hn⟩ := h
    exact ⟨ht, by
      have := minkowskiInner_vec4 E p₀ p₁ p₂ E p₀ p₁ p₂
      rw [this] at hn
      linarith⟩
  · intro h
    obtain ⟨ht, hn⟩ := h
    refine ⟨ht, ?_⟩
    have := minkowskiInner_vec4 E p₀ p₁ p₂ E p₀ p₁ p₂
    rw [this]
    linarith

/-- **Bridge 4 (spectral condition from scalar data).** If every state's
energy expectation is nonnegative and its expectation 4-vector satisfies the
cone inequality, DeepMind's spectral condition holds verbatim. -/
theorem dmSpectralCondition_of_scalar
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {D : Submodule ℂ ℋ}
    (H : D →ₗ[ℂ] ℋ) (P : Fin 3 → (D →ₗ[ℂ] ℋ))
    (hE : ∀ ψ : D, (0 : ℝ) ≤ (inner ℂ (ψ : ℋ) (H ψ)).re)
    (hcone : ∀ ψ : D,
      (inner ℂ (ψ : ℋ) (H ψ)).re ^ 2
        ≥ (inner ℂ (ψ : ℋ) (P 0 ψ)).re ^ 2
          + (inner ℂ (ψ : ℋ) (P 1 ψ)).re ^ 2
          + (inner ℂ (ψ : ℋ) (P 2 ψ)).re ^ 2)
    (ψ : D) :
    ofCoords
      ![(inner ℂ (ψ : ℋ) (H ψ)).re, (inner ℂ (ψ : ℋ) (P 0 ψ)).re,
        (inner ℂ (ψ : ℋ) (P 1 ψ)).re, (inner ℂ (ψ : ℋ) (P 2 ψ)).re]
      ∈ ClosedForwardLightCone := by
  have hcoord : toCoords (ofCoords
      ![(inner ℂ (ψ : ℋ) (H ψ)).re, (inner ℂ (ψ : ℋ) (P 0 ψ)).re,
        (inner ℂ (ψ : ℋ) (P 1 ψ)).re, (inner ℂ (ψ : ℋ) (P 2 ψ)).re])
      = ![(inner ℂ (ψ : ℋ) (H ψ)).re, (inner ℂ (ψ : ℋ) (P 0 ψ)).re,
        (inner ℂ (ψ : ℋ) (P 1 ψ)).re, (inner ℂ (ψ : ℋ) (P 2 ψ)).re] :=
    toCoords_ofCoords _
  have hv : ofCoords
      ![(inner ℂ (ψ : ℋ) (H ψ)).re, (inner ℂ (ψ : ℋ) (P 0 ψ)).re,
        (inner ℂ (ψ : ℋ) (P 1 ψ)).re, (inner ℂ (ψ : ℋ) (P 2 ψ)).re]
      = vec4 (inner ℂ (ψ : ℋ) (H ψ)).re (inner ℂ (ψ : ℋ) (P 0 ψ)).re
          (inner ℂ (ψ : ℋ) (P 1 ψ)).re (inner ℂ (ψ : ℋ) (P 2 ψ)).re := rfl
  rw [hv]
  rw [mem_closedForwardLightCone_vec4]
  refine ⟨hE ψ, ?_⟩
  have hc := hcone ψ
  nlinarith

/-- **Bridge 4 (vacuum case, unconditional).** For the bounded-generator
instantiation of Bridge 3, DeepMind's spectral condition holds at the vacuum
state: both the Hamiltonian and each momentum annihilate `Ω`, so the
expectation 4-vector at `Ω` is the origin, which lies in the closed cone. -/
theorem dmSpectralCondition_vacuum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : Fin 3 → (E →L[ℂ] E))
    (h_symm : ∀ (i : Fin 3) (x y : E), ⟪x, A i y⟫_ℂ = ⟪A i x, y⟫_ℂ)
    (A₀ : E →L[ℂ] E) (h_symm₀ : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (Ω : E) (hΩ : ∀ i : Fin 3, A i Ω = 0) (hΩ₀ : A₀ Ω = 0) :
    ∃ Momentum : Fin 3 → ((⊤ : Submodule ℂ E) →ₗ[ℂ] E),
    ∃ Ham : (⊤ : Submodule ℂ E) →ₗ[ℂ] E,
      ofCoords
        ![(inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
            (Ham ⟨Ω, Submodule.mem_top⟩)).re,
          (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
            (Momentum 0 ⟨Ω, Submodule.mem_top⟩)).re,
          (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
            (Momentum 1 ⟨Ω, Submodule.mem_top⟩)).re,
          (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
            (Momentum 2 ⟨Ω, Submodule.mem_top⟩)).re]
        ∈ ClosedForwardLightCone := by
  obtain ⟨Momentum, -, -, -, hMvac⟩ := dmMomentumOfBounded A h_symm Ω hΩ
  obtain ⟨Ham, -, -, -, hHvac⟩ := dmHamiltonianOfBounded A₀ h_symm₀ Ω hΩ₀
  refine ⟨Momentum, Ham, ?_⟩
  have hE : (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
      (Ham ⟨Ω, Submodule.mem_top⟩)).re = 0 := by
    simp [hHvac]
  have hP : ∀ i : Fin 3,
      (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
        (Momentum i ⟨Ω, Submodule.mem_top⟩)).re = 0 := by
    intro i
    simp [hMvac i]
  have hv : ofCoords
      ![(inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
          (Ham ⟨Ω, Submodule.mem_top⟩)).re,
        (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
          (Momentum 0 ⟨Ω, Submodule.mem_top⟩)).re,
        (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
          (Momentum 1 ⟨Ω, Submodule.mem_top⟩)).re,
        (inner ℂ ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E)
          (Momentum 2 ⟨Ω, Submodule.mem_top⟩)).re]
      = vec4 0 0 0 0 := by
    simp only [hE, hP]
    rfl
  rw [hv]
  rw [mem_closedForwardLightCone_vec4]
  exact ⟨by norm_num, by norm_num⟩

end Judge.DeepMindSpectral
