module

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Judge.Hilbert12Bridge

/-!
  Judge/Hilbert12Emptiness.lean
  Empty audit for the superseded ring-domain Hilbert 12 contract.

  `Judge/Hilbert12Bridge.lean` now types `artinMap` on the adele unit group
  `(AdeleRing (𝓞 K) K)ˣ`. The zero obstruction in this file therefore does
  not apply to the current `Hilbert12Contract` or `ShtukaReconstructionCore`.

  This file formalizes the old formulation with
  `artinMap : AdeleRing (𝓞 K) K → Gal(K̄/K)`. Since `0 * a = 0`, a
  multiplicative map from that ring into a group is trivial. Stage-5
  surjectivity then forces every ray field to be `⊥`, contradicting
  cofinality over a cyclotomic extension of degree at least two.
-/

namespace Judge.Hilbert12Bridge

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The superseded contract obtained from `Hilbert12Contract` by typing
`artinMap` on the adele ring rather than on its unit group. This is the
formulation proved empty below. -/
structure LegacyRingHilbert12Contract (K : Type*) [Field K] [NumberField K] where
  Modulus : Type*
  Cycle : Modulus → Type*
  Phi : (m : Modulus) → Cycle m → AlgebraicClosure K
  frobShift :
    NumberField.AdeleRing (𝓞 K) K → (Σ m : Modulus, Cycle m) → (Σ m : Modulus, Cycle m)
  rayField : Modulus → IntermediateField K (AlgebraicClosure K)
  rayField_eq_adjoin :
    ∀ m, rayField m = IntermediateField.adjoin K { z | ∃ γ : Cycle m, z = Phi m γ }
  rayField_abelian : ∀ m, IsFiniteAbelianExtension K (rayField m)
  abelian_exhaustion :
    ∀ L : IntermediateField K (AlgebraicClosure K),
      IsFiniteAbelianExtension K L → ∃ m : Modulus, L ≤ rayField m
  artinMap : NumberField.AdeleRing (𝓞 K) K → (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  artinMap_mul : ∀ a b, artinMap (a * b) = artinMap a * artinMap b
  artinMap_one : artinMap 1 = 1
  artinMap_surjective_on_ray :
    ∀ (m : Modulus) (σ : rayField m ≃ₐ[K] rayField m),
      ∃ a : NumberField.AdeleRing (𝓞 K) K,
        ∀ (γ : Cycle m),
          artinMap a (Phi m γ) =
            σ ⟨Phi m γ, by
              rw [rayField_eq_adjoin m]
              exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩⟩
  shimura_reciprocity :
    ∀ (a : NumberField.AdeleRing (𝓞 K) K) (p : Σ m : Modulus, Cycle m),
      artinMap a (Phi p.1 p.2) = Phi (frobShift a p).1 (frobShift a p).2

/-- A multiplicative map from a ring with zero into a group is trivial:
`f 0 = f 0 * f a`, and cancelling `f 0` gives `f a = 1`. -/
theorem artin_eq_one
    (f : NumberField.AdeleRing (𝓞 K) K → (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
    (hmul : ∀ a b, f (a * b) = f a * f b) (a : NumberField.AdeleRing (𝓞 K) K) :
    f a = 1 := by
  have h0 : f 0 = 1 := by
    have h := hmul 0 0
    rw [mul_zero] at h
    exact mul_eq_left.mp h.symm
  have h := hmul 0 a
  rw [zero_mul, h0, one_mul] at h
  exact h.symm

/-- Every ray field of a `LegacyRingHilbert12Contract` is `⊥`: the
ring-domain Artin map is trivial by `artin_eq_one`, so stage-5 surjectivity
collapses every ray-field automorphism to the identity. -/
theorem legacy_rayField_eq_bot (C : LegacyRingHilbert12Contract K) (m : C.Modulus) :
    C.rayField m = ⊥ := by
  haveI : FiniteDimensional K ↥(C.rayField m) := (C.rayField_abelian m).1
  haveI : IsGalois K ↥(C.rayField m) := (C.rayField_abelian m).2.1
  have hσ : ∀ σ : C.rayField m ≃ₐ[K] C.rayField m, σ = 1 := by
    intro σ
    obtain ⟨a, ha⟩ := C.artinMap_surjective_on_ray m σ
    have hcomp :
        (C.rayField m).val.comp σ.toAlgHom =
          (C.rayField m).val.comp
            (1 : C.rayField m ≃ₐ[K] C.rayField m).toAlgHom := by
      refine IntermediateField.algHom_ext_of_eq_adjoin (F := K) (C.rayField_eq_adjoin m) ?_
      rintro x ⟨γ, rfl⟩
      have hgen := (ha γ).symm
      rw [artin_eq_one C.artinMap C.artinMap_mul a, AlgEquiv.one_apply] at hgen
      simpa using hgen
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have hx := congrArg
      (fun φ : C.rayField m →ₐ[K] AlgebraicClosure K => φ x) hcomp
    simpa using hx
  haveI : Subsingleton (C.rayField m ≃ₐ[K] C.rayField m) :=
    ⟨fun σ τ => (hσ σ).trans (hσ τ).symm⟩
  have hfin : Module.finrank K ↥(C.rayField m) = 1 := by
    rw [← IsGalois.card_aut_eq_finrank K ↥(C.rayField m)]
    exact Nat.card_of_subsingleton 1
  exact IntermediateField.finrank_eq_one_iff.mp hfin

/-- `LegacyRingHilbert12Contract K` is uninhabited: cofinality forces a
cyclotomic extension of degree at least two into a ray field collapsed to
`⊥`. -/
theorem legacyRingHilbert12Contract_empty :
    IsEmpty (LegacyRingHilbert12Contract K) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (Module.finrank ℚ K + 2)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  set M := IntermediateField.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) with hMdef
  have hζmem : ζ₀ ∈ M := IntermediateField.subset_adjoin K _ (Set.mem_singleton ζ₀)
  have hint : IsIntegral K ζ₀ :=
    ⟨Polynomial.X ^ p - 1, by
      simpa using Polynomial.monic_X_pow_sub_C (1 : K) hp.ne_zero,
     by simp [hζ₀.pow_eq_one]⟩
  haveI hMfd : FiniteDimensional K ↥M :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hint)
  have hcyc : IsCyclotomicExtension {p} K ↥M :=
    hζ₀.intermediateField_adjoin_isCyclotomicExtension K
  haveI : IsAbelianGalois K ↥M := IsCyclotomicExtension.isAbelianGalois {p} K ↥M
  haveI : FiniteDimensional ℚ ↥M := FiniteDimensional.trans ℚ K ↥M
  have hζM : IsPrimitiveRoot (⟨ζ₀, hζmem⟩ : ↥M) p :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
  have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm p 1) ℚ) := by
    rw [Nat.lcm_one_right]
    exact Polynomial.cyclotomic.irreducible_rat hp.pos
  have hle : p - 1 ≤ Module.finrank ℚ ↥M := by
    have h0 := IsPrimitiveRoot.lcm_totient_le_finrank hζM IsPrimitiveRoot.one hirr
    rwa [Nat.lcm_one_right, Nat.totient_prime hp] at h0
  have hMne : M ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank K ↥M = 1 := by
      rw [hbot]
      exact IntermediateField.finrank_bot
    have hmul : Module.finrank ℚ K * Module.finrank K ↥M = Module.finrank ℚ K * Module.finrank K ↥M := rfl
    have hmul2 : Module.finrank ℚ K * Module.finrank K ↥M = Module.finrank ℚ ↥M :=
      Module.finrank_mul_finrank ℚ K ↥M
    rw [h1, mul_one] at hmul2
    omega
  have hIsFin : IsFiniteAbelianExtension K M := by
    refine ⟨hMfd, inferInstance, fun g h => ?_⟩
    ext x
    have hcomm : h * g = g * h := mul_comm h g
    have hx := congrArg (fun e : ↥M ≃ₐ[K] ↥M => e x) hcomm
    simpa [AlgEquiv.mul_apply, AlgEquiv.trans_apply] using hx
  obtain ⟨m, hm⟩ := C.abelian_exhaustion M hIsFin
  rw [legacy_rayField_eq_bot C m] at hm
  exact hMne (le_bot_iff.mp hm)

end Judge.Hilbert12Bridge

#print axioms Judge.Hilbert12Bridge.artin_eq_one
#print axioms Judge.Hilbert12Bridge.legacy_rayField_eq_bot
#print axioms Judge.Hilbert12Bridge.legacyRingHilbert12Contract_empty
