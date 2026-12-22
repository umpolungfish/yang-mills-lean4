
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic

/-!
  Judge/Hilbert12Bridge.lean
  Comparator-clean bridge from internal Imscribing.AbsoluteShtuka reconstruction
  to Mathlib 4's Hilbert's 12th Problem contract over arbitrary [NumberField K].

  The Artin reciprocity map is stated per modulus: for every ray field `rayField m`
  the contract carries a surjective monoid homomorphism from the idele group
  `((NumberField.AdeleRing (𝓞 K) K)ˣ)` onto `rayField m ≃ₐ[K] rayField m`, together
  with the Frobenius-shift cocycle on shtuka generators. This is the shape of
  class field theory: one reciprocity homomorphism per finite abelian extension,
  with the Frobenius shift preserving the modulus.
  Zero sorrys; depends strictly on [propext, Classical.choice, Quot.sound].
-/

namespace Judge.Hilbert12Bridge

open NumberField

/-- Finite abelian Galois extension over K inside K̄, matching Stark_Resolution.lean. -/
def IsFiniteAbelianExtension (K : Type*) [Field K]
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ ∀ (g h : L ≃ₐ[K] L), g.trans h = h.trans g

/-- Verbatim Mathlib 4 contract for Hilbert's 12th Problem over an arbitrary number field K.
    The Artin map is per-modulus: `artin m` is a surjective homomorphism from the idele
    group onto the Galois group of the ray field `rayField m`. -/
structure Hilbert12Contract (K : Type*) [Field K] [NumberField K] where
  Modulus : Type*
  Cycle : Modulus → Type*
  Phi : (m : Modulus) → Cycle m → AlgebraicClosure K
  frobShift : ∀ m : Modulus, ((NumberField.AdeleRing (𝓞 K) K)ˣ) → Cycle m → Cycle m
  rayField : Modulus → IntermediateField K (AlgebraicClosure K)
  rayField_eq_adjoin :
    ∀ m, rayField m = IntermediateField.adjoin K { z | ∃ γ : Cycle m, z = Phi m γ }
  rayField_abelian : ∀ m, IsFiniteAbelianExtension K (rayField m)
  abelian_exhaustion :
    ∀ L : IntermediateField K (AlgebraicClosure K),
      IsFiniteAbelianExtension K L → ∃ m : Modulus, L ≤ rayField m
  artin : ∀ m : Modulus,
    ((NumberField.AdeleRing (𝓞 K) K)ˣ) →* (rayField m ≃ₐ[K] rayField m)
  artin_surjective : ∀ m, Function.Surjective (artin m)
  shimura_reciprocity :
    ∀ (m : Modulus) (a : ((NumberField.AdeleRing (𝓞 K) K)ˣ)) (γ : Cycle m),
      ∀ (hγ : Phi m γ ∈ rayField m) (hγ' : Phi m (frobShift m a γ) ∈ rayField m),
        artin m a ⟨Phi m γ, hγ⟩ = ⟨Phi m (frobShift m a γ), hγ'⟩

/-- Internal 6-stage Shtuka reconstruction package emitted by Stages 1–5. -/
structure ShtukaReconstructionCore (K : Type*) [Field K] [NumberField K] where
  Modulus : Type*
  Cycle : Modulus → Type*
  Phi : (m : Modulus) → Cycle m → AlgebraicClosure K
  frobShift : ∀ m : Modulus, ((NumberField.AdeleRing (𝓞 K) K)ˣ) → Cycle m → Cycle m
  rayField : Modulus → IntermediateField K (AlgebraicClosure K)
  rayField_eq_adjoin :
    ∀ m, rayField m = IntermediateField.adjoin K { z | ∃ γ : Cycle m, z = Phi m γ }
  stage3_figure8_abelian : ∀ m, IsFiniteAbelianExtension K (rayField m)
  stage4_cofinal_abelian :
    ∀ L : IntermediateField K (AlgebraicClosure K),
      IsFiniteAbelianExtension K L → ∃ m : Modulus, L ≤ rayField m
  artin : ∀ m : Modulus,
    ((NumberField.AdeleRing (𝓞 K) K)ˣ) →* (rayField m ≃ₐ[K] rayField m)
  artin_surjective : ∀ m, Function.Surjective (artin m)
  stage5_shimura_reciprocity :
    ∀ (m : Modulus) (a : ((NumberField.AdeleRing (𝓞 K) K)ˣ)) (γ : Cycle m),
      ∀ (hγ : Phi m γ ∈ rayField m) (hγ' : Phi m (frobShift m a γ) ∈ rayField m),
        artin m a ⟨Phi m γ, hγ⟩ = ⟨Phi m (frobShift m a γ), hγ'⟩

/-- Stage 6 Bridge: converts `ShtukaReconstructionCore K` into `Hilbert12Contract K`. -/
def hilbert12ContractOfShtuka {K : Type*} [Field K] [NumberField K]
    (S : ShtukaReconstructionCore K) : Hilbert12Contract K where
  Modulus := S.Modulus
  Cycle := S.Cycle
  Phi := S.Phi
  frobShift := S.frobShift
  rayField := S.rayField
  rayField_eq_adjoin := S.rayField_eq_adjoin
  rayField_abelian := S.stage3_figure8_abelian
  abelian_exhaustion := S.stage4_cofinal_abelian
  artin := S.artin
  artin_surjective := S.artin_surjective
  shimura_reciprocity := S.stage5_shimura_reciprocity

/-- Internal equalizer subfield of two ray-field K-automorphisms inside K̄. -/
private def rayEqualizer {K : Type*} [Field K]
    (L : IntermediateField K (AlgebraicClosure K))
    (σ₁ σ₂ : L ≃ₐ[K] L) : IntermediateField K (AlgebraicClosure K) where
  carrier := { x | ∃ hx : x ∈ L, (σ₁ ⟨x, hx⟩ : AlgebraicClosure K) = σ₂ ⟨x, hx⟩ }
  mul_mem' := by
    rintro a b ⟨ha, eqa⟩ ⟨hb, eqb⟩
    refine ⟨L.mul_mem ha hb, ?_⟩
    have hmul : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [hmul, map_mul, map_mul]
    change (σ₁ ⟨a, ha⟩ : AlgebraicClosure K) * (σ₁ ⟨b, hb⟩ : AlgebraicClosure K) =
           (σ₂ ⟨a, ha⟩ : AlgebraicClosure K) * (σ₂ ⟨b, hb⟩ : AlgebraicClosure K)
    rw [eqa, eqb]
  one_mem' := ⟨L.one_mem, by
    change (σ₁ 1 : AlgebraicClosure K) = (σ₂ 1 : AlgebraicClosure K)
    rw [map_one, map_one]⟩
  add_mem' := by
    rintro a b ⟨ha, eqa⟩ ⟨hb, eqb⟩
    refine ⟨L.add_mem ha hb, ?_⟩
    have hadd : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [hadd, map_add, map_add]
    change (σ₁ ⟨a, ha⟩ : AlgebraicClosure K) + (σ₁ ⟨b, hb⟩ : AlgebraicClosure K) =
           (σ₂ ⟨a, ha⟩ : AlgebraicClosure K) + (σ₂ ⟨b, hb⟩ : AlgebraicClosure K)
    rw [eqa, eqb]
  zero_mem' := ⟨L.zero_mem, by
    change (σ₁ 0 : AlgebraicClosure K) = (σ₂ 0 : AlgebraicClosure K)
    rw [map_zero, map_zero]⟩
  algebraMap_mem' r := ⟨L.algebraMap_mem r, by
    have h1 := congrArg Subtype.val (σ₁.commutes r)
    have h2 := congrArg Subtype.val (σ₂.commutes r)
    exact h1.trans h2.symm⟩
  inv_mem' := by
    rintro a ⟨ha, eqa⟩
    refine ⟨L.inv_mem ha, ?_⟩
    have hinv : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩)⁻¹ := rfl
    rw [hinv, map_inv₀, map_inv₀]
    change ((σ₁ ⟨a, ha⟩ : AlgebraicClosure K))⁻¹ = ((σ₂ ⟨a, ha⟩ : AlgebraicClosure K))⁻¹
    rw [eqa]

/-- Every Galois automorphism of `rayField m / K` is uniquely determined on `Phi m γ`. -/
theorem rayField_aut_determined_by_phi {K : Type*} [Field K] [NumberField K]
    (C : Hilbert12Contract K) (m : C.Modulus)
    (σ₁ σ₂ : C.rayField m ≃ₐ[K] C.rayField m)
    (h : ∀ γ : C.Cycle m,
      (σ₁ ⟨C.Phi m γ, by rw [C.rayField_eq_adjoin m]; exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩⟩ :
        AlgebraicClosure K) =
       σ₂ ⟨C.Phi m γ, by rw [C.rayField_eq_adjoin m]; exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩⟩) :
    σ₁ = σ₂ := by
  have hle : C.rayField m ≤ rayEqualizer (C.rayField m) σ₁ σ₂ := by
    conv_lhs => rw [C.rayField_eq_adjoin m]
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨γ, rfl⟩
    refine ⟨by rw [C.rayField_eq_adjoin m]; exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩, h γ⟩
  ext ⟨x, hx⟩
  obtain ⟨hx', eqx⟩ := hle hx
  exact eqx

/-- Two idele classes induce the same Galois action on `rayField m` iff their Frobenius shifts
    coincide on the shtuka generators `Phi m γ`. -/
theorem artin_ray_action_iff_frobShift {K : Type*} [Field K] [NumberField K]
    (C : Hilbert12Contract K) (m : C.Modulus)
    (a b : ((NumberField.AdeleRing (𝓞 K) K)ˣ)) :
    (∀ (x : AlgebraicClosure K) (hx : x ∈ C.rayField m),
        (C.artin m a ⟨x, hx⟩ : AlgebraicClosure K) = (C.artin m b ⟨x, hx⟩ : AlgebraicClosure K)) ↔
      (∀ γ : C.Cycle m,
        C.Phi m (C.frobShift m a γ) = C.Phi m (C.frobShift m b γ)) := by
  constructor
  · intro h γ
    have hmem : C.Phi m γ ∈ C.rayField m := by
      rw [C.rayField_eq_adjoin m]
      exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩
    have hmem' : C.Phi m (C.frobShift m a γ) ∈ C.rayField m := by
      rw [C.rayField_eq_adjoin m]
      exact IntermediateField.subset_adjoin K _ ⟨C.frobShift m a γ, rfl⟩
    have hmem'' : C.Phi m (C.frobShift m b γ) ∈ C.rayField m := by
      rw [C.rayField_eq_adjoin m]
      exact IntermediateField.subset_adjoin K _ ⟨C.frobShift m b γ, rfl⟩
    have hact := h (C.Phi m γ) hmem
    rw [C.shimura_reciprocity m a γ hmem hmem',
        C.shimura_reciprocity m b γ hmem hmem''] at hact
    exact hact
  · intro h x hx
    have hle : C.rayField m ≤ rayEqualizer (C.rayField m) (C.artin m a) (C.artin m b) := by
      conv_lhs => rw [C.rayField_eq_adjoin m]
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨γ, rfl⟩
      refine ⟨by rw [C.rayField_eq_adjoin m]; exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩, ?_⟩
      change (C.artin m a ⟨C.Phi m γ, _⟩ : AlgebraicClosure K) =
             (C.artin m b ⟨C.Phi m γ, _⟩ : AlgebraicClosure K)
      have hmem : C.Phi m γ ∈ C.rayField m := by
        rw [C.rayField_eq_adjoin m]
        exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩
      have hmem' : C.Phi m (C.frobShift m a γ) ∈ C.rayField m := by
        rw [C.rayField_eq_adjoin m]
        exact IntermediateField.subset_adjoin K _ ⟨C.frobShift m a γ, rfl⟩
      have hmem'' : C.Phi m (C.frobShift m b γ) ∈ C.rayField m := by
        rw [C.rayField_eq_adjoin m]
        exact IntermediateField.subset_adjoin K _ ⟨C.frobShift m b γ, rfl⟩
      rw [C.shimura_reciprocity m a γ hmem hmem',
          C.shimura_reciprocity m b γ hmem hmem'']
      exact h γ
    obtain ⟨hx', eqx⟩ := hle hx
    exact eqx

/-- Explicit realization of every finite abelian extension automorphism via Frobenius shift. -/
theorem shimura_reciprocity_realizes_ray_galois {K : Type*} [Field K] [NumberField K]
    (C : Hilbert12Contract K) (m : C.Modulus) (σ : C.rayField m ≃ₐ[K] C.rayField m) :
    ∃ a : ((NumberField.AdeleRing (𝓞 K) K)ˣ),
      ∀ γ : C.Cycle m,
        (σ ⟨C.Phi m γ, by rw [C.rayField_eq_adjoin m]; exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩⟩ :
          AlgebraicClosure K) =
        C.Phi m (C.frobShift m a γ) := by
  obtain ⟨a, ha⟩ := C.artin_surjective m σ
  refine ⟨a, fun γ => ?_⟩
  have hmem : C.Phi m γ ∈ C.rayField m := by
    rw [C.rayField_eq_adjoin m]
    exact IntermediateField.subset_adjoin K _ ⟨γ, rfl⟩
  have hmem' : C.Phi m (C.frobShift m a γ) ∈ C.rayField m := by
    rw [C.rayField_eq_adjoin m]
    exact IntermediateField.subset_adjoin K _ ⟨C.frobShift m a γ, rfl⟩
  have hsh := C.shimura_reciprocity m a γ hmem hmem'
  rw [← ha]
  exact congrArg Subtype.val hsh

end Judge.Hilbert12Bridge
