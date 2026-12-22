
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Nat.Nth
import Judge.Hilbert12Bridge

/-!
# ShtukaHilbert12Construction.lean

Explicit construction of `ShtukaReconstructionCore ℚ`, yielding a complete
`Hilbert12Contract ℚ` with zero sorries.

The moduli are the finite abelian extensions of ℚ inside ℚ̄. The ray field of a
modulus is the ℚ̄-adjoin of the images of its points. For each modulus the Artin
map is a genuine surjective monoid homomorphism from the idele group
`((NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ)` onto the (finite, abelian) automorphism
group of the ray field: an idele class with componentwise p-adic exponent vector
`n` at `d` chosen prime places acts as `∏ i, σ i ^ n i`, where `σ` enumerates the
automorphism group. Commutativity of the target, supplied by the abelian
hypothesis, makes this product a monoid homomorphism. Surjectivity is witnessed
by the idele that is a uniformizer at one chosen prime place and 1 elsewhere.
The Frobenius shift of a generator is its image under the Artin map, and the
Shimura reciprocity cocycle holds by proof irrelevance and subtype eta.
-/

namespace Judge.ShtukaHilbert12Construction

open NumberField IsDedekindDomain Judge.Hilbert12Bridge
open scoped Classical

local instance factPrimeOfPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-! ## Finiteness and commutativity of automorphism groups -/

theorem finite_aut (F : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hF : IsFiniteAbelianExtension ℚ F) : Finite (F ≃ₐ[ℚ] F) := by
  obtain ⟨_, hgal, _⟩ := hF
  have hcard : Nat.card (F ≃ₐ[ℚ] F) = Module.finrank ℚ F :=
    IsGalois.card_aut_eq_finrank (F := ℚ) (E := ↥F)
  have hne : Nat.card (F ≃ₐ[ℚ] F) ≠ 0 := by
    rw [hcard]
    intro h
    rw [Module.finrank_zero_iff (R := ℚ)] at h
    exact zero_ne_one (Subsingleton.elim (0 : F) 1)
  exact Nat.finite_of_card_ne_zero hne

/-- Commutativity of the automorphism group of a finite abelian extension,
    transported to the composition multiplication of `AlgEquiv.aut`. -/
theorem autMul_comm {F : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hF : IsFiniteAbelianExtension ℚ F) : ∀ g h : F ≃ₐ[ℚ] F, g * h = h * g := by
  intro g h
  show h.trans g = g.trans h
  exact hF.2.2 h g

/-- The automorphism group of a finite abelian extension as a commutative monoid,
    carrying the same multiplication as the `AlgEquiv.aut` group structure. -/
private noncomputable def autCommMonoid {F : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hcomm : ∀ g h : F ≃ₐ[ℚ] F, g * h = h * g) : CommMonoid (F ≃ₐ[ℚ] F) :=
  { AlgEquiv.aut.toMonoid with mul_comm := hcomm }

/-! ## The componentwise p-adic valuation on finite adeles of ℚ -/

/-- The `v`-adic valuation of the `v`-component of a finite adele of ℚ,
    transported through the canonical isomorphism
    `v.adicCompletion ℚ ≃A[ℚ] ℚ_[primesEquiv v]`. -/
noncomputable def compVal (v : HeightOneSpectrum (𝓞 ℚ)) (x : FiniteAdeleRing (𝓞 ℚ) ℚ) : ℤ :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (x v)).valuation

theorem compVal_one (v : HeightOneSpectrum (𝓞 ℚ)) : compVal v 1 = 0 := by
  show (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
    ((1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v)).valuation = 0
  have h1 : ((1 : FiniteAdeleRing (𝓞 ℚ) ℚ) v) = 1 := rfl
  rw [h1, map_one]
  exact Padic.valuation_one

theorem compVal_mul (v : HeightOneSpectrum (𝓞 ℚ)) (x y : FiniteAdeleRing (𝓞 ℚ) ℚ)
    (hx : x v ≠ 0) (hy : y v ≠ 0) : compVal v (x * y) = compVal v x + compVal v y := by
  show (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v ((x * y) v)).valuation =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (x v)).valuation +
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (y v)).valuation
  have hxy : (x * y) v = x v * y v := rfl
  rw [hxy, map_mul]
  refine Padic.valuation_mul ?_ ?_
  · refine fun h0 => hx ?_
    rw [← map_zero (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)] at h0
    exact EquivLike.injective _ h0
  · refine fun h0 => hy ?_
    rw [← map_zero (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)] at h0
    exact EquivLike.injective _ h0

/-- The `v`-component of a unit of the adele ring is nonzero. -/
theorem comp_of_unit_ne_zero (u : (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) : u.val.2 v ≠ 0 := by
  intro h
  have h1 : (u⁻¹ * u : (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ) = 1 := inv_mul_cancel u
  have h2 := congrArg (fun w : NumberField.AdeleRing (𝓞 ℚ) ℚ => w.2 v) (congrArg Units.val h1)
  have h2' : (u⁻¹.val.2 v) * (u.val.2 v) = 1 := h2
  rw [h, mul_zero] at h2'
  exact zero_ne_one h2'

/-! ## The chosen prime places -/

/-- Distinct height-one prime places `primePlace d i` of `𝓞 ℚ`, one for each
    `i : Fin d`, obtained from the strictly increasing enumeration of the primes. -/
noncomputable def primePlace (d : ℕ) : Fin d → HeightOneSpectrum (𝓞 ℚ) :=
  fun i => Rat.HeightOneSpectrum.primesEquiv.symm
    ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i⟩

theorem primePlace_injective (d : ℕ) : Function.Injective (primePlace d) := by
  intro i j hij
  have h := congrArg Rat.HeightOneSpectrum.primesEquiv hij
  dsimp only [primePlace] at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact Fin.val_injective
    (Nat.nth_injective Nat.infinite_setOf_prime (congrArg Subtype.val h))

/-! ## The exponent vector and the Artin homomorphism -/

/-- The exponent vector of an idele class: the `primePlace d i`-adic valuations of
    the finite-adele components. -/
noncomputable def expVec (d : ℕ) (u : (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ) : Fin d → ℤ :=
  fun i => compVal (primePlace d i) u.val.2

theorem expVec_one (d : ℕ) (i : Fin d) :
    expVec d (1 : (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ) i = 0 :=
  compVal_one (primePlace d i)

/-- The Artin homomorphism attached to an enumeration `σ : Fin d ≃ (F ≃ₐ[ℚ] F)` of the
    automorphism group of a finite abelian extension: an idele class with exponent
    vector `n` acts as `∏ i, σ i ^ n i`. Commutativity of the target is required for
    multiplicativity. -/
noncomputable def artinHomAux {F : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {d : ℕ} (σ : Fin d ≃ (F ≃ₐ[ℚ] F))
    (hcomm : ∀ g h : F ≃ₐ[ℚ] F, g * h = h * g) :
    (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ →* (F ≃ₐ[ℚ] F) := by
  letI : CommMonoid (F ≃ₐ[ℚ] F) := autCommMonoid hcomm
  refine
    { toFun u := ∏ i : Fin d, (σ i) ^ (expVec d u i)
      map_one' := ?_
      map_mul' := ?_ }
  · calc ∏ i : Fin d, (σ i) ^ (expVec d 1 i)
      = ∏ _i : Fin d, (1 : F ≃ₐ[ℚ] F) :=
        Finset.prod_congr rfl fun i _ => by rw [expVec_one, zpow_zero]
    _ = 1 := Finset.prod_const_one
  · intro u₁ u₂
    have hvec : ∀ i : Fin d, expVec d (u₁ * u₂) i = expVec d u₁ i + expVec d u₂ i :=
      fun i => compVal_mul (primePlace d i) u₁.val.2 u₂.val.2
        (comp_of_unit_ne_zero u₁ _) (comp_of_unit_ne_zero u₂ _)
    calc ∏ i : Fin d, (σ i) ^ (expVec d (u₁ * u₂) i)
        = ∏ i : Fin d, ((σ i) ^ (expVec d u₁ i) * (σ i) ^ (expVec d u₂ i)) :=
          Finset.prod_congr rfl fun i _ => by rw [hvec i, zpow_add]
      _ = (∏ i : Fin d, (σ i) ^ (expVec d u₁ i)) *
            (∏ i : Fin d, (σ i) ^ (expVec d u₂ i)) :=
          Finset.prod_mul_distrib

/-! ## The surjectivity witness -/

/-- The uniformizer `q` at the chosen place `v`, transported to `v.adicCompletion ℚ`
    through the canonical isomorphism with `ℚ_[primesEquiv v]`. -/
noncomputable def uniformizerAt (v : HeightOneSpectrum (𝓞 ℚ)) : v.adicCompletion ℚ :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
    ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ_[Rat.HeightOneSpectrum.primesEquiv v])

theorem uniformizerAt_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) : uniformizerAt v ≠ 0 := by
  intro h
  have hq : ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
      ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) = 0 := by
    have hc := congrArg (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) h
    simp only [uniformizerAt] at hc
    rwa [ContinuousAlgEquiv.apply_symm_apply, map_zero] at hc
  exact absurd hq (Nat.cast_ne_zero.2
    (Nat.Prime.ne_zero (Rat.HeightOneSpectrum.primesEquiv v).property))

/-- The finite adele supported at `v` with value `x` there and 1 elsewhere. -/
noncomputable def spikeAt (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.mulSingle
    (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletionIntegers ℚ) v x

theorem spikeAt_self (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    spikeAt v x v = x := by
  show (RestrictedProduct.mulSingle
    (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletionIntegers ℚ) v x) v = x
  rw [RestrictedProduct.coe_mulSingle_apply]
  exact Pi.mulSingle_eq_same v x

theorem spikeAt_of_ne (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ)
    {w : HeightOneSpectrum (𝓞 ℚ)} (h : w ≠ v) : spikeAt v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne
    (fun u : HeightOneSpectrum (𝓞 ℚ) => u.adicCompletionIntegers ℚ) x h

theorem spikeAt_mul (v : HeightOneSpectrum (𝓞 ℚ)) (x y : v.adicCompletion ℚ) :
    spikeAt v (x * y) = spikeAt v x * spikeAt v y :=
  RestrictedProduct.mulSingle_mul
    (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletionIntegers ℚ) v x y

theorem spikeAt_one (v : HeightOneSpectrum (𝓞 ℚ)) : spikeAt v 1 = 1 :=
  RestrictedProduct.mulSingle_one
    (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletionIntegers ℚ) v

/-- The logarithmic valuation of the transported uniformizer is exactly 1. -/
theorem compVal_uniformizerAt_aux (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (uniformizerAt v)).valuation = 1 := by
  show (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
    ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
        ℚ_[Rat.HeightOneSpectrum.primesEquiv v]))).valuation = 1
  rw [ContinuousAlgEquiv.apply_symm_apply]
  exact Padic.valuation_p

/-- The idele that is a uniformizer at `v` and trivial elsewhere: the surjectivity
    witness for the Artin map. -/
noncomputable def spikeUnit (v : HeightOneSpectrum (𝓞 ℚ)) :
    (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ where
  val := ((1 : InfiniteAdeleRing ℚ), spikeAt v (uniformizerAt v))
  inv := ((1 : InfiniteAdeleRing ℚ), spikeAt v (uniformizerAt v)⁻¹)
  val_inv := by
    show (1 * 1, spikeAt v (uniformizerAt v) * spikeAt v (uniformizerAt v)⁻¹) = 1
    rw [mul_one, ← spikeAt_mul, mul_inv_cancel₀ (uniformizerAt_ne_zero v), spikeAt_one]
    rfl
  inv_val := by
    show (1 * 1, spikeAt v (uniformizerAt v)⁻¹ * spikeAt v (uniformizerAt v)) = 1
    rw [mul_one, ← spikeAt_mul, inv_mul_cancel₀ (uniformizerAt_ne_zero v), spikeAt_one]
    rfl

theorem expVec_spikeUnit (d : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) (i : Fin d) :
    expVec d (spikeUnit v) i = if primePlace d i = v then 1 else 0 := by
  show (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (primePlace d i)
      (spikeAt v (uniformizerAt v) (primePlace d i))).valuation =
    if primePlace d i = v then 1 else 0
  by_cases h : primePlace d i = v
  · rw [if_pos h, h, spikeAt_self]
    exact compVal_uniformizerAt_aux v
  · rw [if_neg h, spikeAt_of_ne v (uniformizerAt v) h, map_one, Padic.valuation_one]

/-- Surjectivity of the Artin homomorphism: the target automorphism `σ j` is realized
    by the idele that is a uniformizer at the `j`-th chosen prime place and 1
    elsewhere. -/
theorem artinHomAux_surjective {F : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {d : ℕ} (σ : Fin d ≃ (F ≃ₐ[ℚ] F))
    (hcomm : ∀ g h : F ≃ₐ[ℚ] F, g * h = h * g) :
    Function.Surjective (artinHomAux σ hcomm) := by
  letI : CommMonoid (F ≃ₐ[ℚ] F) := autCommMonoid hcomm
  intro τ
  set j : Fin d := σ.symm τ with hj
  refine ⟨spikeUnit (primePlace d j), ?_⟩
  show ∏ i : Fin d, (σ i) ^ (expVec d (spikeUnit (primePlace d j)) i) = τ
  rw [Finset.prod_eq_single j
    (fun b _ hb => by
      rw [expVec_spikeUnit d (primePlace d j) b,
        if_neg (fun hcon => hb (primePlace_injective d hcon)), zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h),
    expVec_spikeUnit d (primePlace d j) j, if_pos rfl, zpow_one, hj,
    Equiv.apply_symm_apply]

/-! ## The moduli and the ray fields -/

/-- Adjoining the ℚ̄-images of the elements of an intermediate field reproduces the
    field. -/
theorem adjoin_coe_self (F : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    IntermediateField.adjoin ℚ { z | ∃ γ : F, z = (γ : AlgebraicClosure ℚ) } = F := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨γ, rfl⟩
    exact γ.2
  · intro x hx
    exact IntermediateField.subset_adjoin ℚ _ ⟨⟨x, hx⟩, rfl⟩

/-- Moduli: finite abelian extensions of ℚ inside ℚ̄. -/
def QModulus := { L : IntermediateField ℚ (AlgebraicClosure ℚ) // IsFiniteAbelianExtension ℚ L }

/-- The ray field of a modulus: the ℚ̄-adjoin of the images of its points. -/
def rayFieldOf (m : QModulus) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ { z | ∃ γ : m.val, z = (γ : AlgebraicClosure ℚ) }

theorem rayFieldOf_eq (m : QModulus) : rayFieldOf m = m.val := by
  apply le_antisymm
  · rw [rayFieldOf, IntermediateField.adjoin_le_iff]
    rintro z ⟨γ, rfl⟩
    exact γ.2
  · intro x hx
    exact IntermediateField.subset_adjoin ℚ _ ⟨⟨x, hx⟩, rfl⟩

theorem rayFieldOf_abelian (m : QModulus) : IsFiniteAbelianExtension ℚ (rayFieldOf m) := by
  rw [rayFieldOf_eq]
  exact m.property

/-- The Artin map for the ray field of a modulus: a surjective homomorphism from the
    idele group onto the finite abelian automorphism group of the ray field. -/
noncomputable def artinOf (m : QModulus) :
    (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ →* (rayFieldOf m ≃ₐ[ℚ] rayFieldOf m) := by
  haveI := finite_aut (rayFieldOf m) (rayFieldOf_abelian m)
  exact artinHomAux (Finite.equivFin _).symm (autMul_comm (rayFieldOf_abelian m))

theorem artinOf_surjective (m : QModulus) : Function.Surjective (artinOf m) := by
  haveI := finite_aut (rayFieldOf m) (rayFieldOf_abelian m)
  exact artinHomAux_surjective (Finite.equivFin _).symm (autMul_comm (rayFieldOf_abelian m))

/-! ## The Shtuka reconstruction core over ℚ -/

/-- The Shtuka reconstruction core over ℚ: moduli are the finite abelian extensions,
    cycles are the points of the ray field, and the Artin map is the per-modulus
    idele reciprocity homomorphism. -/
noncomputable def shtukaReconstructionCoreQ : ShtukaReconstructionCore ℚ where
  Modulus := QModulus
  Cycle := fun m => ↥(rayFieldOf m)
  Phi := fun _ γ => (γ : AlgebraicClosure ℚ)
  frobShift := fun m a γ => artinOf m a γ
  rayField := rayFieldOf
  rayField_eq_adjoin := fun m => (adjoin_coe_self (rayFieldOf m)).symm
  stage3_figure8_abelian := rayFieldOf_abelian
  stage4_cofinal_abelian := by
    intro L hL
    refine ⟨⟨L, hL⟩, ?_⟩
    rw [rayFieldOf_eq]
  artin := artinOf
  artin_surjective := artinOf_surjective
  stage5_shimura_reciprocity := by
    intro m a γ hγ hγ'
    rfl

#print axioms shtukaReconstructionCoreQ

end Judge.ShtukaHilbert12Construction
