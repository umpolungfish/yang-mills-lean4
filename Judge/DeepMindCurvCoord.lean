module

/-
Copyright (c) 2025. All rights reserved.
-/
import Mathlib

/-!
# Bridge 13, coordinate layer: the universal differential polynomial algebra

This file constructs, for every `n : ℕ`, the commutative differential
`ℂ`-algebra `CoordPoly n` of formal jet monomials `∂^α A^a_μ` together with

* the weighted classical scaling dimension `classicalDim` (each connection
  component carries weight `1`, each formal derivative adds `1`),
* the four mutually commuting `ℂ`-derivations `coordDeriv μ` (`μ : Fin 4`),
* the connection coordinate generators `a_coord μ u` for `u : Fin n → ℝ`,
* the universal property extending symmetric jet assignments to
  `ℂ`-algebra homomorphisms,
* generation of the whole algebra by the connection components under the
  derivations.

Everything here is independent of the gauge group; the Bridge 13 Lie layer
instantiates `n` with the real dimension of the carrier.
-/

namespace Judge.DeepMindCurvCoord

open MvPolynomial

/-- Formal jet multi-indices. -/
abbrev Jet (n : ℕ) := Fin 4 × Fin n × (Fin 4 → ℕ)

/-- Replace the `μ`-component of a multi-index by its successor. -/
def shiftJet (μ : Fin 4) (α : Fin 4 → ℕ) : Fin 4 → ℕ :=
  Function.update α μ (α μ + 1)

theorem shiftJet_sum (μ : Fin 4) (α : Fin 4 → ℕ) :
    (∑ ν, shiftJet μ α ν) = (∑ ν, α ν) + 1 := by
  classical
  have hval : ∀ ν, shiftJet μ α ν = if ν = μ then α μ + 1 else α ν := by
    intro ν
    simp only [shiftJet, Function.update_apply]
  have h3 : ∑ ν, shiftJet μ α ν
      = ∑ ν ∈ (Finset.univ : Finset (Fin 4)), (if ν = μ then α μ + 1 else α ν) :=
    Finset.sum_congr rfl fun ν _ => hval ν
  have e1' : ((∑ ν ∈ Finset.univ.erase μ, (if ν = μ then α μ + 1 else α ν))
      + (α μ + 1)) = ∑ ν, (if ν = μ then α μ + 1 else α ν) := by
    have h2' := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 4)))
      (f := fun ν => if ν = μ then α μ + 1 else α ν) (a := μ) (by simp)
    beta_reduce at h2'
    rw [if_pos rfl] at h2'
    exact h2'
  have e2 : (∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase μ,
      (if ν = μ then α μ + 1 else α ν)) = ∑ ν ∈ Finset.univ.erase μ, α ν :=
    Finset.sum_congr rfl fun ν hν => by rw [if_neg (Finset.mem_erase.mp hν).1]
  rw [e2] at e1'
  have key := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 4)))
    (f := α) (a := μ) (by simp)
  rw [h3, ← e1']
  omega

/-- Weight of a jet variable: one for the connection component plus one per
formal derivative. -/
def wtVar {n : ℕ} (i : Jet n) : ℕ := 1 + ∑ μ, i.2.2 μ

theorem wtVar_shift (μ : Fin 4) (i : Jet n) :
    wtVar (i.1, i.2.1, shiftJet μ i.2.2) = wtVar i + 1 := by
  simp only [wtVar, shiftJet_sum]
  omega

/-- Weighted degree of an exponent vector. -/
def wtE {n : ℕ} (β : Jet n →₀ ℕ) : ℕ := β.sum fun i k => k * wtVar i

theorem wtE_add {n : ℕ} (β γ : Jet n →₀ ℕ) : wtE (β + γ) = wtE β + wtE γ :=
  Finsupp.sum_add_index' (fun _ => Nat.zero_mul _)
    (fun _ _ _ => Nat.add_mul _ _ _)

theorem wtE_zero {n : ℕ} : wtE (0 : Jet n →₀ ℕ) = 0 := Finsupp.sum_zero_index

theorem wtE_le_of_le {n : ℕ} {β γ : Jet n →₀ ℕ} (h : ∀ i, β i ≤ γ i) :
    wtE β ≤ wtE γ := by
  have hsub : β.support ⊆ γ.support := by
    intro i hi
    simp only [Finsupp.mem_support_iff] at hi ⊢
    intro hc
    have hle := h i
    rw [hc] at hle
    exact hi (Nat.le_zero.mp hle)
  calc wtE β = ∑ i ∈ β.support, β i * wtVar i := rfl
    _ ≤ ∑ i ∈ β.support, γ i * wtVar i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (h i) (le_refl _)
    _ ≤ ∑ i ∈ γ.support, γ i * wtVar i := Finset.sum_le_sum_of_subset hsub
    _ = wtE γ := rfl

theorem wtE_mono_of_le {n : ℕ} {β γ : Jet n →₀ ℕ} (h : β ≤ γ) : wtE β ≤ wtE γ :=
  wtE_le_of_le (Finsupp.le_def.mp h)

theorem wtE_single {n : ℕ} (i : Jet n) (k : ℕ) :
    wtE (Finsupp.single i k) = k * wtVar i := by
  unfold wtE
  exact Finsupp.sum_single_index (Nat.zero_mul (wtVar i))

theorem wtE_sub_single {n : ℕ} {β : Jet n →₀ ℕ} {i : Jet n} (hi : β i ≠ 0) :
    wtE (β - Finsupp.single i 1) + wtVar i = wtE β := by
  have hsplit : β = (β - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases h : j = i
    · subst h
      simp [Finsupp.sub_apply, Finsupp.single_apply,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · simp [Finsupp.sub_apply, Finsupp.single_apply, h]
  have h1 : wtE β = wtE (β - Finsupp.single i 1) + wtE (Finsupp.single i 1) := by
    rw [← wtE_add]
    exact congrArg wtE hsplit
  rw [wtE_single, one_mul] at h1
  exact h1.symm

theorem wtE_pos {n : ℕ} {β : Jet n →₀ ℕ} (hβ : β ≠ 0) : 0 < wtE β := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hβ (by ext i; simp [h i])
  have himem : i ∈ β.support := by simpa using hi
  have hp : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr hi
  calc 0 < wtVar i := by simp [wtVar]
    _ ≤ β i * wtVar i := by
        have hstep := Nat.mul_le_mul (le_refl (wtVar i)) hp
        rwa [Nat.mul_one, Nat.mul_comm] at hstep
    _ ≤ wtE β := by
        rw [show wtE β = ∑ j ∈ β.support, β j * wtVar j from rfl]
        exact Finset.single_le_sum (f := fun j => β j * wtVar j) (by simp) himem

section Coord

variable (n : ℕ)

/-- The coordinate differential polynomial algebra `ℂ[∂^α A^a_μ]`. -/
abbrev CoordPoly (n : ℕ) := MvPolynomial (Jet n) ℂ

/-- Weighted classical scaling dimension. -/
noncomputable def classicalDim (p : CoordPoly n) : ℕ :=
  p.support.sup fun β => wtE β

theorem wtE_le_classicalDim {p : CoordPoly n} {β : Jet n →₀ ℕ} (hβ : β ∈ p.support) :
    wtE β ≤ classicalDim n p :=
  Finset.le_sup (f := fun β => wtE β) hβ

theorem classicalDim_zero : classicalDim n 0 = 0 := by
  simp [classicalDim]

theorem classicalDim_one : classicalDim n 1 = 0 := by
  rw [show (1 : CoordPoly n) = MvPolynomial.monomial 0 (1 : ℂ) from MvPolynomial.one_def]
  rw [classicalDim, MvPolynomial.support_monomial, if_neg (by simp), Finset.sup_singleton]
  exact wtE_zero

theorem classicalDim_C (c : ℂ) : classicalDim n (MvPolynomial.C c) = 0 := by
  rw [classicalDim, MvPolynomial.support_C]
  split_ifs with h
  · rfl
  · rw [Finset.sup_singleton]
    exact wtE_zero

theorem classicalDim_monomial {β : Jet n →₀ ℕ} {r : ℂ} (hr : r ≠ 0) :
    classicalDim n (MvPolynomial.monomial β r) = wtE β := by
  rw [classicalDim, MvPolynomial.support_monomial, if_neg hr, Finset.sup_singleton]

theorem classicalDim_add_le (p q : CoordPoly n) :
    classicalDim n (p + q) ≤ max (classicalDim n p) (classicalDim n q) := by
  refine Finset.sup_le fun β hβ => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
  · exact (wtE_le_classicalDim n h).trans (le_max_left _ _)
  · exact (wtE_le_classicalDim n h).trans (le_max_right _ _)

theorem support_smul_ne_zero {c : ℂ} {p : CoordPoly n} (hc : c ≠ 0) (hp : p ≠ 0) :
    (c • p).support = p.support := by
  ext β
  constructor
  · intro h
    simp only [MvPolynomial.mem_support_iff] at h ⊢
    rw [show coeff β (c • p) = c * coeff β p from by simp] at h
    exact (mul_ne_zero_iff.mp h).2
  · intro h
    simp only [MvPolynomial.mem_support_iff] at h ⊢
    rw [show coeff β (c • p) = c * coeff β p from by simp]
    exact mul_ne_zero hc h

theorem classicalDim_smul {c : ℂ} {p : CoordPoly n} (hc : c ≠ 0) :
    classicalDim n (c • p) = classicalDim n p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [classicalDim, support_smul_ne_zero n hc hp]
    rfl

theorem classicalDim_mul_le (p q : CoordPoly n) :
    classicalDim n (p * q) ≤ classicalDim n p + classicalDim n q := by
  refine Finset.sup_le fun β hβ => ?_
  have hne : coeff β (p * q) ≠ 0 := by
    simpa using hβ
  rw [MvPolynomial.coeff_mul] at hne
  by_contra hcon
  push_neg at hcon
  apply hne
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases hp' : coeff x.1 p = 0
  · simp [hp']
  · by_cases hq' : coeff x.2 q = 0
    · simp [hq']
    · have hmem1 : x.1 ∈ p.support := by simpa using hp'
      have hmem2 : x.2 ∈ q.support := by simpa using hq'
      have h1 : wtE x.1 ≤ classicalDim n p := wtE_le_classicalDim n hmem1
      have h2 : wtE x.2 ≤ classicalDim n q := wtE_le_classicalDim n hmem2
      have h4 : x.1 + x.2 = β := by simpa using hx
      have h3 : wtE β = wtE x.1 + wtE x.2 := by rw [← h4]; exact wtE_add _ _
      omega

/-- Every nonzero polynomial has a monomial of top weight. -/
theorem exists_weight_top {p : CoordPoly n} (hp : p ≠ 0) :
    ∃ β, β ∈ p.support ∧ wtE β = classicalDim n p := by
  have h1 : p.support.Nonempty := by
    by_contra h2
    apply hp
    have hall : ∀ β, coeff β p = 0 := by
      intro β
      by_contra h3
      exact h2 ⟨β, by simpa using h3⟩
    exact MvPolynomial.ext p 0 fun β => by rw [hall β]; simp
  by_contra hcon
  push_neg at hcon
  obtain ⟨β, hβ⟩ := h1
  by_cases hcd : classicalDim n p = 0
  · have h9 := wtE_le_classicalDim n hβ
    exact hcon β hβ (by omega)
  · have h2 : classicalDim n p ≤ classicalDim n p - 1 := by
      refine Finset.sup_le fun γ hγ => ?_
      have h3 := wtE_le_classicalDim n hγ
      have h4 := hcon γ hγ
      omega
    omega

/-- The top-weight homogeneous component of a polynomial. -/
noncomputable def topComp (p : CoordPoly n) : CoordPoly n :=
  p.support.sum fun β =>
    if wtE β = classicalDim n p then coeff β p • MvPolynomial.monomial β 1 else 0

theorem coeff_topComp (p : CoordPoly n) (β : Jet n →₀ ℕ) :
    coeff β (topComp n p) = if wtE β = classicalDim n p then coeff β p else 0 := by
  classical
  rw [topComp, MvPolynomial.coeff_sum, Finset.sum_eq_single β]
  · by_cases h : wtE β = classicalDim n p <;> simp [h, MvPolynomial.coeff_monomial]
  · intro γ _ hne
    by_cases h : wtE γ = classicalDim n p
    · rw [if_pos h, show coeff β (coeff γ p • MvPolynomial.monomial γ 1)
          = coeff γ p * coeff β (MvPolynomial.monomial γ 1) from by simp,
        MvPolynomial.coeff_monomial, if_neg hne, mul_zero]
    · rw [if_neg h]
      rfl
  · intro hne
    by_cases h : wtE β = classicalDim n p
    · have h0 : coeff β p = 0 := by simpa using hne
      rw [if_pos h, h0]
      simp
    · rw [if_neg h]
      rfl

theorem topComp_coeff_of_top {p : CoordPoly n} {β : Jet n →₀ ℕ} (hβ : β ∈ p.support)
    (hwt : wtE β = classicalDim n p) : coeff β (topComp n p) = coeff β p := by
  rw [coeff_topComp, if_pos hwt]

theorem topComp_ne_zero {p : CoordPoly n} (hp : p ≠ 0) : topComp n p ≠ 0 := by
  obtain ⟨β, hβ, hwt⟩ := exists_weight_top n hp
  have h1 : coeff β (topComp n p) = coeff β p := topComp_coeff_of_top n hβ hwt
  have h2 : coeff β p ≠ 0 := by simpa using hβ
  intro h0
  exact h2 (by rw [← h1, h0]; simp)

theorem topComp_weight {p : CoordPoly n} {β : Jet n →₀ ℕ}
    (hβ : β ∈ (topComp n p).support) : wtE β = classicalDim n p := by
  have h1 : coeff β (topComp n p) ≠ 0 := by simpa using hβ
  rw [coeff_topComp] at h1
  split_ifs at h1 with h
  · exact h
  · simp at h1

theorem classicalDim_mul {p q : CoordPoly n} (hp : p ≠ 0) (hq : q ≠ 0) :
    classicalDim n (p * q) = classicalDim n p + classicalDim n q := by
  refine le_antisymm (classicalDim_mul_le n p q) ?_
  obtain ⟨δ, hδ⟩ : ∃ δ, coeff δ (topComp n p * topComp n q) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact absurd (MvPolynomial.ext (topComp n p * topComp n q) 0
      fun β => by rw [hcon β]; simp)
      (mul_ne_zero (topComp_ne_zero n hp) (topComp_ne_zero n hq))
  have hwt : wtE δ = classicalDim n p + classicalDim n q := by
    rw [MvPolynomial.coeff_mul] at hδ
    by_contra hcon
    apply hδ
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hp' : coeff x.1 (topComp n p) = 0
    · simp [hp']
    · by_cases hq' : coeff x.2 (topComp n q) = 0
      · simp [hq']
      · have hmem1 : x.1 ∈ (topComp n p).support := by simpa using hp'
        have hmem2 : x.2 ∈ (topComp n q).support := by simpa using hq'
        have hc1 := topComp_weight n hmem1
        have hc2 := topComp_weight n hmem2
        have h4 : x.1 + x.2 = δ := Finset.mem_antidiagonal.mp hx
        have h3 : wtE δ = wtE x.1 + wtE x.2 := by rw [← h4]; exact wtE_add _ _
        omega
  have hcoef : ∀ x ∈ Finset.antidiagonal δ,
      coeff x.1 (topComp n p) * coeff x.2 (topComp n q) = coeff x.1 p * coeff x.2 q := by
    intro x hx
    have hsum : x.1 + x.2 = δ := Finset.mem_antidiagonal.mp hx
    by_cases hp0 : coeff x.1 p = 0
    · have hp1 : coeff x.1 (topComp n p) = 0 := by
        rw [coeff_topComp]
        split_ifs with h
        · exact hp0
        · rfl
      rw [hp1, hp0]
      simp
    · by_cases hq0 : coeff x.2 q = 0
      · have hq1 : coeff x.2 (topComp n q) = 0 := by
          rw [coeff_topComp]
          split_ifs with h
          · exact hq0
          · rfl
        rw [hq1, hq0]
        simp
      · have hmem1 : x.1 ∈ p.support := by simpa using hp0
        have hmem2 : x.2 ∈ q.support := by simpa using hq0
        have h1 : wtE x.1 ≤ classicalDim n p := wtE_le_classicalDim n hmem1
        have h2 : wtE x.2 ≤ classicalDim n q := wtE_le_classicalDim n hmem2
        have h3 : wtE (x.1 + x.2) = wtE x.1 + wtE x.2 := wtE_add _ _
        have h4 : wtE (x.1 + x.2) = classicalDim n p + classicalDim n q := by
          rw [hsum]; exact hwt
        have he1 : wtE x.1 = classicalDim n p := by omega
        have he2 : wtE x.2 = classicalDim n q := by omega
        rw [coeff_topComp, coeff_topComp, if_pos he1, if_pos he2]
  have hmem' : coeff δ (p * q) ≠ 0 := by
    have hδ' : ∑ x ∈ Finset.antidiagonal δ,
        coeff x.1 (topComp n p) * coeff x.2 (topComp n q) ≠ 0 := by
      rwa [MvPolynomial.coeff_mul] at hδ
    rw [MvPolynomial.coeff_mul, ← Finset.sum_congr rfl (fun x hx => hcoef x hx)]
    exact hδ'
  have h6 : δ ∈ (p * q).support := by simpa using hmem'
  have h5 : wtE δ ≤ classicalDim n (p * q) := wtE_le_classicalDim n h6
  omega

end Coord

section Deriv

variable {n : ℕ}

theorem shiftJet_injective (μ : Fin 4) : Function.Injective (shiftJet μ) := by
  intro a b hab
  have h1 : (shiftJet μ a) μ = (shiftJet μ b) μ := congrFun hab μ
  simp only [shiftJet, Function.update_self] at h1
  have hμ : a μ = b μ := by omega
  funext ν
  by_cases hν : ν = μ
  · subst hν; exact hμ
  · have h2 := congrFun hab ν
    simp only [shiftJet, Function.update_apply, if_neg hν] at h2
    exact h2

/-- One `μ`-step raise of the jet variable `z`. -/
abbrev raiseVar (μ : Fin 4) (z : Jet n) : Jet n := (z.1, z.2.1, shiftJet μ z.2.2)

theorem raiseVar_ne (μ : Fin 4) (z : Jet n) : raiseVar μ z ≠ z := by
  intro hc
  have h := congrArg (fun t : Jet n => t.2.2 μ) hc
  simp only [shiftJet, Function.update_self] at h
  omega

theorem raiseVar_depth (μ : Fin 4) (z : Jet n) : (raiseVar μ z).2.2 μ = z.2.2 μ + 1 := by
  simp [shiftJet]

theorem raiseVar_injective (μ : Fin 4) {z z' : Jet n}
    (h : raiseVar μ z = raiseVar μ z') : z = z' := by
  simp only [raiseVar, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  exact Prod.ext_iff.mpr ⟨e1, Prod.ext_iff.mpr ⟨e2, shiftJet_injective μ e3⟩⟩

/-- The multi-index obtained from `s` by replacing one factor of `z` by its
`μ`-raised successor. -/
noncomputable def raisedIdx (μ : Fin 4) (s : Jet n →₀ ℕ) (z : Jet n) : Jet n →₀ ℕ :=
  (s - Finsupp.single z 1) + Finsupp.single (raiseVar μ z) 1

theorem raisedIdx_apply (μ : Fin 4) (s : Jet n →₀ ℕ) (z u : Jet n) :
    raisedIdx μ s z u
      = (s u - (if z = u then 1 else 0)) + (if raiseVar μ z = u then 1 else 0) := by
  simp [raisedIdx, Finsupp.single_apply]

/-- The `μ`-th formal partial derivative on `CoordPoly n`, as a derivation. -/
noncomputable def coordDerivD (μ : Fin 4) :
    Derivation ℂ (CoordPoly n) (CoordPoly n) :=
  MvPolynomial.mkDerivation ℂ
    (fun i => MvPolynomial.monomial (Finsupp.single (raiseVar μ i) 1) (1 : ℂ))

theorem coordDerivD_X (μ : Fin 4) (i : Jet n) :
    coordDerivD μ (MvPolynomial.X i)
      = MvPolynomial.monomial (Finsupp.single (raiseVar μ i) 1) (1 : ℂ) := by
  simp [coordDerivD]

theorem coordDerivD_monomial (μ : Fin 4) (s : Jet n →₀ ℕ) (r : ℂ) :
    coordDerivD μ (MvPolynomial.monomial s r)
      = r • ∑ i ∈ s.support, (s i : ℂ) • MvPolynomial.monomial (raisedIdx μ s i) (1 : ℂ) := by
  have hi : ∀ (i : Jet n) (k : ℕ),
      MvPolynomial.monomial (s - Finsupp.single i 1) (k : ℂ)
        • MvPolynomial.monomial (Finsupp.single (raiseVar μ i) 1) (1 : ℂ)
      = (k : ℂ) • MvPolynomial.monomial
          ((s - Finsupp.single i 1) + Finsupp.single (raiseVar μ i) 1) (1 : ℂ) := by
    intro i k
    rw [smul_eq_mul, MvPolynomial.monomial_mul, mul_one, MvPolynomial.smul_monomial]
    simp
  unfold raisedIdx coordDerivD
  rw [MvPolynomial.mkDerivation_monomial]
  refine congrArg (r • ·) ?_
  show ∑ i ∈ s.support,
      (MvPolynomial.monomial (s - Finsupp.single i 1) (s i : ℂ))
        • MvPolynomial.monomial (Finsupp.single (raiseVar μ i) 1) (1 : ℂ)
    = ∑ i ∈ s.support, (s i : ℂ) • MvPolynomial.monomial
        ((s - Finsupp.single i 1) + Finsupp.single (raiseVar μ i) 1) (1 : ℂ)
  exact Finset.sum_congr rfl fun i _ => hi i (s i)

/-- The underlying linear map of the commutator of two coordinate derivations. -/
noncomputable def commDerivLin (μ ν : Fin 4) : CoordPoly n →ₗ[ℂ] CoordPoly n where
  toFun := fun p => coordDerivD μ (coordDerivD ν p) - coordDerivD ν (coordDerivD μ p)
  map_add' := by
    intro p q
    simp only [map_add]
    abel
  map_smul' := by
    intro c p
    simp only [Derivation.map_smul, RingHom.id_apply, smul_sub]

theorem commDerivLin_leibniz (μ ν : Fin 4) (a b : CoordPoly n) :
    commDerivLin μ ν (a * b) = a • commDerivLin μ ν b + b • commDerivLin μ ν a := by
  have e1 : commDerivLin μ ν (a * b)
      = coordDerivD μ (coordDerivD ν (a * b))
        - coordDerivD ν (coordDerivD μ (a * b)) := rfl
  have e2 : (a : CoordPoly n) • commDerivLin μ ν b
      = a • (coordDerivD μ (coordDerivD ν b) - coordDerivD ν (coordDerivD μ b)) := rfl
  have e3 : (b : CoordPoly n) • commDerivLin μ ν a
      = b • (coordDerivD μ (coordDerivD ν a) - coordDerivD ν (coordDerivD μ a)) := rfl
  rw [e1, e2, e3]
  simp only [Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- The commutator of two coordinate derivations, as a derivation. -/
noncomputable def commDeriv (μ ν : Fin 4) :
    Derivation ℂ (CoordPoly n) (CoordPoly n) where
  toLinearMap := commDerivLin μ ν
  map_one_eq_zero' := by simp [commDerivLin]
  leibniz' := commDerivLin_leibniz μ ν

theorem commDeriv_apply (μ ν : Fin 4) (p : CoordPoly n) :
    commDeriv μ ν p
      = coordDerivD μ (coordDerivD ν p) - coordDerivD ν (coordDerivD μ p) := rfl

theorem coordDerivD_comm (μ ν : Fin 4) (p : CoordPoly n) :
    coordDerivD μ (coordDerivD ν p) = coordDerivD ν (coordDerivD μ p) := by
  have hX : ∀ w : Jet n, commDeriv μ ν (MvPolynomial.X w) = 0 := by
    intro w
    rw [commDeriv_apply, coordDerivD_X, coordDerivD_X]
    have h1 : coordDerivD μ (MvPolynomial.monomial (Finsupp.single (raiseVar ν w) 1) (1 : ℂ))
        = MvPolynomial.monomial (Finsupp.single (raiseVar μ (raiseVar ν w)) 1) (1 : ℂ) := by
      rw [coordDerivD_monomial]
      simp [raisedIdx, Finsupp.single_apply,
        Finsupp.support_single_ne_zero (raiseVar ν w) (by norm_num : (1 : ℕ) ≠ 0)]
    have h2 : coordDerivD ν (MvPolynomial.monomial (Finsupp.single (raiseVar μ w) 1) (1 : ℂ))
        = MvPolynomial.monomial (Finsupp.single (raiseVar ν (raiseVar μ w)) 1) (1 : ℂ) := by
      rw [coordDerivD_monomial]
      simp [raisedIdx, Finsupp.single_apply,
        Finsupp.support_single_ne_zero (raiseVar μ w) (by norm_num : (1 : ℕ) ≠ 0)]
    rw [h1, h2]
    have hwr : raiseVar μ (raiseVar ν w) = raiseVar ν (raiseVar μ w) := by
      obtain ⟨νw, aw, αw⟩ := w
      simp only [raiseVar, Prod.mk.injEq, true_and]
      funext ρ
      by_cases hρμ : ρ = μ <;> by_cases hρν : ρ = ν
      · have hμν : μ = ν := hρμ.symm.trans hρν
        subst hμν
        simp [shiftJet, Function.update_apply, hρν]
      · have hμν : μ ≠ ν := fun h => hρν (h ▸ hρμ)
        simp [shiftJet, Function.update_apply, hρμ, hμν]
      · have hνμ : ν ≠ μ := fun h => hρμ (h ▸ hρν)
        simp [shiftJet, Function.update_apply, hρν, hνμ]
      · simp [shiftJet, Function.update_apply, hρμ, hρν]
    rw [hwr, sub_self]
  have h0 : commDeriv μ ν = 0 :=
    MvPolynomial.derivation_ext hX
  have hzero : ∀ q : CoordPoly n,
      (0 : Derivation ℂ (CoordPoly n) (CoordPoly n)) q = 0 := by
    intro q
    simp
  have hp := DFunLike.congr_fun h0 p
  rw [commDeriv_apply] at hp
  rw [hzero p] at hp
  exact sub_eq_zero.mp hp

theorem coordDerivD_leibniz (μ : Fin 4) (f g : CoordPoly n) :
    coordDerivD μ (f * g) = coordDerivD μ f * g + f * coordDerivD μ g := by
  rw [Derivation.leibniz (coordDerivD μ) f g]
  simp only [smul_eq_mul]
  ring

/-- Judge form: the `μ`-th coordinate derivation as a `ℂ`-linear map. -/
noncomputable def coordDeriv (μ : Fin 4) : CoordPoly n →ₗ[ℂ] CoordPoly n :=
  coordDerivD μ |>.toLinearMap

theorem coordDeriv_comm (μ ν : Fin 4) (f : CoordPoly n) :
    coordDeriv μ (coordDeriv ν f) = coordDeriv ν (coordDeriv μ f) :=
  coordDerivD_comm μ ν f

theorem coordDeriv_leibniz (μ : Fin 4) (f g : CoordPoly n) :
    coordDeriv μ (f * g) = coordDeriv μ f * g + f * coordDeriv μ g :=
  coordDerivD_leibniz μ f g

theorem wtE_split {s : Jet n →₀ ℕ} {z : Jet n} (hz : z ∈ s.support) :
    s = (s - Finsupp.single z 1) + Finsupp.single z 1 := by
  ext u
  by_cases hu : u = z
  · rw [hu]
    have hsz : 1 ≤ s z := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
    simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    omega
  · simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, hu, Ne.symm hu]

theorem wtE_raisedIdx (μ : Fin 4) (s : Jet n →₀ ℕ) (z : Jet n) (hz : z ∈ s.support) :
    wtE (raisedIdx μ s z) = wtE s + 1 := by
  have h1 : wtE s = wtE (s - Finsupp.single z 1) + wtVar z := by
    have hsplit := wtE_split hz
    calc wtE s = wtE ((s - Finsupp.single z 1) + Finsupp.single z 1) := congrArg wtE hsplit
      _ = wtE (s - Finsupp.single z 1) + wtE (Finsupp.single z 1) := wtE_add _ _
      _ = wtE (s - Finsupp.single z 1) + wtVar z := by rw [wtE_single, one_mul]
  have h2 : wtVar (raiseVar μ z) = wtVar z + 1 := wtVar_shift μ z
  calc wtE (raisedIdx μ s z)
      = wtE ((s - Finsupp.single z 1) + Finsupp.single (raiseVar μ z) 1) := rfl
    _ = wtE (s - Finsupp.single z 1) + wtVar (raiseVar μ z) := by
        rw [wtE_add, wtE_single, one_mul]
    _ = wtE (s - Finsupp.single z 1) + (wtVar z + 1) := by rw [h2]
    _ = wtE s + 1 := by omega

/-- Largest `μ`-depth of a variable appearing in `s`. -/
noncomputable def jetDepthMax (μ : Fin 4) (s : Jet n →₀ ℕ) : ℕ :=
  s.support.sup fun z => z.2.2 μ

theorem jetDepthMax_le {μ : Fin 4} {s : Jet n →₀ ℕ} {z : Jet n} (hz : z ∈ s.support) :
    z.2.2 μ ≤ jetDepthMax μ s := Finset.le_sup (f := fun w => w.2.2 μ) hz

/-- Uniqueness of the pair producing a raised multi-index, at maximal depth. -/
theorem raisedIdx_unique {μ : Fin 4} {s s' : Jet n →₀ ℕ} {z z' : Jet n}
    (hz : z ∈ s.support) (hz' : z' ∈ s'.support)
    (hs : ∀ w ∈ s.support, w.2.2 μ ≤ z'.2.2 μ)
    (h : raisedIdx μ s z = raisedIdx μ s' z') : s = s' ∧ z = z' := by
  have hwne : raiseVar μ z' ≠ z' := raiseVar_ne μ z'
  have hwdepth : (raiseVar μ z').2.2 μ = z'.2.2 μ + 1 := raiseVar_depth μ z'
  have hv' : raisedIdx μ s' z' (raiseVar μ z') = s' (raiseVar μ z') + 1 := by
    rw [raisedIdx_apply, if_neg (Ne.symm hwne),
      if_pos (rfl : raiseVar μ z' = raiseVar μ z'), Nat.sub_zero]
  have hvge : 1 ≤ raisedIdx μ s z (raiseVar μ z') := by rw [h, hv']; omega
  have hvz : raisedIdx μ s z (raiseVar μ z')
      = (s (raiseVar μ z') - (if z = raiseVar μ z' then 1 else 0))
        + (if raiseVar μ z = raiseVar μ z' then 1 else 0) :=
    raisedIdx_apply _ _ _ _
  have hc := hvge
  rw [hvz] at hc
  by_cases hwz : raiseVar μ z' = raiseVar μ z
  · have hzz : z = z' := (raiseVar_injective μ hwz).symm
    refine ⟨?_, hzz⟩
    rw [hzz] at h
    ext u
    have h1 : raisedIdx μ s z' u = raisedIdx μ s' z' u := DFunLike.congr_fun h u
    rw [raisedIdx_apply μ s z' u, raisedIdx_apply μ s' z' u] at h1
    by_cases hu : u = z'
    · rw [if_pos hu.symm] at h1
      by_cases hw2 : raiseVar μ z' = u
      · rw [if_pos hw2] at h1
        have hzu : z = u := hzz.trans hu.symm
        rw [hzu] at hz
        rw [← hu] at hz'
        have hsu : 1 ≤ s u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
        have hs'u : 1 ≤ s' u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz')
        omega
      · rw [if_neg hw2] at h1
        have hzu : z = u := hzz.trans hu.symm
        rw [hzu] at hz
        rw [← hu] at hz'
        have hsu : 1 ≤ s u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
        have hs'u : 1 ≤ s' u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz')
        omega
    · rw [if_neg (Ne.symm hu)] at h1
      by_cases hw2 : raiseVar μ z' = u
      · rw [if_pos hw2] at h1; omega
      · rw [if_neg hw2] at h1; omega
  · rw [if_neg (Ne.symm hwz), Nat.add_zero] at hc
    have hsw : 1 ≤ s (raiseVar μ z') := by
      by_cases hwz2 : z = raiseVar μ z'
      · rw [if_pos hwz2] at hc; omega
      · rw [if_neg hwz2] at hc; omega
    have hwmem : raiseVar μ z' ∈ s.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    exact absurd (hs _ hwmem) (by rw [hwdepth]; omega)

/-- Nonvanishing of the coordinate derivation away from the constants. -/
theorem coordDerivD_ne_zero {μ : Fin 4} {q : CoordPoly n}
    (hq : ∃ s ∈ q.support, s.support.Nonempty) : coordDerivD μ q ≠ 0 := by
  classical
  intro h0
  obtain ⟨s0, hs0mem, hs0ne⟩ := hq
  have hs0nz : s0 ≠ 0 := by
    intro hc
    rw [hc] at hs0ne
    simp at hs0ne
  set S : Finset (Jet n →₀ ℕ) := q.support.filter fun s => s.support.Nonempty with hSdef
  have hSne : S.Nonempty := ⟨s0, by simp [hSdef, hs0mem, hs0nz]⟩
  obtain ⟨sstar, hsmem, hsmax⟩ :=
    Finset.exists_max_image S (fun s => jetDepthMax μ s) hSne
  have hssupp : sstar.support.Nonempty := (Finset.mem_filter.mp hsmem).2
  obtain ⟨zstar, hzmem, hzmax⟩ :=
    Finset.exists_max_image sstar.support (fun z => z.2.2 μ) hssupp
  have hzD : zstar.2.2 μ = jetDepthMax μ sstar :=
    le_antisymm (jetDepthMax_le hzmem)
      (Finset.sup_le fun w hw => hzmax w hw)
  set estar := raisedIdx μ sstar zstar with hedef
  have hbound : ∀ s ∈ q.support, ∀ w ∈ s.support, w.2.2 μ ≤ zstar.2.2 μ := by
    intro s hsmem w hwmem
    by_cases hsne : s.support.Nonempty
    · have hSinS : s ∈ S := Finset.mem_filter.mpr ⟨hsmem, hsne⟩
      calc w.2.2 μ ≤ jetDepthMax μ s := jetDepthMax_le hwmem
        _ ≤ jetDepthMax μ sstar := hsmax s hSinS
        _ = zstar.2.2 μ := hzD.symm
    · exact absurd hwmem (fun hm => hsne ⟨w, hm⟩)
  have hexpand : coordDerivD μ q
      = ∑ s ∈ q.support, coordDerivD μ (MvPolynomial.monomial s (MvPolynomial.coeff s q)) := by
    calc coordDerivD μ q
        = coordDerivD μ (∑ s ∈ q.support,
            MvPolynomial.monomial s (MvPolynomial.coeff s q)) :=
            congrArg (coordDerivD μ) (MvPolynomial.as_sum q)
      _ = ∑ s ∈ q.support, coordDerivD μ (MvPolynomial.monomial s (MvPolynomial.coeff s q)) := by
            simp only [map_sum]
  have hcoeff : MvPolynomial.coeff estar (coordDerivD μ q)
      = (MvPolynomial.coeff sstar q : ℂ) * (sstar zstar : ℂ) := by
    rw [hexpand, MvPolynomial.coeff_sum]
    refine (Finset.sum_eq_single sstar ?_ ?_).trans ?_
    · intro s hsmem' hne
      rw [coordDerivD_monomial, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
      have key : ∀ z ∈ s.support,
          MvPolynomial.coeff estar ((s z : ℂ) •
            MvPolynomial.monomial (raisedIdx μ s z) (1 : ℂ)) = 0 := by
        intro z hz
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have hne2 : raisedIdx μ s z ≠ raisedIdx μ sstar zstar := by
          intro hc'
          exact hne (raisedIdx_unique (s := s) (s' := sstar)
            (z := z) (z' := zstar) hz hzmem (hbound s hsmem') hc').1
        simp [MvPolynomial.coeff_monomial, hedef, hne2, Ne.symm hne2]
      exact mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero key))
    · intro hcontra; exact absurd (Finset.mem_filter.mp hsmem).1 hcontra
    · rw [coordDerivD_monomial, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
      have hz1 : ∀ z ∈ sstar.support, z ≠ zstar →
          MvPolynomial.coeff estar ((sstar z : ℂ) •
            MvPolynomial.monomial (raisedIdx μ sstar z) (1 : ℂ)) = 0 := by
        intro z hzm hne
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have hne2 : raisedIdx μ sstar z ≠ raisedIdx μ sstar zstar := by
          intro hc2
          obtain ⟨_, hzz⟩ := raisedIdx_unique (s := sstar) (s' := sstar)
            (z := z) (z' := zstar) hzm hzmem
            (hbound sstar (Finset.mem_filter.mp hsmem).1) hc2
          exact hne hzz
        simp [MvPolynomial.coeff_monomial, hedef, hne2, Ne.symm hne2]
      rw [Finset.sum_eq_single zstar hz1 (fun h => absurd hzmem h)]
      simp [MvPolynomial.coeff_monomial, hedef]
  have hc1 : MvPolynomial.coeff sstar q ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hsmem).1
  have hc2 : (sstar zstar : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hzmem)
  rw [h0] at hcoeff
  simp only [MvPolynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero hc1 hc2) hcoeff.symm

end Deriv

end Judge.DeepMindCurvCoord
