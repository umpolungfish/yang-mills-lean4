module

import Judge.DeepMindFockDelta

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped ComplexConjugate
open MeasureTheory Measure Real Complex YM YangMills Fin DMYangMills Filter
open Judge.FockCCR
open scoped ENNReal NNReal

namespace Judge.FockFields


/-! ### Scalar helpers -/

theorem fock_rpow_one (a : ℝ) : Real.rpow 1 a = 1 := by
  show (1 : ℝ) ^ a = 1
  exact Real.one_rpow a

theorem fock_rpow_one_nat (a : ℝ) : Real.rpow (((0 : ℕ) + 1 : ℕ) : ℝ) a = 1 := by
  have h : (((0 : ℕ) + 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h]
  exact fock_rpow_one a

/-! ### The finite-particle domain -/

/-- A Fock vector is a finite-particle vector when all sufficiently high sectors vanish. -/
def finPartProp (u : YMHilb) : Prop := ∃ N : ℕ, ∀ k : ℕ, N < k → u k = 0

theorem finPartProp_add (u v : YMHilb) (hu : finPartProp u) (hv : finPartProp v) :
    finPartProp (u + v) := by
  obtain ⟨Nu, huN⟩ := hu
  obtain ⟨Nv, hvN⟩ := hv
  refine ⟨max Nu Nv, fun k hk => ?_⟩
  rw [hilb_add_apply, huN k (by omega), hvN k (by omega)]
  simp

theorem finPartProp_smul (c : ℂ) (u : YMHilb) (hu : finPartProp u) :
    finPartProp (c • u) := by
  obtain ⟨N, hN⟩ := hu
  refine ⟨N, fun k hk => ?_⟩
  rw [hilb_smul_apply, hN k hk]
  simp

theorem finPartProp_zero : finPartProp (0 : YMHilb) :=
  ⟨0, fun _ _ => rfl⟩

/-- The finite-particle domain, a complex subspace of the Fock space. -/
noncomputable def finPartDomain : Submodule ℂ YMHilb where
  carrier := {u | finPartProp u}
  add_mem' := fun ha hb => finPartProp_add _ _ ha hb
  zero_mem' := finPartProp_zero
  smul_mem' := fun c x hx => finPartProp_smul c x hx

theorem finPartProp_vacuumF : finPartProp vacuumF :=
  ⟨0, fun k hk => sectorVec_of_ne (b := k) (Nat.ne_of_gt hk) vacuumSector⟩

/-! ### Zero sectors -/

/-- An element whose squared norm is bounded by zero is zero. -/
theorem eq_zero_of_norm_sq_le_zero {n : ℕ} (x : SectorL2 n) (h : ‖x‖ ^ 2 ≤ 0) : x = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem creSec_zero (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) : creSec n m hm hmm (0 : SectorL2 n) = 0 := by
  have h1 := norm_creSec_sq_le n m hm hmm (0 : SectorL2 n)
  rw [norm_zero] at h1
  exact eq_zero_of_norm_sq_le_zero _ (by simpa using h1)

theorem annSec_zero (n : ℕ) (m : Mom3 → ℂ) (hm : Measurable m)
    (hmm : MemLp m 2 shellMeasure) : annSec n m hm hmm (0 : SectorL2 (n + 1)) = 0 := by
  have h1 := norm_annSec_sq_le n m hm hmm (0 : SectorL2 (n + 1))
  rw [norm_zero] at h1
  exact eq_zero_of_norm_sq_le_zero _ (by simpa using h1)

/-! ### The tail inequality -/

theorem tsum_succ_le (f : ℕ → ℝ) (hf : Summable f) (hpos : ∀ k, 0 ≤ f k) :
    ∑' k, f (k + 1) ≤ ∑' k, f k := by
  have hsplit := hf.sum_add_tsum_nat_add 1
  have hr : ∑ i ∈ Finset.range 1, f i = f 0 := by simp
  rw [hr] at hsplit
  linarith [hpos 0]

/-! ### The creation field operator -/

/-- Component function of the smeared creation field operator. -/
noncomputable def creFval (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) : ∀ k : ℕ, SectorL2 k :=
  fun k => match k with
    | 0 => 0
    | (j + 1) => creSec j m hm hmm (u j)

theorem memlp_creF_val (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : Memℓp (creFval m hm hmm u) 2 := by
  obtain ⟨N, hN⟩ := hu
  refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by norm_num)
  refine Set.Finite.subset (Set.finite_Iic (N + 1)) ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exact Set.mem_Iic.mpr (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hk' : creSec j m hm hmm (u j) ≠ 0 := hk
    by_cases hjN : N < j
    · exact absurd hk' (by rw [hN j hjN, creSec_zero j m hm hmm]; simp)
    · exact Set.mem_Iic.mpr (by omega)

/-- Smeared creation field operator on the finite-particle domain. -/
noncomputable def creF (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : YMHilb :=
  ⟨creFval m hm hmm u, memlp_creF_val m hm hmm u hu⟩

theorem creF_memlp (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) :
    Memℓp (fun k => creF m hm hmm u hu k) 2 := memlp_creF_val m hm hmm u hu

theorem creF_apply_zero (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : creF m hm hmm u hu 0 = 0 := rfl

theorem creF_apply_succ (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) (j : ℕ) :
    creF m hm hmm u hu (j + 1) = creSec j m hm hmm (u j) := rfl

/-! ### The annihilation field operator -/

theorem memlp_annF_val (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) :
    Memℓp (fun k => annSec k m hm hmm (u (k + 1))) 2 := by
  obtain ⟨N, hN⟩ := hu
  refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by norm_num)
  refine Set.Finite.subset (Set.finite_Iic N) ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  have hk' : annSec k m hm hmm (u (k + 1)) ≠ 0 := hk
  have hu1 : u (k + 1) ≠ 0 := fun h0 => hk' (by rw [h0]; exact annSec_zero k m hm hmm)
  have hkN : k + 1 ≤ N := le_of_not_gt (fun hlt => hu1 (hN (k + 1) hlt))
  refine Set.mem_Iic.mpr ?_
  omega

/-- Smeared annihilation field operator on the finite-particle domain. -/
noncomputable def annF (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : YMHilb :=
  ⟨fun k => annSec k m hm hmm (u (k + 1)), memlp_annF_val m hm hmm u hu⟩

theorem annF_memlp (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) :
    Memℓp (fun k => annF m hm hmm u hu k) 2 := memlp_annF_val m hm hmm u hu

theorem annF_apply (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) (k : ℕ) :
    annF m hm hmm u hu k = annSec k m hm hmm (u (k + 1)) := rfl

/-! ### Norm bounds on the field operators -/

theorem norm_creF_sq_le (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) (N : ℕ) (hN : ∀ k : ℕ, N < k → u k = 0) :
    ‖creF m hm hmm u hu‖ ^ 2
      ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖u‖ ^ 2 := by
  have h2r : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by simp
  have hnF : ‖creF m hm hmm u hu‖ ^ 2 = ∑' k : ℕ, ‖creF m hm hmm u hu k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp) (creF m hm hmm u hu)
    rw [h2r] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have hsumF : Summable (fun k : ℕ => ‖creF m hm hmm u hu k‖ ^ 2) := by
    have h := (creF_memlp m hm hmm u hu).summable (by simp : (0 : ℝ) < ((2 : ℝ≥0∞)).toReal)
    rw [h2r] at h
    exact h.congr fun k => Real.rpow_natCast _ 2
  have hsumU : Summable (fun k : ℕ => ‖(u : YMHilb) k‖ ^ 2) := by
    have hmem : Memℓp (↑u : ∀ i, SectorL2 i) 2 := u.property
    have h := hmem.summable (by simp : (0 : ℝ) < ((2 : ℝ≥0∞)).toReal)
    rw [h2r] at h
    exact h.congr fun k => Real.rpow_natCast _ 2
  have hsumF1 : Summable (fun j : ℕ => ‖creF m hm hmm u hu (j + 1)‖ ^ 2) :=
    hsumF.comp_injective (fun a b h => by omega)
  have hnu : ‖u‖ ^ 2 = ∑' k : ℕ, ‖(u : YMHilb) k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp) u
    rw [h2r] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have hK : 0 ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hpt : ∀ j : ℕ,
      ‖creF m hm hmm u hu (j + 1)‖ ^ 2
        ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖(u : YMHilb) j‖ ^ 2 := by
    intro j
    rw [creF_apply_succ]
    by_cases hjN : N < j
    · rw [hN j hjN, creSec_zero j m hm hmm, norm_zero]
      simp
    · have hjle : j ≤ N := Nat.le_of_not_gt hjN
      have hcoef : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        have h2 : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (((N : ℕ) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have h3 : (((N : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [← h3]
        exact h2
      calc ‖creSec j m hm hmm (u j)‖ ^ 2
          ≤ (((j : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2
              * ‖(u : YMHilb) j‖ ^ 2 :=
            norm_creSec_sq_le j m hm hmm (u j)
        _ ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
              * ‖(u : YMHilb) j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef
                (sq_nonneg (eLpNorm m 2 shellMeasure).toReal))
              (pow_two_nonneg (‖(u : YMHilb) j‖))
  have hshiftF : ∑' k : ℕ, ‖creF m hm hmm u hu k‖ ^ 2
      = ∑' j : ℕ, ‖creF m hm hmm u hu (j + 1)‖ ^ 2 := by
    have h := hsumF.sum_add_tsum_nat_add 1
    have hr : ∑ i ∈ Finset.range 1, ‖creF m hm hmm u hu i‖ ^ 2 = 0 := by
      simp [creF_apply_zero]
    rw [hr, zero_add] at h
    exact h.symm
  have hsumG : Summable (fun k : ℕ =>
      ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖(u : YMHilb) k‖ ^ 2) :=
    Summable.mul_left (((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2) hsumU
  calc ‖creF m hm hmm u hu‖ ^ 2 = ∑' k : ℕ, ‖creF m hm hmm u hu k‖ ^ 2 := hnF
    _ = ∑' j : ℕ, ‖creF m hm hmm u hu (j + 1)‖ ^ 2 := hshiftF
    _ ≤ ∑' j : ℕ, ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * ‖(u : YMHilb) j‖ ^ 2 :=
        Summable.tsum_le_tsum hpt hsumF1 hsumG
    _ = ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * ∑' j : ℕ, ‖(u : YMHilb) j‖ ^ 2 := by
        rw [tsum_mul_left]
    _ = ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖u‖ ^ 2 := by
        rw [← hnu]

theorem norm_annF_sq_le (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) (N : ℕ) (hN : ∀ k : ℕ, N < k → u k = 0) :
    ‖annF m hm hmm u hu‖ ^ 2
      ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖u‖ ^ 2 := by
  have h2r : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by simp
  have hnA : ‖annF m hm hmm u hu‖ ^ 2 = ∑' k : ℕ, ‖annF m hm hmm u hu k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp) (annF m hm hmm u hu)
    rw [h2r] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have hsumA : Summable (fun k : ℕ => ‖annF m hm hmm u hu k‖ ^ 2) := by
    have h := (annF_memlp m hm hmm u hu).summable (by simp : (0 : ℝ) < ((2 : ℝ≥0∞)).toReal)
    rw [h2r] at h
    exact h.congr fun k => Real.rpow_natCast _ 2
  have hsumU : Summable (fun k : ℕ => ‖(u : YMHilb) k‖ ^ 2) := by
    have hmem : Memℓp (↑u : ∀ i, SectorL2 i) 2 := u.property
    have h := hmem.summable (by simp : (0 : ℝ) < ((2 : ℝ≥0∞)).toReal)
    rw [h2r] at h
    exact h.congr fun k => Real.rpow_natCast _ 2
  have hnu : ‖u‖ ^ 2 = ∑' k : ℕ, ‖(u : YMHilb) k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by simp) u
    rw [h2r] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have hshift : Summable (fun k : ℕ => ‖(u : YMHilb) (k + 1)‖ ^ 2) :=
    hsumU.comp_injective (fun a b h => by omega)
  have hptA : ∀ k : ℕ,
      ‖annF m hm hmm u hu k‖ ^ 2
        ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
            * ‖(u : YMHilb) (k + 1)‖ ^ 2 := by
    intro k
    rw [annF_apply]
    by_cases hkN : k + 1 ≤ N
    · have hcoef : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        have h2 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (((N : ℕ) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have h3 : (((N : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [← h3]
        exact h2
      calc ‖annSec k m hm hmm (u (k + 1))‖ ^ 2
          ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * (eLpNorm m 2 shellMeasure).toReal ^ 2
              * ‖(u : YMHilb) (k + 1)‖ ^ 2 :=
            norm_annSec_sq_le k m hm hmm (u (k + 1))
        _ ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
              * ‖(u : YMHilb) (k + 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef
                (sq_nonneg (eLpNorm m 2 shellMeasure).toReal))
              (pow_two_nonneg (‖(u : YMHilb) (k + 1)‖))
    · have h0 : u (k + 1) = 0 := hN (k + 1) (by omega)
      rw [h0, annSec_zero k m hm hmm, norm_zero]
      simp
  have hsumG2 : Summable (fun k : ℕ =>
      ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖(u : YMHilb) (k + 1)‖ ^ 2) :=
    Summable.mul_left (((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2) hshift
  have htail : ∑' k : ℕ, ‖(u : YMHilb) (k + 1)‖ ^ 2 ≤ ∑' k : ℕ, ‖(u : YMHilb) k‖ ^ 2 :=
    tsum_succ_le (fun j => ‖(u : YMHilb) j‖ ^ 2) hsumU (fun j => pow_two_nonneg _)
  calc ‖annF m hm hmm u hu‖ ^ 2 = ∑' k : ℕ, ‖annF m hm hmm u hu k‖ ^ 2 := hnA
    _ ≤ ∑' k : ℕ, ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * ‖(u : YMHilb) (k + 1)‖ ^ 2 :=
        Summable.tsum_le_tsum hptA hsumA hsumG2
    _ = ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * ∑' k : ℕ, ‖(u : YMHilb) (k + 1)‖ ^ 2 := by
        rw [tsum_mul_left]
    _ ≤ ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2
          * ∑' k : ℕ, ‖(u : YMHilb) k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((N : ℝ) + 1) * (eLpNorm m 2 shellMeasure).toReal ^ 2 * ‖u‖ ^ 2 := by
        rw [← hnu]

/-! ### Domain preservation -/

theorem finPart_creF (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : finPartProp (creF m hm hmm u hu) := by
  obtain ⟨N, hN⟩ := id hu
  refine ⟨N + 1, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]
    exact creF_apply_zero m hm hmm u hu
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [creF_apply_succ, hN j (by omega)]
    exact creSec_zero j m hm hmm

theorem finPart_annF (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure)
    (u : YMHilb) (hu : finPartProp u) : finPartProp (annF m hm hmm u hu) := by
  obtain ⟨N, hN⟩ := id hu
  refine ⟨N, fun k hk => ?_⟩
  rw [annF_apply, hN (k + 1) (by omega), annSec_zero k m hm hmm]

/-! ### The CCR at Fock level -/

/-- The zero-sector CCR: annihilating after creating returns the one-particle pairing. -/
theorem fockCCR_zero (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) (psi : SectorL2 0) :
    annSec 0 m hm hmm (creSec 0 m' hm' hmm' psi) = (pair m m') • psi := by
  have hL : (((annSec 0 m hm hmm (creSec 0 m' hm' hmm' psi) : SectorL2 0) :
        (Fin 0 → Mom3) → ℂ))
      =ᵐ[sectorMeasure 0] annCoe 0 m (((creSec 0 m' hm' hmm' psi : SectorL2 1) :
        (Fin 1 → Mom3) → ℂ)) :=
    MemLp.coeFn_toLp (memLp_annCoe 0 m hm hmm _)
  have hg : (((creSec 0 m' hm' hmm' psi : SectorL2 1) : (Fin 1 → Mom3) → ℂ))
      =ᵐ[sectorMeasure 1] creCoe 0 m' (psi : (Fin 0 → Mom3) → ℂ) :=
    MemLp.coeFn_toLp (memLp_creCoe 0 m' hm' hmm' psi)
  have hL2 : annCoe 0 m (((creSec 0 m' hm' hmm' psi : SectorL2 1) : (Fin 1 → Mom3) → ℂ))
      =ᵐ[sectorMeasure 0] annCoe 0 m (creCoe 0 m' (psi : (Fin 0 → Mom3) → ℂ)) :=
    annCoe_congr_ae' 0 m _ _ hg
      (sliceInt_ae 0 m hmm _ (memLp_creSec_coe 0 m' hm' hmm' psi))
      (sliceInt_ae 0 m hmm _ (memLp_creCoe 0 m' hm' hmm' psi))
  have hcore : ∀ p : Fin 0 → Mom3,
      annCoe 0 m (creCoe 0 m' (psi : (Fin 0 → Mom3) → ℂ)) p
        = pair m m' * ((psi : (Fin 0 → Mom3) → ℂ) p) := by
    intro p
    have hcc : ∀ q : Mom3, creCoe 0 m' (psi : (Fin 0 → Mom3) → ℂ) (consMom q p)
        = m' q * ((psi : (Fin 0 → Mom3) → ℂ) p) := by
      intro q
      simp only [creCoe]
      rw [fock_rpow_one_nat, Complex.ofReal_one, one_mul, Fin.sum_univ_one, consMom_zero,
        show (consMom q p ∘ ((0 : Fin 1).succAbove)) = p from funext fun i => i.elim0]
    simp only [annCoe]
    rw [fock_rpow_one_nat, Complex.ofReal_one, one_mul,
      integral_congr_ae (Filter.Eventually.of_forall fun q => by
        rw [hcc q, ← mul_assoc, mul_comm]),
      integral_const_mul]
    have hpair : ∫ q, conj (m q) * m' q ∂shellMeasure = pair m m' := rfl
    rw [hpair, mul_comm]
  refine Lp.ext ?_
  filter_upwards [hL.trans hL2, Lp.coeFn_smul (pair m m') psi] with p h1 h2
  rw [h1, hcore p, h2]
  simp

theorem annF_vacuumF (m : Mom3 → ℂ) (hm : Measurable m) (hmm : MemLp m 2 shellMeasure) :
    annF m hm hmm vacuumF finPartProp_vacuumF = 0 := by
  apply lp.ext
  funext k
  have hv : vacuumF (k + 1) = (0 : SectorL2 (k + 1)) :=
    sectorVec_of_ne (b := k + 1) (by simp) vacuumSector
  rw [annF_apply, hv]
  exact annSec_zero k m hm hmm

/-- The vacuum CCR at Fock level. -/
theorem vacuumCCR (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) :
    annF m hm hmm (creF m' hm' hmm' vacuumF finPartProp_vacuumF)
        (finPart_creF m' hm' hmm' vacuumF finPartProp_vacuumF)
      = (pair m m') • vacuumF := by
  apply lp.ext
  funext k
  rcases k with _ | j
  · rw [annF_apply, creF_apply_succ, hilb_smul_apply,
      show vacuumF 0 = vacuumSector from sectorVec_self 0 vacuumSector]
    exact fockCCR_zero m m' hm hm' hmm hmm' vacuumSector
  · rw [annF_apply, creF_apply_succ, hilb_smul_apply,
      show vacuumF (j + 1) = (0 : SectorL2 (j + 1)) from
        sectorVec_of_ne (b := j + 1) (by simp) vacuumSector,
      creSec_zero (j + 1) m' hm' hmm', annSec_zero (j + 1) m hm hmm, smul_zero]

/-- The vacuum two-point function of the smeared field operators equals the one-particle
pairing. -/
theorem vacuum_two_point (m m' : Mom3 → ℂ) (hm : Measurable m) (hm' : Measurable m')
    (hmm : MemLp m 2 shellMeasure) (hmm' : MemLp m' 2 shellMeasure) :
    inner ℂ vacuumF (annF m hm hmm (creF m' hm' hmm' vacuumF finPartProp_vacuumF)
        (finPart_creF m' hm' hmm' vacuumF finPartProp_vacuumF))
      = pair m m' := by
  rw [vacuumCCR m m' hm hm' hmm hmm', inner_smul_right, inner_self_eq_norm_sq_to_K,
    vacuumF_norm]
  simp

end Judge.FockFields
