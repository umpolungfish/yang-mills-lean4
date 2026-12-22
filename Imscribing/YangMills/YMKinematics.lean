module

import Mathlib

/-!
# YMKinematics: mass-shell kinematics and the Lorentz action

The Minkowski metric `eta` on `Fin 4`, the forward mass shell with
`omega p = sqrt (1 + p dot p)`, the Lorentz action `Tv Λ p` on the shell,
and the two identities that drive the invariance of the measure
`d³p / (2 * omega p)` under the Lorentz action:

* `omega (Tv Λ p) = Λ 0 0 * omega p + r4 Λ dot p` (time component),
* `det (Jm Λ p) = (Λ 0 0 * omega p + r4 Λ dot p) / omega p` (Jacobian).

Their ratio is exactly `1`, so the pullback of the shell measure along
`p ↦ Tv Λ p` is the shell measure itself.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open Matrix

noncomputable section

namespace YM


/-! ### The Minkowski metric -/

def dd : Fin 4 → ℝ := fun k => if k = 0 then 1 else -1

def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal dd

lemma dd_zero : dd 0 = 1 := rfl

lemma dd_succ (i : Fin 3) : dd i.succ = -1 := by
  show (if i.succ = 0 then (1:ℝ) else -1) = -1
  rw [if_neg (Fin.succ_ne_zero i)]

lemma dd_ne_zero {k : Fin 4} (hk : k ≠ 0) : dd k = -1 := by
  show (if k = 0 then (1:ℝ) else -1) = -1
  rw [if_neg hk]

lemma eta_apply (i j : Fin 4) : eta i j = if i = j then dd i else 0 := by
  simp [eta, Matrix.diagonal_apply]

/-- Sum over a row of eta times g: only the diagonal entry survives. -/
lemma eta_col_sum (i : Fin 4) (g : Fin 4 → ℝ) :
    ∑ k : Fin 4, (if i = k then dd i else 0) * g k = dd i * g i := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
  · intro hcon; exact absurd (Finset.mem_univ i) hcon

/-- Sum of g times a row of eta: only the diagonal entry survives. -/
lemma eta_row_sum (i : Fin 4) (g : Fin 4 → ℝ) :
    ∑ k : Fin 4, g k * (if k = i then dd k else 0) = g i * dd i := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro k _ hk; rw [if_neg hk]; ring
  · intro hcon; exact absurd (Finset.mem_univ i) hcon

lemma eta_sq : eta * eta = 1 := by
  ext i j
  simp only [Matrix.mul_apply, eta_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = 0 <;> simp [h0, dd]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; rw [if_pos rfl, if_neg hij]; ring
    · rw [if_neg (Ne.symm hk)]; ring

lemma eta_transpose : etaᵀ = eta := by
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · simp only [Matrix.transpose_apply, eta_apply, if_neg (Ne.symm h), if_neg h]

lemma eta_det_sq : eta.det ^ 2 = 1 := by
  rw [pow_two, ← Matrix.det_mul, eta_sq, Matrix.det_one]

lemma eta_det_ne_zero : eta.det ≠ 0 := by
  have h : eta.det ^ 2 = 1 := eta_det_sq
  intro h0
  rw [h0] at h
  norm_num at h

/-- Quadratic form of a 4×4 matrix. -/
def quad (M : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

lemma quad_eta_apply (x : Fin 4 → ℝ) :
    quad eta x = x 0 ^ 2 - ∑ i : Fin 3, x i.succ ^ 2 := by
  unfold quad
  simp only [Matrix.mulVec, dotProduct, eta_apply, Finset.mul_sum]
  have hsingle : ∀ i : Fin 4, ∑ j : Fin 4, x i * ((if i = j then dd i else 0) * x j)
      = dd i * x i ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hp : ((if i = i then (dd i) else (0:ℝ))) = dd i := if_pos rfl
      rw [hp]; ring
    · intro j _ hj; rw [if_neg (Ne.symm hj)]; ring
    · intro hcon; exact absurd (Finset.mem_univ i) hcon
  simp only [hsingle]
  rw [Fin.sum_univ_succ]
  simp only [dd_zero, dd_succ]
  have hneg : ∑ i : Fin 3, (-1:ℝ) * x i.succ ^ 2 = -∑ i : Fin 3, x i.succ ^ 2 := by
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (-1:ℝ) * x i.succ ^ 2
        = -(x i.succ ^ 2) := fun i _ => by ring
    rw [Finset.sum_congr rfl h2]
    exact Finset.sum_neg_distrib (fun i : Fin 3 => x i.succ ^ 2)
  rw [hneg]
  ring

lemma vecMul_eq_mulVec_transpose {m n : Type} [Fintype m] [Fintype n] (v : m → ℝ)
    (M : Matrix m n ℝ) : v ᵥ* M = Mᵀ *ᵥ v := by
  funext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma quad_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) (x : Fin 4 → ℝ) :
    quad eta (Λ *ᵥ x) = quad eta x := by
  unfold quad
  calc (Λ *ᵥ x) ⬝ᵥ (eta *ᵥ (Λ *ᵥ x))
      = (Λ *ᵥ x) ⬝ᵥ ((eta * Λ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = ((eta * Λ)ᵀ *ᵥ (Λ *ᵥ x)) ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose]
    _ = (((eta * Λ)ᵀ * Λ) *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = ((Λᵀ * eta * Λ) *ᵥ x) ⬝ᵥ x := by
        congr 1
        rw [Matrix.transpose_mul, eta_transpose]
    _ = (eta *ᵥ x) ⬝ᵥ x := by rw [hLor]
    _ = x ⬝ᵥ (eta *ᵥ x) := dotProduct_comm _ _
    _ = quad eta x := rfl

/-- The row law `ΛηΛᵀ = η` follows from the column law and invertibility. -/
lemma lorentz_row_law {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : Λ * eta * Λᵀ = eta := by
  have hstep : Λᵀ * eta = eta * Λ⁻¹ := by
    have h : (Λᵀ * eta * Λ) * Λ⁻¹ = eta * Λ⁻¹ := by rw [hLor]
    rw [mul_assoc, Matrix.mul_nonsing_inv Λ hu, mul_one] at h
    exact h
  have h1 : Λᵀ = Λᵀ * (eta * eta) := by rw [eta_sq, mul_one]
  have hLT : Λᵀ = eta * Λ⁻¹ * eta := by rw [h1, ← mul_assoc Λᵀ eta eta, hstep]
  rw [hLT, mul_assoc Λ eta ((eta * Λ⁻¹) * eta),
    ← mul_assoc eta (eta * Λ⁻¹) eta,
    ← mul_assoc eta eta (Λ⁻¹ : Matrix (Fin 4) (Fin 4) ℝ),
    eta_sq, one_mul,
    ← mul_assoc Λ (Λ⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) eta,
    Matrix.mul_nonsing_inv Λ hu, one_mul]

/-- Entry of `(Λ * eta)`: the eta row collapses to the diagonal entry. -/
lemma mulEta_apply (Λ : Matrix (Fin 4) (Fin 4) ℝ) (k l : Fin 4) :
    (Λ * eta) k l = Λ k l * dd l := by
  rw [Matrix.mul_apply]
  simp only [eta_apply, eta_row_sum]

lemma lorentz_row_law' {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (i j : Fin 4) :
    ∑ k : Fin 4, Λ i k * dd k * Λ j k = (if i = j then dd i else 0) := by
  have h : (Λ * eta * Λᵀ) i j = eta i j := congrFun (congrFun (lorentz_row_law hLor hu) i) j
  rw [eta_apply] at h
  have h1 : (Λ * eta * Λᵀ) i j = ∑ k : Fin 4, (∑ l : Fin 4, Λ i l * eta l k) * Λᵀ k j := by
    simp only [Matrix.mul_apply]
  rw [h1] at h
  have h2 : ∑ k : Fin 4, (∑ l : Fin 4, Λ i l * eta l k) * Λᵀ k j
      = ∑ k : Fin 4, (Λ i k * dd k) * Λ j k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, eta_apply, eta_row_sum]
  rw [h2] at h
  exact h

/-! ### Shell kinematics -/

def omega (p : Fin 3 → ℝ) : ℝ := Real.sqrt (1 + p ⬝ᵥ p)

def shellVec (p : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons (omega p) p

lemma dot_self_nonneg (p : Fin 3 → ℝ) : 0 ≤ p ⬝ᵥ p := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a := p i)

lemma omega_sq (p : Fin 3 → ℝ) : omega p ^ 2 = 1 + p ⬝ᵥ p := by
  rw [omega, Real.sq_sqrt (show 0 ≤ 1 + p ⬝ᵥ p by linarith [dot_self_nonneg p])]

lemma omega_pos (p : Fin 3 → ℝ) : 0 < omega p := by
  have h : 0 < 1 + p ⬝ᵥ p := by linarith [dot_self_nonneg p]
  exact Real.sqrt_pos.mpr h

lemma omega_ne_zero (p : Fin 3 → ℝ) : omega p ≠ 0 := ne_of_gt (omega_pos p)

lemma quad_eta_shellVec (p : Fin 3 → ℝ) : quad eta (shellVec p) = 1 := by
  rw [quad_eta_apply]
  simp only [shellVec]
  have hs : ∑ i : Fin 3, (Fin.cons (omega p) p : Fin 4 → ℝ) i.succ ^ 2 = p ⬝ᵥ p := by
    simp only [Fin.cons_succ, dotProduct, sq]
  rw [hs]
  simp only [Fin.cons_zero]
  rw [omega_sq]
  ring

variable (Λ : Matrix (Fin 4) (Fin 4) ℝ)

def u4 : Fin 3 → ℝ := fun i => Λ i.succ 0

def r4 : Fin 3 → ℝ := fun i => Λ 0 i.succ

def A3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Λ i.succ j.succ

def Tv (p : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (Λ *ᵥ shellVec p) i.succ

def Jm (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => A3 Λ i j + u4 Λ i * (p j / omega p)

lemma mulVec_shellVec (p : Fin 3 → ℝ) (k : Fin 4) :
    (Λ *ᵥ shellVec p) k = Λ k 0 * omega p + ∑ i : Fin 3, Λ k i.succ * p i := by
  simp only [Matrix.mulVec, dotProduct, shellVec]
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-! ### Entry consequences of the two Lorentz laws -/

lemma hLor_entry {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) (i j : Fin 4) :
    ∑ k : Fin 4, Λ k i * dd k * Λ k j = (if i = j then dd i else 0) := by
  have h : (Λᵀ * eta * Λ) i j = eta i j := congrFun (congrFun hLor i) j
  rw [eta_apply] at h
  have h1 : (Λᵀ * eta * Λ) i j = ∑ k : Fin 4, (∑ l : Fin 4, Λ l i * eta l k) * Λ k j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h1] at h
  have h2 : ∑ k : Fin 4, (∑ l : Fin 4, Λ l i * eta l k) * Λ k j
      = ∑ k : Fin 4, (Λ k i * dd k) * Λ k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eta_apply, eta_row_sum]
  rw [h2] at h
  exact h

lemma u4_dot {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) :
    u4 Λ ⬝ᵥ u4 Λ = Λ 0 0 ^ 2 - 1 := by
  have h := hLor_entry hLor 0 0
  rw [Fin.sum_univ_succ, if_pos (show (0 : Fin 4) = 0 by rfl), dd_zero] at h
  simp only [dd_succ] at h
  have hsum : ∑ i : Fin 3, Λ i.succ 0 * (-1) * Λ i.succ 0 = -(u4 Λ ⬝ᵥ u4 Λ) := by
    simp only [dotProduct, u4, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  rw [hsum] at h
  linear_combination (norm := ring_nf) h.symm

lemma r4_dot {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : r4 Λ ⬝ᵥ r4 Λ = Λ 0 0 ^ 2 - 1 := by
  have h := lorentz_row_law' hLor hu 0 0
  rw [Fin.sum_univ_succ, if_pos (show (0 : Fin 4) = 0 by rfl), dd_zero] at h
  simp only [dd_succ] at h
  have hsum : ∑ i : Fin 3, Λ 0 i.succ * (-1) * Λ 0 i.succ = -(r4 Λ ⬝ᵥ r4 Λ) := by
    simp only [dotProduct, r4, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  rw [hsum] at h
  linear_combination (norm := ring_nf) h.symm

lemma AtA_apply {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) (i j : Fin 3) :
    ∑ k : Fin 3, A3 Λ k i * A3 Λ k j = (if i = j then (1:ℝ) else 0) + r4 Λ i * r4 Λ j := by
  have h := hLor_entry hLor i.succ j.succ
  rw [Fin.sum_univ_succ] at h
  simp only [dd_zero, dd_succ] at h
  show ∑ k : Fin 3, A3 Λ k i * A3 Λ k j
      = (if i = j then (1:ℝ) else 0) + Λ 0 i.succ * Λ 0 j.succ
  by_cases hij : i = j
  · subst hij
    have hz : ∑ k : Fin 3, Λ k.succ i.succ * (-1) * Λ k.succ i.succ
        = -∑ k : Fin 3, A3 Λ k i * A3 Λ k i := by
      show ∑ k : Fin 3, Λ k.succ i.succ * (-1) * Λ k.succ i.succ
          = -∑ k : Fin 3, Λ k.succ i.succ * Λ k.succ i.succ
      have h2' : ∀ k ∈ (Finset.univ : Finset (Fin 3)), Λ k.succ i.succ * (-1) * Λ k.succ i.succ
          = -(Λ k.succ i.succ * Λ k.succ i.succ) := fun k _ => by ring
      rw [Finset.sum_congr rfl h2']
      exact Finset.sum_neg_distrib (fun k : Fin 3 => Λ k.succ i.succ * Λ k.succ i.succ)
    have h2 : ((if i.succ = i.succ then (-1:ℝ) else 0)) = -1 := if_pos rfl
    have h3 : ((if i = i then (1:ℝ) else 0)) = 1 := if_pos rfl
    rw [hz, h2] at h
    rw [h3]
    linear_combination (norm := ring_nf) h.symm
  · have hz : ∑ k : Fin 3, Λ k.succ i.succ * (-1) * Λ k.succ j.succ
        = -∑ k : Fin 3, A3 Λ k i * A3 Λ k j := by
      show ∑ k : Fin 3, Λ k.succ i.succ * (-1) * Λ k.succ j.succ
          = -∑ k : Fin 3, Λ k.succ i.succ * Λ k.succ j.succ
      have h2' : ∀ k ∈ (Finset.univ : Finset (Fin 3)), Λ k.succ i.succ * (-1) * Λ k.succ j.succ
          = -(Λ k.succ i.succ * Λ k.succ j.succ) := fun k _ => by ring
      rw [Finset.sum_congr rfl h2']
      exact Finset.sum_neg_distrib (fun k : Fin 3 => Λ k.succ i.succ * Λ k.succ j.succ)
    have hne : ¬(i.succ = j.succ) := by
      intro hcon
      have hv : (i:ℕ) + 1 = (j:ℕ) + 1 := congrArg Fin.val hcon
      exact hij (by omega)
    have h2 : ((if i.succ = j.succ then (-1:ℝ) else 0)) = 0 := if_neg hne
    have h3 : ((if i = j then (1:ℝ) else 0)) = 0 := if_neg hij
    rw [hz, h2] at h
    rw [h3]
    linear_combination (norm := ring_nf) h.symm

lemma Atu_apply {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) (j : Fin 3) :
    ∑ i : Fin 3, A3 Λ i j * u4 Λ i = Λ 0 0 * r4 Λ j := by
  have h := hLor_entry hLor 0 j.succ
  rw [Fin.sum_univ_succ] at h
  simp only [dd_zero, dd_succ] at h
  have hne : (0 : Fin 4) ≠ j.succ := by
    intro hcon
    exact Fin.succ_ne_zero j hcon.symm
  have h2 : ((if (0 : Fin 4) = j.succ then (1:ℝ) else (0:ℝ))) = 0 := if_neg hne
  rw [h2] at h
  have hz : ∑ i : Fin 3, Λ i.succ 0 * (-1) * Λ i.succ j.succ
      = -∑ i : Fin 3, A3 Λ i j * u4 Λ i := by
    show ∑ i : Fin 3, Λ i.succ 0 * (-1) * Λ i.succ j.succ
        = -∑ i : Fin 3, Λ i.succ j.succ * Λ i.succ 0
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Λ i.succ 0 * (-1) * Λ i.succ j.succ
        = -(Λ i.succ j.succ * Λ i.succ 0) := fun i _ => by ring
    rw [Finset.sum_congr rfl h3]
    exact Finset.sum_neg_distrib (fun i : Fin 3 => Λ i.succ j.succ * Λ i.succ 0)
  rw [hz] at h
  show ∑ i : Fin 3, A3 Λ i j * u4 Λ i = Λ 0 0 * Λ 0 j.succ
  linear_combination (norm := ring_nf) h.symm

lemma A3r4_apply {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (i : Fin 3) :
    ∑ j : Fin 3, A3 Λ i j * r4 Λ j = Λ 0 0 * u4 Λ i := by
  have h := lorentz_row_law' hLor hu i.succ 0
  rw [Fin.sum_univ_succ] at h
  simp only [dd_zero, dd_succ] at h
  have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
  have h2 : ((if i.succ = 0 then (-1:ℝ) else (0:ℝ))) = 0 := if_neg hne
  rw [h2] at h
  have hz : ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ 0 j.succ
      = -∑ j : Fin 3, A3 Λ i j * r4 Λ j := by
    show ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ 0 j.succ
        = -∑ j : Fin 3, Λ i.succ j.succ * Λ 0 j.succ
    have h3 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Λ i.succ j.succ * (-1) * Λ 0 j.succ
        = -(Λ i.succ j.succ * Λ 0 j.succ) := fun j _ => by ring
    rw [Finset.sum_congr rfl h3]
    exact Finset.sum_neg_distrib (fun j : Fin 3 => Λ i.succ j.succ * Λ 0 j.succ)
  rw [hz] at h
  show ∑ j : Fin 3, A3 Λ i j * r4 Λ j = Λ 0 0 * Λ i.succ 0
  linear_combination (norm := ring_nf) h.symm

lemma A3A3T_apply {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (i k : Fin 3) :
    ∑ j : Fin 3, A3 Λ i j * A3 Λ k j = (if i = k then (1:ℝ) else 0) + u4 Λ i * u4 Λ k := by
  have h := lorentz_row_law' hLor hu i.succ k.succ
  rw [Fin.sum_univ_succ] at h
  simp only [dd_zero, dd_succ] at h
  show ∑ j : Fin 3, A3 Λ i j * A3 Λ k j
      = (if i = k then (1:ℝ) else 0) + Λ i.succ 0 * Λ k.succ 0
  by_cases hij : i = k
  · subst hij
    have hz : ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ i.succ j.succ
        = -∑ j : Fin 3, A3 Λ i j * A3 Λ i j := by
      show ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ i.succ j.succ
          = -∑ j : Fin 3, Λ i.succ j.succ * Λ i.succ j.succ
      have h2' : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Λ i.succ j.succ * (-1) * Λ i.succ j.succ
          = -(Λ i.succ j.succ * Λ i.succ j.succ) := fun j _ => by ring
      rw [Finset.sum_congr rfl h2']
      exact Finset.sum_neg_distrib (fun j : Fin 3 => Λ i.succ j.succ * Λ i.succ j.succ)
    have h2 : ((if i.succ = i.succ then (-1:ℝ) else 0)) = -1 := if_pos rfl
    have h3 : ((if i = i then (1:ℝ) else 0)) = 1 := if_pos rfl
    rw [hz, h2] at h
    rw [h3]
    linear_combination (norm := ring_nf) h.symm
  · have hz : ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ k.succ j.succ
        = -∑ j : Fin 3, A3 Λ i j * A3 Λ k j := by
      show ∑ j : Fin 3, Λ i.succ j.succ * (-1) * Λ k.succ j.succ
          = -∑ j : Fin 3, Λ i.succ j.succ * Λ k.succ j.succ
      have h2' : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Λ i.succ j.succ * (-1) * Λ k.succ j.succ
          = -(Λ i.succ j.succ * Λ k.succ j.succ) := fun j _ => by ring
      rw [Finset.sum_congr rfl h2']
      exact Finset.sum_neg_distrib (fun j : Fin 3 => Λ i.succ j.succ * Λ k.succ j.succ)
    have hne : ¬(i.succ = k.succ) := by
      intro hcon
      have hv : (i:ℕ) + 1 = (k:ℕ) + 1 := congrArg Fin.val hcon
      exact hij (by omega)
    have h2 : ((if i.succ = k.succ then (-1:ℝ) else 0)) = 0 := if_neg hne
    have h3 : ((if i = k then (1:ℝ) else 0)) = 0 := if_neg hij
    rw [hz, h2] at h
    rw [h3]
    linear_combination (norm := ring_nf) h.symm

lemma cauchy3 (x y : Fin 3 → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_three, sq]
  calc (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)
      = (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
        - ((x 0 * y 1 - x 1 * y 0) * (x 0 * y 1 - x 1 * y 0)
          + (x 0 * y 2 - x 2 * y 0) * (x 0 * y 2 - x 2 * y 0)
          + (x 1 * y 2 - x 2 * y 1) * (x 1 * y 2 - x 2 * y 1)) := by ring
    _ ≤ (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) := by
        linarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
          sq_nonneg (x 1 * y 2 - x 2 * y 1)]

/-! ### Rank-one determinant via two Schur complements -/

lemma det_1x1 (a : ℝ) : (Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ).det = a := by
  rw [Matrix.det_apply]
  simp

lemma det_I_add_outer (w v : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of (fun i j => w i * v j)).det = 1 + v ⬝ᵥ w := by
  have h11 : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j)
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i)
      (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
          (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i) *
            (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j)).det :=
    Matrix.det_fromBlocks_one₁₁ (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j)
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i) (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have h22 : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j)
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i)
      (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
          (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j) *
            (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i)).det :=
    Matrix.det_fromBlocks_one₂₂ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j)
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i)
  rw [h11] at h22
  have h3x3 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i) *
        (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j))
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of (fun i j => w i * v j) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.of_apply, mul_neg, Fin.sum_univ_one]
    by_cases hij : i = j
    · subst hij
      have hp : ((if i = i then (1:ℝ) else (0:ℝ))) = 1 := if_pos rfl
      rw [hp]; ring
    · have hp : ((if i = j then (1:ℝ) else (0:ℝ))) = 0 := if_neg hij
      rw [hp]; ring
  rw [h3x3] at h22
  have h1x1mat : ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (Matrix.of fun (_ : Fin 1) (j : Fin 3) => -v j) *
        (Matrix.of fun (i : Fin 3) (_ : Fin 1) => w i))
      = Matrix.of fun _ _ => (1 + v ⬝ᵥ w) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    show (1:ℝ) - ∑ k : Fin 3, (-v k) * w k = 1 + ∑ k : Fin 3, v k * w k
    simp only [Fin.sum_univ_three]
    ring
  rw [h1x1mat, det_1x1] at h22
  exact h22

/-! ### Block Schur consequences: det A, A⁻¹u, t₀ > 0, det J, ω(T_Λ p) -/

/-- det(A3)² = Λ₀₀², via A3ᵀA3 = I + r⊗r and the rank-one determinant. -/
lemma detA_sq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : (A3 Λ).det ^ 2 = Λ 0 0 ^ 2 := by
  have hmat : (A3 Λ)ᵀ * A3 Λ
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of (fun i j => r4 Λ i * r4 Λ j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply]
    exact AtA_apply hLor i j
  have h1 : ((A3 Λ)ᵀ * A3 Λ).det = (A3 Λ).det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; ring
  have h2 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of (fun i j => r4 Λ i * r4 Λ j)).det
      = 1 + r4 Λ ⬝ᵥ r4 Λ := det_I_add_outer (r4 Λ) (r4 Λ)
  rw [← h1, hmat, h2, r4_dot hLor hu]
  ring

lemma detA_ne_zero {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : (A3 Λ).det ≠ 0 := by
  have h := detA_sq hLor hu
  have h1 : 1 ≤ Λ 0 0 ^ 2 := by
    have h2 := dot_self_nonneg (r4 Λ)
    rw [r4_dot hLor hu] at h2
    linarith
  intro h0
  rw [h0] at h
  norm_num at h
  linarith

lemma detA_isUnit {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : IsUnit (A3 Λ).det :=
  isUnit_iff_ne_zero.2 (detA_ne_zero hLor hu)

/-- A⁻¹u = r/Λ₀₀. -/
lemma Ainv_u {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) [Invertible (A3 Λ)] (j : Fin 3) :
    ((⅟(A3 Λ)) *ᵥ u4 Λ) j = r4 Λ j / Λ 0 0 := by
  have h00 : Λ 0 0 ≠ 0 := by
    intro h0
    have h1 : 1 ≤ Λ 0 0 ^ 2 := by
      have h2 := dot_self_nonneg (r4 Λ)
      rw [r4_dot hLor hu] at h2
      linarith
    rw [h0] at h1
    norm_num at h1
  have hstep : u4 Λ = A3 Λ *ᵥ (fun k => r4 Λ k / Λ 0 0) := by
    funext i
    have hA := A3r4_apply hLor hu i
    simp only [Matrix.mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div, hA]
    field_simp
  rw [hstep, Matrix.mulVec_mulVec, invOf_mul_self (A3 Λ), Matrix.one_mulVec]

/-- The order-preserving equivalence Fin 1 ⊕ Fin 3 ≃ Fin 4. -/
def e4 : Fin 1 ⊕ Fin 3 ≃ Fin 4 where
  toFun := Sum.elim (fun _ => (0 : Fin 4)) (fun i => i.succ)
  invFun := Fin.cases (Sum.inl 0) (fun i => Sum.inr i)
  left_inv := by
    intro k
    cases k with
    | inl a => exact congrArg Sum.inl (Subsingleton.elim a 0).symm
    | inr i => rfl
  right_inv := by
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- det A = Λ₀₀, by Schur complement on Λ itself. -/
lemma detA_eq_t00 {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (hdet : Λ.det = 1) : (A3 Λ).det = Λ 0 0 := by
  have h00 : Λ 0 0 ≠ 0 := by
    intro h0
    have h1 : 1 ≤ Λ 0 0 ^ 2 := by
      have h2 := dot_self_nonneg (r4 Λ)
      rw [r4_dot hLor hu] at h2
      linarith
    rw [h0] at h1
    norm_num at h1
  have huA := detA_isUnit hLor hu
  haveI : Invertible (A3 Λ) := Matrix.invertibleOfIsUnitDet (A3 Λ) huA
  have hfromBlocks : Λ.submatrix e4 e4 = Matrix.fromBlocks
      (Matrix.of fun _ _ => Λ 0 0) (Matrix.of fun (_ : Fin 1) (j : Fin 3) => r4 Λ j)
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) => u4 Λ i) (A3 Λ) := by
    ext i j
    cases i with
    | inl a =>
      cases j with
      | inl b => rfl
      | inr c => rfl
    | inr a =>
      cases j with
      | inl b => rfl
      | inr c => rfl
  have hmv : ∀ l : Fin 3, (∑ j : Fin 3, ⅟ (A3 Λ) l j * u4 Λ j) = r4 Λ l / Λ 0 0 :=
    fun l => Ainv_u hLor hu l
  have hBC : ∑ k : Fin 3, (∑ l : Fin 3, r4 Λ l * ⅟ (A3 Λ) l k) * u4 Λ k
      = r4 Λ ⬝ᵥ r4 Λ / Λ 0 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hmv, ← mul_div_assoc, ← Finset.sum_div]
    rfl
  have hS : ((Matrix.of fun _ _ => Λ 0 0) - (Matrix.of fun (_ : Fin 1) (j : Fin 3) => r4 Λ j)
      * ⅟ (A3 Λ) * (Matrix.of fun (i : Fin 3) (_ : Fin 1) => u4 Λ i))
      = Matrix.of fun _ _ => (Λ 0 0 - r4 Λ ⬝ᵥ r4 Λ / Λ 0 0) := by
    ext i j
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0; subst hj0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [hBC]
  have hschur := Matrix.det_fromBlocks₂₂ (Matrix.of fun _ _ => Λ 0 0)
    (Matrix.of fun (_ : Fin 1) (j : Fin 3) => r4 Λ j)
    (Matrix.of fun (i : Fin 3) (_ : Fin 1) => u4 Λ i) (A3 Λ)
  rw [hS, det_1x1] at hschur
  have htotal : Λ.det = (A3 Λ).det * (Λ 0 0 - r4 Λ ⬝ᵥ r4 Λ / Λ 0 0) := by
    rw [← Matrix.det_submatrix_equiv_self e4 Λ, hfromBlocks]
    exact hschur
  have hkey : (A3 Λ).det * (1 / Λ 0 0) = 1 := by
    have ht := htotal
    rw [r4_dot hLor hu] at ht
    have hval : Λ 0 0 - (Λ 0 0 ^ 2 - 1) / Λ 0 0 = 1 / Λ 0 0 := by field_simp; ring
    rw [hval, hdet] at ht
    exact ht.symm
  refine mul_right_cancel₀ (b := 1 / Λ 0 0) (one_div_ne_zero h00) ?_
  rw [hkey, one_div, mul_inv_cancel₀ h00]

/-- The time component of Λ acting on the mass shell is positive. -/
lemma t0_pos {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) (p : Fin 3 → ℝ) :
    0 < Λ 0 0 * omega p + r4 Λ ⬝ᵥ p := by
  have hΛ1 : 1 ≤ Λ 0 0 ^ 2 := by
    have h2 := dot_self_nonneg (r4 Λ)
    rw [r4_dot hLor hu] at h2
    linarith
  have hω1 : 1 ≤ omega p ^ 2 := by linarith [omega_sq p, dot_self_nonneg p]
  set X := Λ 0 0 * omega p with hX
  set Y := r4 Λ ⬝ᵥ p with hY
  have hp' : p ⬝ᵥ p = omega p ^ 2 - 1 := by linarith [omega_sq p]
  have hcs2 : Y ^ 2 ≤ (Λ 0 0 ^ 2 - 1) * (omega p ^ 2 - 1) := by
    have h := cauchy3 (r4 Λ) p
    rw [r4_dot hLor hu, hp'] at h
    exact h
  have hexpand : (Λ 0 0 ^ 2 - 1) * (omega p ^ 2 - 1)
      = Λ 0 0 ^ 2 * omega p ^ 2 - Λ 0 0 ^ 2 - omega p ^ 2 + 1 := by ring
  have hXsq : X ^ 2 = Λ 0 0 ^ 2 * omega p ^ 2 := by
    rw [hX]; ring
  rw [hexpand, ← hXsq] at hcs2
  have h2X : 0 < 2 * X := by rw [hX]; linarith [mul_pos ht00 (omega_pos p)]
  have hprod : 0 < (X + Y) * (X - Y) := by
    have E1 : (X + Y) * (X - Y) = X ^ 2 - Y ^ 2 := by ring
    linarith [E1, hcs2, hΛ1, hω1]
  by_cases hle : X + Y ≤ 0
  · exfalso
    have hs : 0 < X - Y := by linarith
    have hnonpos : (X + Y) * (X - Y) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hs)
      rw [zero_mul] at h1
      exact h1
    linarith [hprod, hnonpos]
  · exact not_le.mp hle

/-- The Jacobian determinant identity: det J = (Λ₀₀ω + r⬝p)/ω. -/
lemma det_Jm {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (p : Fin 3 → ℝ) :
    (Jm Λ p).det = (Λ 0 0 * omega p + r4 Λ ⬝ᵥ p) / omega p := by
  have h00 : Λ 0 0 ≠ 0 := by
    intro h0
    have h1 : 1 ≤ Λ 0 0 ^ 2 := by
      have h2 := dot_self_nonneg (r4 Λ)
      rw [r4_dot hLor hu] at h2
      linarith
    rw [h0] at h1
    norm_num at h1
  haveI : Invertible (A3 Λ) := Matrix.invertibleOfIsUnitDet (A3 Λ) (detA_isUnit hLor hu)
  have hfac : Jm Λ p = A3 Λ
      * ((1 : Matrix (Fin 3) (Fin 3) ℝ)
        + Matrix.of (fun i j => ((⅟(A3 Λ)) *ᵥ u4 Λ) i * (p j / omega p))) := by
    ext i j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
    have hAc : ∑ k : Fin 3, A3 Λ i k * ((⅟(A3 Λ)) *ᵥ u4 Λ) k = u4 Λ i := by
      have h1 : ∑ k : Fin 3, A3 Λ i k * ((⅟(A3 Λ)) *ᵥ u4 Λ) k
          = (A3 Λ *ᵥ ((⅟(A3 Λ)) *ᵥ u4 Λ)) i := rfl
      rw [h1, Matrix.mulVec_mulVec, mul_invOf_self (A3 Λ), Matrix.one_mulVec]
    simp only [Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul, hAc]
    rfl
  rw [hfac, Matrix.det_mul]
  have hrank : ((1 : Matrix (Fin 3) (Fin 3) ℝ)
      + Matrix.of (fun i j => ((⅟(A3 Λ)) *ᵥ u4 Λ) i * (p j / omega p))).det
      = 1 + (fun j => p j / omega p) ⬝ᵥ ((⅟(A3 Λ)) *ᵥ u4 Λ) :=
    det_I_add_outer (fun i => ((⅟(A3 Λ)) *ᵥ u4 Λ) i) (fun j => p j / omega p)
  rw [hrank]
  have hpc : (fun j => p j / omega p) ⬝ᵥ ((⅟(A3 Λ)) *ᵥ u4 Λ)
      = r4 Λ ⬝ᵥ p / (Λ 0 0 * omega p) := by
    simp only [dotProduct, Ainv_u hLor hu, div_mul_div_comm, ← Finset.sum_div]
    have hcomm : ∑ j : Fin 3, p j * r4 Λ j = r4 Λ ⬝ᵥ p := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm, mul_comm]
    rfl
  rw [hpc, detA_eq_t00 hLor hu hdet]
  have hω : omega p ≠ 0 := omega_ne_zero p
  field_simp

/-- ω(T_Λ p) = Λ₀₀ω + r⬝p, the time component of the transformed shell point. -/
lemma omega_Tv_eq_t0 {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) (p : Fin 3 → ℝ) :
    omega (Tv Λ p) = Λ 0 0 * omega p + r4 Λ ⬝ᵥ p := by
  have ht0 := t0_pos hLor hu ht00 p
  have hquad : quad eta (Λ *ᵥ shellVec p) = 1 := by
    rw [quad_lorentz hLor]
    exact quad_eta_shellVec p
  have hq : (Λ 0 0 * omega p + r4 Λ ⬝ᵥ p) ^ 2 - ∑ i : Fin 3, Tv Λ p i ^ 2 = 1 := by
    have h1 := hquad
    rw [quad_eta_apply, mulVec_shellVec] at h1
    -- h1 : (Λ 0 0 * ω p + ∑ i, Λ 0 i.succ * p i) ^ 2
    --        - ∑ i, (Λ *ᵥ shellVec p) i.succ ^ 2 = 1
    have h2 : ∑ i : Fin 3, (Λ *ᵥ shellVec p) i.succ ^ 2 = ∑ i : Fin 3, Tv Λ p i ^ 2 :=
      Finset.sum_congr rfl fun i _ => rfl
    have h3 : (Λ 0 0 * omega p + ∑ i : Fin 3, Λ 0 i.succ * p i)
        = Λ 0 0 * omega p + r4 Λ ⬝ᵥ p := rfl
    rw [h3, h2] at h1
    exact h1
  have hsq' : 1 + Tv Λ p ⬝ᵥ Tv Λ p = (Λ 0 0 * omega p + r4 Λ ⬝ᵥ p) ^ 2 := by
    have hd : Tv Λ p ⬝ᵥ Tv Λ p = ∑ i : Fin 3, Tv Λ p i ^ 2 := by
      simp only [dotProduct, ← pow_two]
    rw [← omega_sq (Tv Λ p)]
    linarith [hq, omega_sq (Tv Λ p), hd]
  rw [omega, hsq']
  exact Real.sqrt_sq ht0.le

section ShellMassShell
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal


/-! ### The gradient CLMs -/

/-- The CLM `q ↦ 2 * (p ⬝ᵥ q)`, the differential of `x ↦ x ⬝ᵥ x` at `p`. -/
def dotGrad (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (2 * p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)

lemma dotGrad_apply (p q : Fin 3 → ℝ) : dotGrad p q = 2 * (p ⬝ᵥ q) := by
  simp only [dotGrad, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hasFDerivAt_dotSelf (p : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ => x ⬝ᵥ x) (dotGrad p) p := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ => x i * x i)
      ((p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
        + (p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := by
    intro i
    have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => x i)
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
    exact HasFDerivAt.mul h1 h1
  have hsum : HasFDerivAt (fun x : Fin 3 → ℝ => ∑ i : Fin 3, x i * x i)
      (∑ i : Fin 3, ((p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
        + (p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) p := by
    refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun (i : Fin 3) (x : Fin 3 → ℝ) => x i * x i)
      (A' := fun i => (p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
        + (p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))
      (fun i _ => hp i)
  have hclm : ∑ i : Fin 3, ((p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
      + (p i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) = dotGrad p := by
    ext q
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [dotGrad_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [show (fun x : Fin 3 → ℝ => x ⬝ᵥ x) = fun x => ∑ i : Fin 3, x i * x i from rfl]
  exact hsum.congr_fderiv hclm

/-- The CLM `q ↦ (p ⬝ᵥ q) / omega p`, the differential of `omega` at `p`. -/
def omegaGrad (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 / (2 * omega p)) • dotGrad p

lemma omegaGrad_apply (p q : Fin 3 → ℝ) : omegaGrad p q = p ⬝ᵥ q / omega p := by
  simp only [omegaGrad, ContinuousLinearMap.smul_apply, dotGrad_apply, smul_eq_mul]
  field_simp

lemma hasFDerivAt_omega (p : Fin 3 → ℝ) :
    HasFDerivAt omega (omegaGrad p) p := by
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => 1 + x ⬝ᵥ x) (dotGrad p) p := by
    refine (HasFDerivAt.add (hasFDerivAt_const 1 p) (hasFDerivAt_dotSelf p)).congr_fderiv ?_
    ext q
    simp
  have hne : 1 + p ⬝ᵥ p ≠ 0 := by
    rw [← omega_sq p]
    exact pow_ne_zero 2 (ne_of_gt (omega_pos p))
  have h2 : HasDerivAt (fun x : ℝ => √x) (1 / (2 * √(1 + p ⬝ᵥ p))) (1 + p ⬝ᵥ p) :=
    Real.hasDerivAt_sqrt hne
  have h3 := HasFDerivAt.comp p h2.hasFDerivAt h1
  refine h3.congr_fderiv ?_
  ext q
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    omegaGrad_apply, dotGrad_apply, smul_eq_mul]
  rw [show √(1 + p ⬝ᵥ p) = omega p from rfl]
  ring

/-! ### The differential of the shell map -/

/-- The differential of `Tv Λ` at `p`, assembled coordinatewise. -/
def Jc (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (u4 Λ i) • omegaGrad p
      + ∑ j : Fin 3, (A3 Λ i j) • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)

lemma Jc_apply (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 3 → ℝ) (i : Fin 3) :
    Jc Λ p q i = u4 Λ i * (p ⬝ᵥ q / omega p) + ∑ j : Fin 3, A3 Λ i j * q j := by
  simp only [Jc, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, omegaGrad_apply, smul_eq_mul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply]

lemma Jc_toLinearMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 3 → ℝ) :
    (Jc Λ p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.mulVecLin (Jm Λ p) := by
  refine LinearMap.ext fun q => funext fun i => ?_
  show Jc Λ p q i = Matrix.mulVecLin (Jm Λ p) q i
  rw [Jc_apply, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin 3, Jm Λ p i j * q j
      = (∑ j : Fin 3, A3 Λ i j * q j)
        + u4 Λ i * ((∑ j : Fin 3, p j * q j) / omega p) := by
    have hpoint : ∀ j : Fin 3, Jm Λ p i j * q j
        = A3 Λ i j * q j + (u4 Λ i / omega p) * (p j * q j) := fun j => by
      show (A3 Λ i j + u4 Λ i * (p j / omega p)) * q j = _
      ring
    rw [Finset.sum_congr rfl fun j _ => hpoint j, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit]
  ring

lemma Jc_det (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 3 → ℝ) :
    (Jc Λ p).det = (Jm Λ p).det := by
  rw [show (Jc Λ p).det = LinearMap.det (Jc Λ p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) from rfl,
    Jc_toLinearMap, ← LinearMap.det_toMatrix',
    show LinearMap.toMatrix' (Matrix.mulVecLin (Jm Λ p)) = Jm Λ p from by
      rw [show Matrix.mulVecLin (Jm Λ p) = Matrix.toLin' (Jm Λ p) from rfl]
      exact LinearMap.toMatrix'_toLin' (Jm Λ p)]

lemma hasFDerivAt_Tv (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (Tv Λ) (Jc Λ p) p := by
  refine hasFDerivAt_pi'' (Φ := Tv Λ) (Φ' := Jc Λ p) fun i => ?_
  have hcoord : ∀ x : Fin 3 → ℝ, Tv Λ x i = u4 Λ i * omega x + ∑ j : Fin 3, A3 Λ i j * x j := by
    intro x
    show (Λ *ᵥ shellVec x) i.succ = _
    rw [mulVec_shellVec]
    rfl
  have hfun : (fun x : Fin 3 → ℝ => Tv Λ x i)
      = fun x => u4 Λ i * omega x + ∑ j : Fin 3, A3 Λ i j * x j := funext hcoord
  rw [hfun]
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => u4 Λ i * omega x)
      ((u4 Λ i) • omegaGrad p) p := by
    refine (HasFDerivAt.mul (hasFDerivAt_const (u4 Λ i) p) (hasFDerivAt_omega p)).congr_fderiv ?_
    ext q
    simp
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ => ∑ j : Fin 3, A3 Λ i j * x j)
      (∑ j : Fin 3, (A3 Λ i j) • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := by
    refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun j _ => ?_)
    refine (HasFDerivAt.mul (hasFDerivAt_const (A3 Λ i j) p)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt)).congr_fderiv ?_
    ext q
    simp
  refine (h1.add h2).congr_fderiv ?_
  ext q
  simp [Jc_apply, omegaGrad_apply]

/-! ### Injectivity and surjectivity of the shell map -/

lemma shellVec_injective : Function.Injective (shellVec : (Fin 3 → ℝ) → (Fin 4 → ℝ)) := by
  intro p q h
  funext i
  have h1 : (shellVec p) (i.succ : Fin 4) = (shellVec q) (i.succ : Fin 4) := congrFun h i.succ
  exact h1

lemma mulVec_shellVec_full {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) (p : Fin 3 → ℝ) :
    Λ *ᵥ shellVec p = shellVec (Tv Λ p) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [show (shellVec (Tv Λ p)) (0 : Fin 4) = omega (Tv Λ p) from rfl,
      omega_Tv_eq_t0 hLor hu ht00 p, mulVec_shellVec]
    rfl
  | succ i =>
    rw [show (shellVec (Tv Λ p)) (i.succ : Fin 4) = Tv Λ p i from rfl]
    rfl

/-! ### The Lorentz dual matrix `eta * Λᵀ * eta` -/

lemma dd_sq (k : Fin 4) : dd k * dd k = 1 := by
  show (if k = 0 then (1:ℝ) else -1) * (if k = 0 then (1:ℝ) else -1) = 1
  by_cases h : k = 0
  · rw [if_pos h]; ring
  · rw [if_neg h]; ring

lemma etaLTeta_00 (Λ : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (eta * Λᵀ * eta) i j = dd i * Λ j i * dd j := by
  have h1 : (eta * Λᵀ * eta) i j = ∑ k : Fin 4, (eta * Λᵀ) i k * eta k j := rfl
  rw [h1]
  have h2 : ∀ k : Fin 4, (eta * Λᵀ) i k * eta k j
      = dd i * (Λ k i * (if k = j then dd k else 0)) := by
    intro k
    have h3 : (eta * Λᵀ) i k = dd i * Λ k i := by
      simp only [Matrix.mul_apply, eta_apply, Matrix.transpose_apply, eta_col_sum]
    rw [h3, eta_apply]
    ring
  rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, eta_row_sum]
  ring

lemma etaLTeta_mul_left {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta) :
    eta * Λᵀ * eta * Λ = 1 := by
  have hre : eta * Λᵀ * eta * Λ = eta * (Λᵀ * eta * Λ) := by
    simp only [mul_assoc]
  rw [hre, hLor, eta_sq]

lemma etaLTeta_mul_right {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : Λ * (eta * Λᵀ * eta) = 1 := by
  have hre : Λ * (eta * Λᵀ * eta) = (Λ * eta * Λᵀ) * eta := by
    simp only [mul_assoc]
  rw [hre, lorentz_row_law hLor hu, eta_sq]

lemma lorentz_dual_det {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hdet : Λ.det = 1) :
    (eta * Λᵀ * eta).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one, ← pow_two]
  exact eta_det_sq

lemma lorentz_dual_00 {Λ : Matrix (Fin 4) (Fin 4) ℝ} (ht00 : 0 < Λ 0 0) :
    0 < (eta * Λᵀ * eta) 0 0 := by
  rw [etaLTeta_00]
  simpa [dd_zero] using ht00

/-- The Lorentz dual `eta * Λᵀ * eta` is itself Lorentz. -/
lemma lorentz_dual_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) : (eta * Λᵀ * eta)ᵀ * eta * (eta * Λᵀ * eta) = eta := by
  have hrow' := lorentz_row_law' hLor hu
  ext i j
  have hsplit : ((eta * Λᵀ * eta)ᵀ * eta * (eta * Λᵀ * eta)) i j
      = ∑ a : Fin 4, ((eta * Λᵀ * eta)ᵀ * eta) i a * (eta * Λᵀ * eta) a j := rfl
  rw [hsplit]
  have hinner : ∀ a : Fin 4, ((eta * Λᵀ * eta)ᵀ * eta) i a * (eta * Λᵀ * eta) a j
      = (dd i * dd j) * (Λ i a * dd a * Λ j a) := by
    intro a
    have hcollapse : ((eta * Λᵀ * eta)ᵀ * eta) i a
        = (eta * Λᵀ * eta) a i * dd a := by
      have e1 : ((eta * Λᵀ * eta)ᵀ * eta) i a
          = ∑ b : Fin 4, (eta * Λᵀ * eta)ᵀ i b * eta b a := rfl
      rw [e1]
      have e2 : ∀ b : Fin 4, (eta * Λᵀ * eta)ᵀ i b * eta b a
          = (eta * Λᵀ * eta) b i * (if b = a then dd b else 0) := by
        intro b
        rw [Matrix.transpose_apply, eta_apply]
      rw [Finset.sum_congr rfl fun b _ => e2 b, eta_row_sum]
    rw [hcollapse, etaLTeta_00, etaLTeta_00]
    calc (dd a * Λ i a * dd i) * dd a * (dd a * Λ j a * dd j)
        = dd i * (dd a * dd a * dd a) * Λ i a * Λ j a * dd j := by ring
      _ = dd i * dd a * Λ i a * Λ j a * dd j := by rw [dd_sq a]; ring
      _ = (dd i * dd j) * (Λ i a * dd a * Λ j a) := by ring
  rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.mul_sum, hrow' i j, eta_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, dd_sq]
    ring
  · rw [if_neg h]
    ring

/-! ### Injectivity and surjectivity of the shell map -/

lemma Tv_injective {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) : Function.Injective (Tv Λ) := by
  intro p q hpq
  have hfull : Λ *ᵥ shellVec p = Λ *ᵥ shellVec q := by
    funext k
    cases k using Fin.cases with
    | zero =>
      simp only [mulVec_shellVec]
      have hω1 := omega_Tv_eq_t0 hLor hu ht00 p
      have hω2 := omega_Tv_eq_t0 hLor hu ht00 q
      rw [show (r4 Λ ⬝ᵥ p) = ∑ i : Fin 3, Λ 0 i.succ * p i from rfl] at hω1
      rw [show (r4 Λ ⬝ᵥ q) = ∑ i : Fin 3, Λ 0 i.succ * q i from rfl] at hω2
      rw [← hω1, ← hω2]
      exact congrArg omega hpq
    | succ i =>
      exact congrFun hpq i
  haveI : Invertible Λ := Matrix.invertibleOfIsUnitDet Λ hu
  have hcancel : shellVec p = shellVec q := by
    have h1 : (⅟ Λ) *ᵥ (Λ *ᵥ shellVec p) = (⅟ Λ) *ᵥ (Λ *ᵥ shellVec q) := by rw [hfull]
    simp only [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec] at h1
    exact h1
  exact shellVec_injective hcancel

lemma Tv_surjective {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    Function.Surjective (Tv Λ) := by
  intro q
  have hΛ₂lor := lorentz_dual_lorentz hLor hu
  have hΛ₂u : IsUnit (eta * Λᵀ * eta).det := by
    rw [lorentz_dual_det hdet]
    exact isUnit_one
  have hΛ₂t : 0 < (eta * Λᵀ * eta) 0 0 := lorentz_dual_00 ht00
  have hstep1 : shellVec (Tv (eta * Λᵀ * eta) q) = (eta * Λᵀ * eta) *ᵥ shellVec q :=
    (mulVec_shellVec_full hΛ₂lor hΛ₂u hΛ₂t q).symm
  have hfin : shellVec (Tv Λ (Tv (eta * Λᵀ * eta) q)) = shellVec q := by
    rw [← mulVec_shellVec_full hLor hu ht00 (Tv (eta * Λᵀ * eta) q), hstep1,
      Matrix.mulVec_mulVec, etaLTeta_mul_right hLor hu, Matrix.one_mulVec]
  exact ⟨Tv (eta * Λᵀ * eta) q, shellVec_injective hfin⟩

/-! ### Invariance of the mass-shell measure -/

/-- The mass-shell density transports through the Lorentz action:
`(Jm det) · (2ω(T_Λ p))⁻¹ = (2ω p)⁻¹`. -/
lemma shellDensity_Tv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (p : Fin 3 → ℝ) :
    ENNReal.ofReal ((Jm Λ p).det) * ENNReal.ofReal ((2 * omega (Tv Λ p))⁻¹)
      = ENNReal.ofReal ((2 * omega p)⁻¹) := by
  have hωT : omega (Tv Λ p) = Λ 0 0 * omega p + r4 Λ ⬝ᵥ p := omega_Tv_eq_t0 hLor hu ht00 p
  have hpos : 0 < (Jm Λ p).det := by
    rw [det_Jm hLor hu hdet p]
    exact div_pos (t0_pos hLor hu ht00 p) (omega_pos p)
  have hdet' : (Jm Λ p).det = omega (Tv Λ p) / omega p := by
    rw [det_Jm hLor hu hdet p, hωT]
  have hnonneg1 : 0 ≤ omega (Tv Λ p) / omega p :=
    div_nonneg (omega_pos (Tv Λ p)).le (omega_pos p).le
  have hnonneg2 : 0 ≤ (2 * omega (Tv Λ p))⁻¹ :=
    inv_nonneg.2 (mul_nonneg zero_le_two (omega_pos _).le)
  have hprod : (omega (Tv Λ p) / omega p) * (2 * omega (Tv Λ p))⁻¹ = (2 * omega p)⁻¹ := by
    have ha : omega (Tv Λ p) ≠ 0 := omega_ne_zero _
    have hb : omega p ≠ 0 := omega_ne_zero p
    have h2a : 2 * omega (Tv Λ p) ≠ 0 := mul_ne_zero two_ne_zero ha
    have h2b : 2 * omega p ≠ 0 := mul_ne_zero two_ne_zero hb
    field_simp
  rw [hdet', ← ENNReal.ofReal_mul hnonneg1, hprod]

/-- The mass-shell measure `d³p / 2ω` is invariant under the Lorentz action on the shell. -/
theorem lintegral_shell_Tv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hLor : Λᵀ * eta * Λ = eta)
    (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (g : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ q : Fin 3 → ℝ, g q * ENNReal.ofReal ((2 * omega q)⁻¹) ∂volume
      = ∫⁻ p : Fin 3 → ℝ, g (Tv Λ p) * ENNReal.ofReal ((2 * omega p)⁻¹) ∂volume := by
  haveI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 3 → ℝ)) :=
    MeasureTheory.isAddHaarMeasure_volume_pi (ι := Fin 3)
  have hsurj := Tv_surjective hLor hu hdet ht00
  have hinj := Tv_injective hLor hu ht00
  have hstep := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : MeasureTheory.Measure (Fin 3 → ℝ)))
    (hs := MeasurableSet.univ)
    (hf' := fun x _ => hasFDerivWithinAt_univ.2 (hasFDerivAt_Tv Λ x))
    (hf := hinj.injOn)
    (g := fun q : Fin 3 → ℝ => g q * ENNReal.ofReal ((2 * omega q)⁻¹))
  rw [Set.image_univ_of_surjective hsurj] at hstep
  simp only [MeasureTheory.setLIntegral_univ] at hstep
  refine hstep.trans (lintegral_congr fun p => ?_)
  have hpos : 0 < (Jm Λ p).det := by
    rw [det_Jm hLor hu hdet p]
    exact div_pos (t0_pos hLor hu ht00 p) (omega_pos p)
  have hrearr : ENNReal.ofReal ((Jm Λ p).det)
        * (g (Tv Λ p) * ENNReal.ofReal ((2 * omega (Tv Λ p))⁻¹))
      = (ENNReal.ofReal ((Jm Λ p).det) * ENNReal.ofReal ((2 * omega (Tv Λ p))⁻¹))
        * g (Tv Λ p) := by
    ring
  rw [Jc_det, abs_of_pos hpos, hrearr, shellDensity_Tv hLor hu hdet ht00,
    mul_comm (ENNReal.ofReal ((2 * omega p)⁻¹)) (g (Tv Λ p))]

/-- Complex-valued corollary: the norm-squared weight transports invariantly. -/
theorem lintegral_shell_Tv_complex {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) (ψ : (Fin 3 → ℝ) → ℂ) :
    ∫⁻ q : Fin 3 → ℝ, ENNReal.ofReal (Complex.normSq (ψ q)) * ENNReal.ofReal ((2 * omega q)⁻¹) ∂volume
      = ∫⁻ p : Fin 3 → ℝ, ENNReal.ofReal (Complex.normSq (ψ (Tv Λ p)))
          * ENNReal.ofReal ((2 * omega p)⁻¹) ∂volume :=
  lintegral_shell_Tv hLor hu hdet ht00 (fun q => ENNReal.ofReal (Complex.normSq (ψ q)))

end ShellMassShell
end YM
