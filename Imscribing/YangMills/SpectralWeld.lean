/-
  SpectralWeld.lean
  Complete formalization of the Volume-Independent Spectral Weld
  (Theorem thm:weld of the Yang-Mills mass-gap manuscript `ymFOUR`).

  Route A's four-dimensional contraction constant q_4D = (27/52)^2 = 729/2704
  carries the dimensionless decay rate kappa = -log q_4D = 2 log(52/27) > 0.
  Given a Doob-normalized Wilson transfer operator T with adjoint-fixed
  vacuum T* omega = omega and lattice spectral gap Delta > 0 on omega^perp,
  the blocking step count n0(Delta) = ceil(kappa / Delta) + 1 welds Route B's
  kernel into Route A strictly:
  - (T blocked)|_{omega^perp} = (T|_{omega^perp})^{n0(Delta)} and
    ||T blocked|_{omega^perp}|| < q_4D,
  - the welded gap kappa / n0(Delta) satisfies the sharp two-sided bound
    Delta / (1 + 2 * Delta / kappa) < kappa / n0(Delta) < Delta,
  uniformly in Delta > 0, so Delta_weld / Delta -> 1 as Delta -> 0+.
-/

import Mathlib

noncomputable section

open Real InnerProductSpace

namespace YangMills.SpectralWeld

/-! ### 1. Exact Route A Contraction Constants -/

def q4D : ℝ := (27 / 52 : ℝ) ^ 2

def kappa : ℝ := -Real.log q4D

lemma q4D_pos : 0 < q4D := by norm_num [q4D]

lemma q4D_lt_one : q4D < 1 := by norm_num [q4D]

lemma kappa_eq : kappa = 2 * Real.log (52 / 27) := by
  rw [kappa, q4D, Real.log_pow, Nat.cast_ofNat]
  have hinv : (52 / 27 : ℝ) = (27 / 52 : ℝ)⁻¹ := by norm_num
  rw [hinv, Real.log_inv]
  ring

lemma kappa_pos : 0 < kappa := by
  rw [kappa, neg_pos]
  exact Real.log_neg q4D_pos q4D_lt_one

lemma exp_neg_kappa : Real.exp (-kappa) = q4D := by
  rw [kappa, neg_neg]
  exact Real.exp_log q4D_pos

/-! ### 2. Blocking Step Count `n₀(Δ)` and Scalar Weld Inequalities -/

def n0 (Δ : ℝ) : ℕ := ⌈kappa / Δ⌉₊ + 1

lemma n0_ge_two {Δ : ℝ} (hΔ : 0 < Δ) : 2 ≤ n0 Δ := by
  have hpos : 0 < kappa / Δ := div_pos kappa_pos hΔ
  have hceil : 1 ≤ ⌈kappa / Δ⌉₊ := Nat.ceil_pos.mpr hpos
  exact Nat.succ_le_succ hceil

lemma n0_pos {Δ : ℝ} : 0 < n0 Δ := Nat.succ_pos _

lemma kappa_div_lt_n0 {Δ : ℝ} : kappa / Δ < (n0 Δ : ℝ) := by
  have hle : kappa / Δ ≤ (⌈kappa / Δ⌉₊ : ℝ) := Nat.le_ceil _
  rw [n0, Nat.cast_add, Nat.cast_one]
  linarith

lemma n0_lt_kappa_div_add_two {Δ : ℝ} (hΔ : 0 < Δ) :
    (n0 Δ : ℝ) < kappa / Δ + 2 := by
  have hnonneg : 0 ≤ kappa / Δ := div_nonneg kappa_pos.le hΔ.le
  have hlt : (⌈kappa / Δ⌉₊ : ℝ) < kappa / Δ + 1 := Nat.ceil_lt_add_one hnonneg
  rw [n0, Nat.cast_add, Nat.cast_one]
  linarith

lemma kappa_lt_n0_mul {Δ : ℝ} (hΔ : 0 < Δ) : kappa < (n0 Δ : ℝ) * Δ :=
  (div_lt_iff₀ hΔ).mp kappa_div_lt_n0

lemma exp_neg_n0_mul_lt_q4D {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.exp (-Δ) ^ n0 Δ < q4D := by
  rw [← Real.exp_nat_mul]
  have hmul : -((n0 Δ : ℝ) * Δ) < -kappa := neg_lt_neg (kappa_lt_n0_mul hΔ)
  have hexp : Real.exp ((n0 Δ : ℝ) * (-Δ)) = Real.exp (-((n0 Δ : ℝ) * Δ)) := by
    ring_nf
  rw [hexp, ← exp_neg_kappa]
  exact Real.exp_lt_exp.mpr hmul

lemma weld_gap_pos {Δ : ℝ} : 0 < kappa / (n0 Δ : ℝ) :=
  div_pos kappa_pos (Nat.cast_pos.mpr n0_pos)

lemma weld_gap_lt {Δ : ℝ} (hΔ : 0 < Δ) : kappa / (n0 Δ : ℝ) < Δ := by
  have hn0 : (0 : ℝ) < n0 Δ := Nat.cast_pos.mpr n0_pos
  refine (div_lt_iff₀ hn0).mpr ?_
  rw [mul_comm]
  exact kappa_lt_n0_mul hΔ

lemma weld_gap_sharp_lower {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ / (1 + 2 * Δ / kappa) < kappa / (n0 Δ : ℝ) := by
  have hk : 0 < kappa := kappa_pos
  have hn0 : (0 : ℝ) < n0 Δ := Nat.cast_pos.mpr n0_pos
  have hden : 0 < 1 + 2 * Δ / kappa := by positivity
  have hlt : (n0 Δ : ℝ) < kappa / Δ + 2 := n0_lt_kappa_div_add_two hΔ
  rw [div_lt_div_iff₀ hden hn0]
  have hid : (n0 Δ : ℝ) * Δ < kappa * (1 + 2 * Δ / kappa) := by
    have : kappa * (1 + 2 * Δ / kappa) = kappa + 2 * Δ := by field_simp
    rw [this]
    have := mul_lt_mul_of_pos_right hlt hΔ
    nlinarith [mul_div_cancel₀ kappa hΔ.ne']
  linarith

/-! ### 3. Invariant-Subspace Operator Contraction on `ω^⊥` -/

section OperatorWeld

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Orthogonal complement of the vacuum ray `ℝ ∙ ω`. -/
def vacuumPerp (ω : H) : Submodule ℝ H :=
  (Submodule.span ℝ {ω})ᗮ

/-- Invariance of `ω^⊥` under `T` from `T† ω = ω`. -/
lemma mem_vacuumPerp_map_of_adjoint_fix
    (T : H →L[ℝ] H) {ω : H} (hAdj : T.adjoint ω = ω)
    {φ : H} (hφ : φ ∈ vacuumPerp ω) : T φ ∈ vacuumPerp ω := by
  rw [vacuumPerp, Submodule.mem_orthogonal] at hφ ⊢
  intro u hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have h0 : ⟪ω, φ⟫_ℝ = 0 := hφ ω (Submodule.mem_span_singleton_self ω)
  calc
    ⟪c • ω, T φ⟫_ℝ = c * ⟪ω, T φ⟫_ℝ := by simp [inner_smul_left]
    _ = c * ⟪T.adjoint ω, φ⟫_ℝ := by rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = c * ⟪ω, φ⟫_ℝ := by rw [hAdj]
    _ = 0 := by rw [h0, mul_zero]

/-- Invariance under `T ^ n` by induction. -/
lemma mem_inv_pow {V : Submodule ℝ H} (T : H →L[ℝ] H)
    (hInv : ∀ x ∈ V, T x ∈ V) : ∀ (n : ℕ) {x : H}, x ∈ V → (T ^ n) x ∈ V
  | 0, _, hx => by simpa using hx
  | n + 1, x, hx => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact hInv _ (mem_inv_pow T hInv n hx)

/-- Restriction of a `T`-invariant operator to a submodule `V`. -/
def restrictOp {V : Submodule ℝ H} (T : H →L[ℝ] H) (hInv : ∀ x ∈ V, T x ∈ V) :
    V →L[ℝ] V where
  toLinearMap := T.toLinearMap.restrict hInv
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
lemma coe_restrictOp {V : Submodule ℝ H} (T : H →L[ℝ] H) (hInv : ∀ x ∈ V, T x ∈ V)
    (v : V) : ((restrictOp T hInv v : V) : H) = T (v : H) :=
  rfl

/-- Pointwise decay of the powers of `T` on an invariant submodule: with
`‖T y‖ ≤ exp (-Δ) * ‖y‖` on `V`, every power satisfies
`‖(T ^ n) x‖ ≤ (exp (-Δ)) ^ n * ‖x‖` for `x ∈ V`. Bounding powers pointwise
avoids the operator-norm ring structure on the submodule entirely. -/
lemma pow_norm_le {V : Submodule ℝ H} {T : H →L[ℝ] H} {Δ : ℝ}
    (hInv : ∀ x ∈ V, T x ∈ V)
    (hGap : ∀ y ∈ V, ‖T y‖ ≤ Real.exp (-Δ) * ‖y‖) :
    ∀ (n : ℕ) {x : H}, x ∈ V → ‖(T ^ n) x‖ ≤ (Real.exp (-Δ)) ^ n * ‖x‖
  | 0, _, _ => by simpa using le_refl _
  | n + 1, x, hx => by
    have hy : (T ^ n) x ∈ V := mem_inv_pow T hInv n hx
    have h1 : ‖T ((T ^ n) x)‖ ≤ Real.exp (-Δ) * ‖(T ^ n) x‖ := hGap _ hy
    have h2 : ‖(T ^ n) x‖ ≤ (Real.exp (-Δ)) ^ n * ‖x‖ := pow_norm_le hInv hGap n hx
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc ‖T ((T ^ n) x)‖ ≤ Real.exp (-Δ) * ‖(T ^ n) x‖ := h1
      _ ≤ Real.exp (-Δ) * ((Real.exp (-Δ)) ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = (Real.exp (-Δ)) ^ (n + 1) * ‖x‖ := by
          rw [pow_succ]
          ring

/-- **Theorem (`thm:weld`, Volume-Independent Spectral Weld)**:
    For any bounded operator `T` with `T† ω = ω` and `‖T|_{ω^⊥}‖ ≤ exp (-Δ)` (`Δ > 0`),
    the blocked operator `T_blocked := T ^ n₀(Δ)` satisfies `‖T_blocked|_{ω^⊥}‖ < q4D`
    and the welded gap `κ / n₀(Δ)` satisfies `Δ / (1 + 2 * Δ / κ) < κ / n₀(Δ) < Δ`. -/
theorem volume_independent_spectral_weld
    (T : H →L[ℝ] H) (ω : H) (hAdj : T.adjoint ω = ω)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hInv : ∀ x ∈ vacuumPerp ω, T x ∈ vacuumPerp ω :=
      fun _ hx => mem_vacuumPerp_map_of_adjoint_fix T hAdj hx)
    (hGap : ‖restrictOp T hInv‖ ≤ Real.exp (-Δ)) :
    ‖restrictOp (T ^ n0 Δ) (fun x hx => mem_inv_pow T hInv (n0 Δ) hx)‖ < q4D ∧
    (0 < kappa / (n0 Δ : ℝ) ∧
     Δ / (1 + 2 * Δ / kappa) < kappa / (n0 Δ : ℝ) ∧
     kappa / (n0 Δ : ℝ) < Δ) := by
  refine ⟨?_, weld_gap_pos, weld_gap_sharp_lower hΔ, weld_gap_lt hΔ⟩
  -- Pointwise gap on the vacuum complement, read off the restriction norm.
  have hgappt : ∀ y ∈ vacuumPerp ω, ‖T y‖ ≤ Real.exp (-Δ) * ‖y‖ := by
    intro y hy
    have h1 : ‖(restrictOp T hInv (⟨y, hy⟩ : vacuumPerp ω) : vacuumPerp ω)‖
        ≤ ‖restrictOp T hInv‖ * ‖(⟨y, hy⟩ : vacuumPerp ω)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖(⟨y, hy⟩ : vacuumPerp ω)‖ = ‖y‖ := rfl
    have h3 : ((restrictOp T hInv (⟨y, hy⟩ : vacuumPerp ω) : vacuumPerp ω) : H) = T y := rfl
    calc ‖T y‖
        = ‖((restrictOp T hInv (⟨y, hy⟩ : vacuumPerp ω) : vacuumPerp ω) : H)‖ := by rw [h3]
      _ = ‖(restrictOp T hInv (⟨y, hy⟩ : vacuumPerp ω) : vacuumPerp ω)‖ := rfl
      _ ≤ ‖restrictOp T hInv‖ * ‖(⟨y, hy⟩ : vacuumPerp ω)‖ := h1
      _ ≤ Real.exp (-Δ) * ‖(⟨y, hy⟩ : vacuumPerp ω)‖ :=
          mul_le_mul_of_nonneg_right hGap (norm_nonneg _)
      _ = Real.exp (-Δ) * ‖y‖ := by rw [h2]
  have hdec := pow_norm_le (V := vacuumPerp ω) (T := T) hInv hgappt
  have hnorm : ‖restrictOp (T ^ n0 Δ) (fun x hx => mem_inv_pow T hInv (n0 Δ) hx)‖
      ≤ (Real.exp (-Δ)) ^ n0 Δ := by
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro v
    calc ‖restrictOp (T ^ n0 Δ) (fun x hx => mem_inv_pow T hInv (n0 Δ) hx) v‖
        = ‖(T ^ n0 Δ) (v : H)‖ := rfl
      _ ≤ (Real.exp (-Δ)) ^ n0 Δ * ‖(v : H)‖ := hdec (n0 Δ) v.property
      _ = (Real.exp (-Δ)) ^ n0 Δ * ‖v‖ := rfl
  calc ‖restrictOp (T ^ n0 Δ) (fun x hx => mem_inv_pow T hInv (n0 Δ) hx)‖
      ≤ (Real.exp (-Δ)) ^ n0 Δ := hnorm
    _ < q4D := exp_neg_n0_mul_lt_q4D hΔ

end OperatorWeld

end YangMills.SpectralWeld
