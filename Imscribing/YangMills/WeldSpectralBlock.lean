module

import Mathlib

/-!
# WeldSpectralBlock — Volume-Independent Spectral & Dobrushin Blocking for Route A <-> Route B

Replaces finite-volume global Doeblin blocking (`exp(-21 β |L³|)`) with spectral /
Dobrushin blocking `spectralBlockSteps Δ := ⌈κ / Δ⌉ + 1` over `q₄ᴅ = (27/52)² = 729/2704`.
-/

namespace Imscribing.YangMills.SpectralWeld

open Real InnerProductSpace

noncomputable def q4D : ℝ := (27 / 52 : ℝ) ^ 2

theorem q4D_eq : q4D = 729 / 2704 := by
  unfold q4D
  norm_num

theorem q4D_pos : 0 < q4D := by
  unfold q4D
  positivity

theorem q4D_lt_one : q4D < 1 := by
  unfold q4D
  norm_num

noncomputable def kappa : ℝ := 2 * Real.log (52 / 27)

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  have hlog : 0 < Real.log (52 / 27 : ℝ) := Real.log_pos (by norm_num)
  linarith

theorem exp_neg_kappa_eq_q4D : Real.exp (-kappa) = q4D := by
  unfold kappa q4D
  have hpos : (0 : ℝ) < 52 / 27 := by norm_num
  calc
    Real.exp (-(2 * Real.log (52 / 27)))
        = Real.exp (((2 : ℕ) : ℝ) * (-Real.log (52 / 27))) := by ring_nf
    _   = (Real.exp (-Real.log (52 / 27))) ^ 2 := Real.exp_nat_mul (-Real.log (52 / 27)) 2
    _   = ((Real.exp (Real.log (52 / 27)))⁻¹) ^ 2 := by rw [Real.exp_neg]
    _   = ((52 / 27 : ℝ)⁻¹) ^ 2 := by rw [Real.exp_log hpos]
    _   = (27 / 52 : ℝ) ^ 2 := by norm_num

noncomputable def spectralBlockSteps (Δ : ℝ) : ℕ :=
  Nat.ceil (kappa / Δ) + 1

theorem spectralBlockSteps_pos (Δ : ℝ) : 0 < spectralBlockSteps Δ :=
  Nat.succ_pos _

theorem spectralBlockSteps_mul_gt_kappa {Δ : ℝ} (hΔ : 0 < Δ) :
    kappa < (spectralBlockSteps Δ : ℝ) * Δ := by
  unfold spectralBlockSteps
  have hceil : kappa / Δ ≤ (Nat.ceil (kappa / Δ) : ℝ) := Nat.le_ceil _
  have hlt : kappa / Δ < ((Nat.ceil (kappa / Δ) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact (div_lt_iff₀ hΔ).mp hlt

theorem spectral_block_contraction {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.exp (-Δ)) ^ spectralBlockSteps Δ < q4D := by
  rw [← Real.exp_nat_mul, ← exp_neg_kappa_eq_q4D]
  apply Real.exp_lt_exp.mpr
  have hlt := spectralBlockSteps_mul_gt_kappa hΔ
  linarith

noncomputable def weldedSpectralGap (Δ : ℝ) : ℝ :=
  kappa / (spectralBlockSteps Δ : ℝ)

theorem weldedSpectralGap_pos (Δ : ℝ) : 0 < weldedSpectralGap Δ := by
  unfold weldedSpectralGap
  exact div_pos kappa_pos (Nat.cast_pos.mpr (spectralBlockSteps_pos Δ))

theorem weldedSpectralGap_lt {Δ : ℝ} (hΔ : 0 < Δ) :
    weldedSpectralGap Δ < Δ := by
  unfold weldedSpectralGap
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) :=
    Nat.cast_pos.mpr (spectralBlockSteps_pos Δ)
  exact (div_lt_iff₀ hn).mpr (by simpa [mul_comm] using spectralBlockSteps_mul_gt_kappa hΔ)

/-- Uniform lower bound independent of spatial volume `|L³|` and coupling `β`
    whenever `SUClosure` / `StrongCouplingInfVol` supplies `0 < Δ₀ ≤ Δ`. -/
theorem weldedSpectralGap_uniform_lower {Δ₀ Δ : ℝ} (hΔ₀ : 0 < Δ₀) (hle : Δ₀ ≤ Δ) :
    weldedSpectralGap Δ₀ ≤ weldedSpectralGap Δ := by
  unfold weldedSpectralGap
  have hdiv : kappa / Δ ≤ kappa / Δ₀ :=
    div_le_div_of_nonneg_left (le_of_lt kappa_pos) hΔ₀ hle
  have hceil : Nat.ceil (kappa / Δ) ≤ Nat.ceil (kappa / Δ₀) :=
    Nat.ceil_mono hdiv
  have hsteps : (spectralBlockSteps Δ : ℝ) ≤ (spectralBlockSteps Δ₀ : ℝ) := by
    unfold spectralBlockSteps
    exact_mod_cast Nat.succ_le_succ hceil
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) :=
    Nat.cast_pos.mpr (spectralBlockSteps_pos Δ)
  exact div_le_div_of_nonneg_left (le_of_lt kappa_pos) hn hsteps

noncomputable def dobrushinAlpha (beta : ℝ) : ℝ :=
  18 * (1 - Real.exp (-12 * beta))

theorem dobrushinAlpha_lt_one_of_bound {beta : ℝ}
    (hbeta : beta < Real.log (18 / 17) / 12) : dobrushinAlpha beta < 1 := by
  unfold dobrushinAlpha
  have h12 : -Real.log (18 / 17) < -12 * beta := by linarith
  have hexp : Real.exp (-Real.log (18 / 17)) < Real.exp (-12 * beta) :=
    Real.exp_lt_exp.mpr h12
  have hval : Real.exp (-Real.log (18 / 17)) = (17 / 18 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  linarith

/-- Iterated blocked contraction feeding `SemigroupGapBridge` & `OSAnalyticCore`. -/
theorem blocked_iterate_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (hblock : ∀ x : E, ‖(T ^ n₀) x‖ ≤ q4D * ‖x‖) (k : ℕ) (x : E) :
    ‖(T ^ (k * n₀)) x‖ ≤ Real.exp (-(kappa / (n₀ : ℝ)) * ((k * n₀ : ℕ) : ℝ)) * ‖x‖ := by
  have hpow : ∀ m : ℕ, ∀ y : E, ‖(T ^ (m * n₀)) y‖ ≤ q4D ^ m * ‖y‖ := by
    intro m
    induction m with
    | zero =>
        intro y
        simp
    | succ m ihm =>
        intro y
        rw [Nat.succ_mul, add_comm, pow_add]
        change ‖(T ^ n₀) ((T ^ (m * n₀)) y)‖ ≤ q4D ^ (m + 1) * ‖y‖
        have h1 := hblock ((T ^ (m * n₀)) y)
        have h2 := mul_le_mul_of_nonneg_left (ihm y) (le_of_lt q4D_pos)
        calc
          ‖(T ^ n₀) ((T ^ (m * n₀)) y)‖ ≤ q4D * ‖(T ^ (m * n₀)) y‖ := h1
          _ ≤ q4D * (q4D ^ m * ‖y‖) := h2
          _ = q4D ^ (m + 1) * ‖y‖ := by ring
  have hmain := hpow k x
  have hn_ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₀)
  have hexp : q4D ^ k = Real.exp (-(kappa / (n₀ : ℝ)) * ((k * n₀ : ℕ) : ℝ)) := by
    rw [← exp_neg_kappa_eq_q4D, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hn_ne]
  simpa [hexp] using hmain

/-- Identification of the feed rate: the blocked-iterate exponent base
    `κ / n₀` *is* the welded spectral gap. -/
theorem feed_gap_ratio {Δ : ℝ} :
    kappa / (spectralBlockSteps Δ : ℝ) = weldedSpectralGap Δ := rfl

/-- Discrete-to-continuum feed: the blocked transfer matrix `T_blk = T^[n₀]`
    with `n₀ = spectralBlockSteps Δ` satisfies the per-step lattice decay shape
    (`h_lat_decay`) consumed by `TransferSemigroup.continuum_gap_survival`, with
    per-blocked-step gap `κ` and gap-to-spacing ratio `κ/n₀ = weldedSpectralGap Δ`
    (the volume-independent continuum rate). -/
theorem blocked_transfer_gap_feed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 < Δ)
    (hblock : ∀ x : E, ‖(T ^ spectralBlockSteps Δ) x‖ ≤ q4D * ‖x‖) :
    ∀ k : ℕ, ∀ x : E, ‖((T ^ spectralBlockSteps Δ) ^ k) x‖ ≤
      Real.exp (-(kappa * (k : ℝ))) * ‖x‖ := by
  have hpow : ∀ k : ℕ, (T ^ spectralBlockSteps Δ) ^ k = T ^ (k * spectralBlockSteps Δ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← pow_add, Nat.succ_mul]
  intro k x
  have h := blocked_iterate_decay T (spectralBlockSteps Δ) (spectralBlockSteps_pos Δ)
    hblock k x
  rw [hpow k]
  have hexp : (-(kappa / ((spectralBlockSteps Δ : ℕ) : ℝ))) *
      ((k * spectralBlockSteps Δ : ℕ) : ℝ) = -(kappa * (k : ℝ)) := by
    have hne : ((spectralBlockSteps Δ : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (spectralBlockSteps_pos Δ)
    push_cast
    field_simp [hne]
  rw [hexp] at h
  exact h

theorem spectralBlockSteps_ge_two {Δ : ℝ} (hΔ : 0 < Δ) :
    2 ≤ spectralBlockSteps Δ := by
  have hpos : 0 < kappa / Δ := div_pos kappa_pos hΔ
  have hceil : 1 ≤ Nat.ceil (kappa / Δ) := Nat.ceil_pos.mpr hpos
  exact Nat.succ_le_succ hceil

theorem spectralBlockSteps_lt_kappa_div_add_two {Δ : ℝ} (hΔ : 0 < Δ) :
    (spectralBlockSteps Δ : ℝ) < kappa / Δ + 2 := by
  have hnonneg : 0 ≤ kappa / Δ := div_nonneg kappa_pos.le hΔ.le
  have hlt : (Nat.ceil (kappa / Δ) : ℝ) < kappa / Δ + 1 := Nat.ceil_lt_add_one hnonneg
  unfold spectralBlockSteps
  push_cast
  linarith

/-- The sharp two-sided welded-gap bound: the ceiling slack costs at most one
    extra blocking step, so `Δ / (1 + 2 Δ / κ) < κ / n₀ < Δ` uniformly in `Δ`,
    and `weldedSpectralGap Δ / Δ → 1` as `Δ → 0+`. -/
theorem weldedSpectralGap_sharp_lower {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ / (1 + 2 * Δ / kappa) < weldedSpectralGap Δ := by
  have hn0 : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) :=
    Nat.cast_pos.mpr (spectralBlockSteps_pos Δ)
  have hden : 0 < 1 + 2 * Δ / kappa := by
    have h2 : 0 < 2 * Δ := by linarith
    have h3 := div_pos h2 kappa_pos
    linarith
  have hk0 : kappa ≠ 0 := ne_of_gt kappa_pos
  have hlt := spectralBlockSteps_lt_kappa_div_add_two hΔ
  unfold weldedSpectralGap
  rw [div_lt_div_iff₀ hden hn0]
  have hid : kappa * (1 + 2 * Δ / kappa) = kappa + 2 * Δ := by
    field_simp [hk0]
  have hstep : (spectralBlockSteps Δ : ℝ) * Δ < kappa + 2 * Δ := by
    have h2 := mul_lt_mul_of_pos_right hlt hΔ
    have hkd : kappa / Δ * Δ = kappa := div_mul_cancel₀ _ (ne_of_gt hΔ)
    calc (spectralBlockSteps Δ : ℝ) * Δ < (kappa / Δ + 2) * Δ := h2
      _ = kappa / Δ * Δ + 2 * Δ := by ring
      _ = kappa + 2 * Δ := by rw [hkd]
  rw [hid]
  linarith

/-! ### Operator-theoretic weld: adjoint-fixed vacuum and subspace contraction -/

section OperatorWeld

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Orthogonal complement of the vacuum ray `ℝ ∙ ω`. -/
noncomputable def vacuumPerp (ω : H) : Submodule ℝ H :=
  (Submodule.span ℝ {ω})ᗮ

/-- Invariance of `ω^⊥` under `T` from `T† ω = ω`: for `φ ∈ ω^⊥`,
    `⟪ω, T φ⟫ = ⟪T† ω, φ⟫ = ⟪ω, φ⟫ = 0`. -/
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
noncomputable def restrictOp {V : Submodule ℝ H} (T : H →L[ℝ] H) (hInv : ∀ x ∈ V, T x ∈ V) :
    V →L[ℝ] V where
  toLinearMap := T.toLinearMap.restrict hInv
  cont := (T.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
lemma coe_restrictOp {V : Submodule ℝ H} (T : H →L[ℝ] H) (hInv : ∀ x ∈ V, T x ∈ V)
    (v : V) : ((restrictOp T hInv v : V) : H) = T (v : H) :=
  rfl

/-- Pointwise decay of the powers of `T` on an invariant submodule: with
    `‖T y‖ ≤ exp (-Δ) * ‖y‖` on `V`, every power satisfies
    `‖(T ^ n) x‖ ≤ (exp (-Δ)) ^ n * ‖x‖` for `x ∈ V`. Bounding powers
    pointwise avoids the operator-norm ring structure on the submodule. -/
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

/-- **Volume-Independent Spectral Weld (operator form, `thm:weld`)**: for a
    bounded operator `T` with `T† ω = ω` and `‖T|_{ω^⊥}‖ ≤ exp (-Δ)` (`Δ > 0`),
    the blocked operator `T_blocked := T ^ n₀(Δ)` satisfies
    `‖T_blocked|_{ω^⊥}‖ < q4D`, and the welded gap `weldedSpectralGap Δ`
    satisfies the sharp two-sided bound
    `Δ / (1 + 2 Δ / κ) < weldedSpectralGap Δ < Δ`. -/
theorem volume_independent_spectral_weld
    (T : H →L[ℝ] H) (ω : H) (hAdj : T.adjoint ω = ω)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hInv : ∀ x ∈ vacuumPerp ω, T x ∈ vacuumPerp ω :=
      fun _ hx => mem_vacuumPerp_map_of_adjoint_fix T hAdj hx)
    (hGap : ‖restrictOp T hInv‖ ≤ Real.exp (-Δ)) :
    ‖restrictOp (T ^ spectralBlockSteps Δ)
        (fun x hx => mem_inv_pow T hInv (spectralBlockSteps Δ) hx)‖ < q4D ∧
    (0 < weldedSpectralGap Δ ∧
     Δ / (1 + 2 * Δ / kappa) < weldedSpectralGap Δ ∧
     weldedSpectralGap Δ < Δ) := by
  refine ⟨?_, weldedSpectralGap_pos Δ, weldedSpectralGap_sharp_lower hΔ,
    weldedSpectralGap_lt hΔ⟩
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
  have hnorm : ‖restrictOp (T ^ spectralBlockSteps Δ) (fun x hx => mem_inv_pow T hInv (spectralBlockSteps Δ) hx)‖
      ≤ (Real.exp (-Δ)) ^ spectralBlockSteps Δ := by
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro v
    calc ‖restrictOp (T ^ spectralBlockSteps Δ) (fun x hx => mem_inv_pow T hInv (spectralBlockSteps Δ) hx) v‖
        = ‖(T ^ spectralBlockSteps Δ) (v : H)‖ := rfl
      _ ≤ (Real.exp (-Δ)) ^ spectralBlockSteps Δ * ‖(v : H)‖ :=
          hdec (spectralBlockSteps Δ) v.property
      _ = (Real.exp (-Δ)) ^ spectralBlockSteps Δ * ‖v‖ := rfl
  calc ‖restrictOp (T ^ spectralBlockSteps Δ) (fun x hx => mem_inv_pow T hInv (spectralBlockSteps Δ) hx)‖
      ≤ (Real.exp (-Δ)) ^ spectralBlockSteps Δ := hnorm
    _ < q4D := spectral_block_contraction hΔ

end OperatorWeld

end Imscribing.YangMills.SpectralWeld

#print axioms Imscribing.YangMills.SpectralWeld.q4D_eq
#print axioms Imscribing.YangMills.SpectralWeld.q4D_pos
#print axioms Imscribing.YangMills.SpectralWeld.q4D_lt_one
#print axioms Imscribing.YangMills.SpectralWeld.kappa_pos
#print axioms Imscribing.YangMills.SpectralWeld.exp_neg_kappa_eq_q4D
#print axioms Imscribing.YangMills.SpectralWeld.spectralBlockSteps_pos
#print axioms Imscribing.YangMills.SpectralWeld.spectralBlockSteps_mul_gt_kappa
#print axioms Imscribing.YangMills.SpectralWeld.spectral_block_contraction
#print axioms Imscribing.YangMills.SpectralWeld.weldedSpectralGap_pos
#print axioms Imscribing.YangMills.SpectralWeld.weldedSpectralGap_lt
#print axioms Imscribing.YangMills.SpectralWeld.weldedSpectralGap_uniform_lower
#print axioms Imscribing.YangMills.SpectralWeld.dobrushinAlpha_lt_one_of_bound
#print axioms Imscribing.YangMills.SpectralWeld.blocked_iterate_decay
#print axioms Imscribing.YangMills.SpectralWeld.feed_gap_ratio
#print axioms Imscribing.YangMills.SpectralWeld.blocked_transfer_gap_feed
#print axioms Imscribing.YangMills.SpectralWeld.spectralBlockSteps_ge_two
#print axioms Imscribing.YangMills.SpectralWeld.spectralBlockSteps_lt_kappa_div_add_two
#print axioms Imscribing.YangMills.SpectralWeld.weldedSpectralGap_sharp_lower
#print axioms Imscribing.YangMills.SpectralWeld.mem_vacuumPerp_map_of_adjoint_fix
#print axioms Imscribing.YangMills.SpectralWeld.mem_inv_pow
#print axioms Imscribing.YangMills.SpectralWeld.coe_restrictOp
#print axioms Imscribing.YangMills.SpectralWeld.pow_norm_le
#print axioms Imscribing.YangMills.SpectralWeld.volume_independent_spectral_weld
