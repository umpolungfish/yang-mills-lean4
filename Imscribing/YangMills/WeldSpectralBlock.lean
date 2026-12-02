import Mathlib

/-!
# WeldSpectralBlock — Volume-Independent Spectral & Dobrushin Blocking for Route A <-> Route B

Replaces finite-volume global Doeblin blocking (`exp(-21 β |L³|)`) with spectral /
Dobrushin blocking `spectralBlockSteps Δ := ⌈κ / Δ⌉ + 1` over `q₄ᴅ = (27/52)² = 729/2704`.
-/

namespace Imscribing.YangMills.SpectralWeld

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

end Imscribing.YangMills.SpectralWeld
