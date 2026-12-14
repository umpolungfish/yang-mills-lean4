import Mathlib
import Imscribing.YangMills.YMKinematics

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped Real ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory SchwartzMap Set Filter Topology Matrix

namespace YM

/-! ## YMFock: the Fock-space model of a massive scalar theory on R^{1,3}

One-particle space: `L²(ℝ³, d³p / 2ω(p))` on the mass shell `ω(p) = √(‖p‖² + 1)`.
Full Fock space: the ℓ²-sum `lp (fun n => sector n) 2` of the n-particle
sectors `L²((Fin n → ℝ³), (d³p/2ω)^{⊗n})`. The inner product is by construction
the sum of sector inner products, so every Fock-space identity reduces to a
per-sector identity plus a tail bound. -/

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Spatial momenta and the relativistic dispersion -/

/-- Spatial momentum `ℝ³`. -/
abbrev Mom3 := EuclideanSpace ℝ (Fin 3)

/-- Relativistic dispersion `ω(p) = √(‖p‖² + 1)` at unit mass. -/
noncomputable def omega1 (p : Mom3) : ℝ := Real.sqrt (‖p‖ ^ 2 + 1)

theorem omega1_nonneg (p : Mom3) : 0 ≤ omega1 p := Real.sqrt_nonneg _

theorem one_le_omega1 (p : Mom3) : 1 ≤ omega1 p := by
  have h1 : (1 : ℝ) ≤ ‖p‖ ^ 2 + 1 := by linarith [pow_two_nonneg ‖p‖]
  have h2 : (1 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 + 1 := by rw [pow_two, one_mul]; exact h1
  exact (Real.le_sqrt (by norm_num) (by linarith [pow_two_nonneg ‖p‖])).mpr h2

theorem continuous_omega1 : Continuous omega1 :=
  Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

theorem measurable_omega1 : Measurable omega1 := continuous_omega1.measurable

/-! ### The mass-shell measure `d³p / (2 ω(p))` -/

/-- Mass-shell density `(2 ω(p))⁻¹`, bounded by `1` since `ω ≥ 1`. -/
noncomputable def shellDensity : Mom3 → ℝ≥0∞ := fun p => ENNReal.ofReal ((2 * omega1 p)⁻¹)

theorem shellDensity_le_one (p : Mom3) : shellDensity p ≤ 1 := by
  unfold shellDensity
  rw [inv_eq_one_div]
  refine le_trans (ENNReal.ofReal_le_ofReal (q := 1) ?_) ?_
  · exact (div_le_one (by linarith [one_le_omega1 p])).mpr (by linarith [one_le_omega1 p])
  · rw [ENNReal.ofReal_one]

theorem measurable_shellDensity : Measurable shellDensity :=
  ENNReal.continuous_ofReal.measurable.comp (measurable_omega1.const_mul 2).inv

/-- The one-particle mass-shell measure `d³p / (2 ω(p))`. -/
noncomputable def shellMeasure : Measure Mom3 := volume.withDensity shellDensity

theorem shellMeasure_apply {s : Set Mom3} (hs : MeasurableSet s) :
    shellMeasure s = ∫⁻ p in s, shellDensity p ∂volume := by
  simp only [shellMeasure]
  exact MeasureTheory.withDensity_apply shellDensity hs

theorem shellMeasure_le_volume {s : Set Mom3} (hs : MeasurableSet s) :
    shellMeasure s ≤ volume s := by
  rw [shellMeasure_apply hs]
  refine (lintegral_mono (fun p => shellDensity_le_one p)).trans ?_
  rw [lintegral_const, Measure.restrict_apply (MeasurableSet.univ), Set.univ_inter, one_mul]

/-- Increasing annular cover of `ℝ³` by finite-`shellMeasure` sets. -/
private noncomputable def shellAnnulus (n : ℕ) : Set Mom3 :=
  Metric.ball (0 : Mom3) ((n : ℝ) + 1) \ Metric.ball (0 : Mom3) (n : ℝ)

theorem measurableSet_shellAnnulus (n : ℕ) : MeasurableSet (shellAnnulus n) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

private theorem shellAnnulus_disjoint {m n : ℕ} (h : m < n) :
    Disjoint (shellAnnulus m) (shellAnnulus n) := by
  have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have h2 : Metric.ball (0 : Mom3) ((m : ℝ) + 1) ⊆ Metric.ball (0 : Mom3) ((n : ℝ)) :=
    Metric.ball_subset_ball h1
  simp only [shellAnnulus, Set.disjoint_iff]
  intro x hx
  exact hx.2.2 (h2 hx.1.1)

theorem shellAnnulus_pairwise :
    Pairwise fun m n => Disjoint (shellAnnulus m) (shellAnnulus n) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact shellAnnulus_disjoint h
  · exact Disjoint.symm (shellAnnulus_disjoint h)

theorem iUnion_shellAnnulus : ⋃ n, shellAnnulus n = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  refine Set.mem_iUnion.mpr ⟨Nat.floor ‖p‖, ?_⟩
  refine ⟨?_, fun hlt => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact Nat.lt_floor_add_one ‖p‖
  · rw [Metric.mem_ball, dist_zero_right] at hlt
    exact absurd hlt (not_lt.mpr (Nat.floor_le (norm_nonneg p)))

theorem shellMeasure_shellAnnulus_lt_top (n : ℕ) :
    shellMeasure (shellAnnulus n) < ∞ := by
  calc shellMeasure (shellAnnulus n) ≤ volume (shellAnnulus n) :=
      shellMeasure_le_volume (measurableSet_shellAnnulus n)
    _ ≤ volume (Metric.ball (0 : Mom3) ((n : ℝ) + 1)) :=
      measure_mono (fun x hx => hx.1)
    _ < ∞ := measure_ball_lt_top

instance instSigmaFiniteShellMeasure : SigmaFinite shellMeasure :=
  Measure.FiniteSpanningSetsIn.sigmaFinite
    (C := {s | MeasurableSet s})
    ⟨shellAnnulus, measurableSet_shellAnnulus,
      fun n => shellMeasure_shellAnnulus_lt_top n, iUnion_shellAnnulus⟩

/-! ### Sectors and the Fock Hilbert space -/

/-- The n-particle sector measure `(d³p/2ω)^{⊗n}`. -/
noncomputable def sectorMeasure (n : ℕ) : Measure (Fin n → Mom3) :=
  Measure.pi fun _ : Fin n => shellMeasure

instance instSigmaFiniteSectorMeasure (n : ℕ) : SigmaFinite (sectorMeasure n) := by
  unfold sectorMeasure
  infer_instance

theorem sectorMeasure_zero_univ : sectorMeasure 0 Set.univ = 1 := by
  simp [sectorMeasure, Measure.pi_empty_univ]

/-- The n-particle sector `L²((Fin n → Mom3), (d³p/2ω)^{⊗n})`. -/
noncomputable abbrev SectorL2 (n : ℕ) := (Fin n → Mom3) →₂[sectorMeasure n] ℂ

/-- The Fock Hilbert space: the ℓ²-sum over particle-number sectors. -/
noncomputable abbrev YMHilb := lp (fun n : ℕ => SectorL2 n) 2

theorem hilb_add_apply (u w : YMHilb) (k : ℕ) : (u + w) k = u k + w k := rfl

theorem hilb_smul_apply (c : ℂ) (u : YMHilb) (k : ℕ) : (c • u) k = c • u k := rfl

/-! ### Scalar-series helpers -/

theorem re_hasSum {K : Type*} [RCLike K] {a : ℕ → K} {s : K} (ha : HasSum a s) :
    HasSum (fun n => RCLike.re (a n)) (RCLike.re s) :=
  HasSum.map ha RCLike.reCLM RCLike.reCLM.cont

theorem conj_hasSum {K : Type*} [RCLike K] {a : ℕ → K} {s : K} (ha : HasSum a s) :
    HasSum (fun n => starRingEnd K (a n)) (starRingEnd K s) :=
  HasSum.map ha (starRingEnd K) RCLike.continuous_conj

theorem re_tsum {K : Type*} [RCLike K] {a : ℕ → K} (ha : Summable a) :
    RCLike.re (∑' n, a n) = ∑' n, RCLike.re (a n) := (re_hasSum ha.hasSum).tsum_eq.symm

theorem conj_tsum {K : Type*} [RCLike K] {a : ℕ → K} (ha : Summable a) :
    starRingEnd K (∑' n, a n) = ∑' n, starRingEnd K (a n) := (conj_hasSum ha.hasSum).tsum_eq.symm

theorem mul_tsum_left {K : Type*} [RCLike K] (c : K) (a : ℕ → K) (ha : Summable a) :
    ∑' n, c * a n = c * ∑' n, a n := by
  simpa [smul_eq_mul] using (ha.hasSum.const_smul c).tsum_eq

/-! ### The inner product as a sector sum -/

theorem summable_inner (u v : YMHilb) : Summable fun n => inner ℂ (u n) (v n) := by
  have h2 : ((2 : ℝ≥0∞)).toReal = 2 := by simp
  have hu : Summable fun n => ‖u n‖ ^ 2 := by
    have h := (lp.memℓp u).summable (by rw [h2]; norm_num)
    simpa only [h2, Real.rpow_two] using h
  have hv : Summable fun n => ‖v n‖ ^ 2 := by
    have h := (lp.memℓp v).summable (by rw [h2]; norm_num)
    simpa only [h2, Real.rpow_two] using h
  have hdom : Summable fun n => ‖u n‖ ^ 2 + ‖v n‖ ^ 2 := hu.add hv
  have hle : ∀ n, ‖inner ℂ (u n) (v n)‖ ≤ ‖u n‖ ^ 2 + ‖v n‖ ^ 2 := by
    intro n
    have h1 : ‖inner ℂ (u n) (v n)‖ ≤ ‖u n‖ * ‖v n‖ := norm_inner_le_norm _ _
    have h3 : (2:ℝ) * (‖u n‖ * ‖v n‖) ≤ ‖u n‖ ^ 2 + ‖v n‖ ^ 2 := by
      have hs := sq_nonneg (‖u n‖ - ‖v n‖)
      linear_combination hs
    have h4 : (0:ℝ) ≤ ‖u n‖ * ‖v n‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact h1.trans (by linarith)
  refine Summable.of_norm ?_
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hdom

/-- The inner product on the Fock space: sum of sector inner products. -/
noncomputable instance instInnerYMHilb : Inner ℂ YMHilb where
  inner u v := ∑' n : ℕ, inner ℂ (u n) (v n)

@[simp]
theorem innerYMHilb_eq (u v : YMHilb) :
    inner ℂ u v = ∑' n : ℕ, inner ℂ (u n) (v n) := rfl

theorem normYMHilb_eq (u : YMHilb) :
    ‖u‖ = Real.sqrt (∑' n : ℕ, ‖u n‖ ^ 2) := by
  have hn := lp.norm_eq_tsum_rpow (p := (2 : ℝ≥0∞)) (by simp) u
  rw [Real.sqrt_eq_rpow]
  simpa only [show ((2 : ℝ≥0∞)).toReal = 2 from by simp, Real.rpow_two] using hn

noncomputable instance instInnerProductSpaceYMHilb : InnerProductSpace ℂ YMHilb where
  norm_sq_eq_re_inner u := by
    rw [normYMHilb_eq, Real.sq_sqrt (tsum_nonneg fun n => pow_two_nonneg (‖u n‖)),
      innerYMHilb_eq, re_tsum (summable_inner u u)]
    exact tsum_congr fun n => (inner_self_eq_norm_sq (u n)).symm
  conj_inner_symm u v := by
    simp only [innerYMHilb_eq]
    rw [conj_tsum (summable_inner v u)]
    exact tsum_congr fun n => inner_conj_symm (u n) (v n)
  add_left u w v := by
    simp only [innerYMHilb_eq]
    have hcoe : ∀ n, inner ℂ ((u + w) n) (v n) =
        inner ℂ (u n) (v n) + inner ℂ (w n) (v n) := by
      intro n
      rw [hilb_add_apply u w n, inner_add_left]
    rw [tsum_congr hcoe]
    exact ((summable_inner u v).hasSum.add (summable_inner w v).hasSum).tsum_eq
  smul_left u v r := by
    simp only [innerYMHilb_eq]
    have hcoe : ∀ n, inner ℂ ((r • u) n) (v n) =
        starRingEnd ℂ r * inner ℂ (u n) (v n) := by
      intro n
      rw [hilb_smul_apply r u n, inner_smul_left]
    rw [tsum_congr hcoe]
    exact mul_tsum_left _ _ (summable_inner u v)

/-! ### The vacuum -/

/-- The vacuum sector: constant `1` on the one-point zero-particle sector. -/
noncomputable def vacuumSector : SectorL2 0 :=
  MemLp.toLp (fun _ => (1 : ℂ))
    ⟨aestronglyMeasurable_const, by
      rw [eLpNorm_const' (1 : ℂ) two_ne_zero (by simp), sectorMeasure_zero_univ]
      simp⟩

theorem vacuumSector_norm : ‖vacuumSector‖ = 1 := by
  simp only [vacuumSector, Lp.norm_toLp]
  rw [eLpNorm_const' (1 : ℂ) two_ne_zero (by simp), sectorMeasure_zero_univ]
  simp

/-- Embed a one-sector vector into the Fock space: `f` in sector `n`, zero elsewhere. -/
noncomputable def sectorVec (n : ℕ) (f : SectorL2 n) : YMHilb :=
  ⟨fun k => if h : k = n then (h.symm ▸ f : SectorL2 k) else 0, by
    refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by norm_num)
    refine Set.Finite.subset (Set.finite_singleton n) fun k hk => ?_
    by_cases h : k = n
    · exact h
    · simp only [Set.mem_setOf_eq, dif_neg h] at hk
      exact absurd hk (by simp)⟩

theorem sectorVec_apply (n : ℕ) (f : SectorL2 n) (k : ℕ) :
    sectorVec n f k = if h : k = n then (h.symm ▸ f : SectorL2 k) else 0 := rfl

theorem sectorVec_self (n : ℕ) (f : SectorL2 n) : sectorVec n f n = f := by
  rw [sectorVec_apply, dif_pos rfl]

theorem sectorVec_of_ne {n b : ℕ} (hb : b ≠ n) (f : SectorL2 n) : sectorVec n f b = 0 := by
  rw [sectorVec_apply, dif_neg hb]

theorem sectorVec_norm (n : ℕ) (f : SectorL2 n) : ‖sectorVec n f‖ = ‖f‖ := by
  have hn := lp.norm_eq_tsum_rpow (p := (2 : ℝ≥0∞)) (by simp) (sectorVec n f)
  simp only [show ((2 : ℝ≥0∞)).toReal = 2 from by simp, Real.rpow_two] at hn
  rw [← Real.sqrt_eq_rpow] at hn
  have htsum : ∑' k : ℕ, ‖sectorVec n f k‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [tsum_eq_single n (fun b hb => by
      rw [sectorVec_apply, dif_neg hb]; simp)]
    rw [sectorVec_apply, dif_pos rfl]
  rw [hn, htsum]
  exact Real.sqrt_sq (norm_nonneg f)

/-- The Fock vacuum: the unit vector supported on the zero-particle sector. -/
noncomputable def vacuumF : YMHilb := sectorVec 0 vacuumSector

theorem vacuumF_norm : ‖vacuumF‖ = 1 := by
  simp only [vacuumF, sectorVec_norm, vacuumSector_norm]

theorem inner_vacuumF_left (u : YMHilb) :
    inner ℂ vacuumF u = inner ℂ vacuumSector (u 0) := by
  rw [innerYMHilb_eq, tsum_eq_single 0 (fun b hb => by
    simp [vacuumF, sectorVec_apply, hb, inner_zero_left]),
    show vacuumF 0 = vacuumSector from sectorVec_self 0 vacuumSector]

section ShellTransport
/-! ### Bridging `Mom3` to the kinematics Pi-type -/

/-- The Fock dispersion agrees with the kinematics dispersion under `ofLp`. -/
theorem omega1_eq_omega (p : Mom3) : omega1 p = omega (WithLp.ofLp p) := by
  unfold omega1 omega
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, add_comm, pow_two]

/-- Lebesgue volume on `EuclideanSpace ℝ ι` is the pushforward of the Pi-volume. -/
theorem volumeEuclidean_eq_map (ι : Type) [Fintype ι] :
    (volume : Measure (EuclideanSpace ℝ ι))
      = Measure.map (WithLp.toLp (p := 2) (V := ι → ℝ)) (volume : Measure (ι → ℝ)) :=
  (PiLp.volume_preserving_toLp ι).map_eq.symm

/-- Lintegral transport from `Mom3` to the Pi-type, for arbitrary integrands. -/
theorem lintegral_mom_toLp {g : Mom3 → ℝ≥0∞} :
    ∫⁻ q : Mom3, g q ∂volume
      = ∫⁻ q' : Fin 3 → ℝ, g (WithLp.toLp 2 q') ∂volume := by
  rw [volumeEuclidean_eq_map]
  exact MeasurableEmbedding.lintegral_map
    (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) g

theorem ofLp_inj {p q : Mom3} (h : WithLp.ofLp p = WithLp.ofLp q) : p = q := by
  simpa using congrArg (WithLp.toLp 2 (V := Fin 3 → ℝ)) h

/-! ### The Lorentz shell map on `Mom3` -/

/-- The Lorentz shell map transported to `Mom3`. -/
noncomputable def TvM (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Mom3) : Mom3 :=
  WithLp.toLp 2 (Tv Λ (WithLp.ofLp p))

theorem ofLp_TvM {Λ : Matrix (Fin 4) (Fin 4) ℝ} (p : Mom3) :
    WithLp.ofLp (TvM Λ p) = Tv Λ (WithLp.ofLp p) := rfl

theorem measurable_omega_ofLp :
    Measurable (fun p : Mom3 => omega (WithLp.ofLp p)) :=
  (continuous_iff_continuousAt.mpr fun x : Fin 3 → ℝ =>
    (hasFDerivAt_omega x).continuousAt).measurable.comp
    (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))

theorem measurable_Tv_ofLp (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    Measurable (fun p : Mom3 => Tv Λ (WithLp.ofLp p)) := by
  rw [measurable_pi_iff]
  intro i
  have hi : (fun p : Mom3 => Tv Λ (WithLp.ofLp p) i)
      = fun p : Mom3 => Λ i.succ 0 * omega (WithLp.ofLp p)
          + ∑ j : Fin 3, Λ i.succ j.succ * (WithLp.ofLp p) j := by
    funext p
    rw [show Tv Λ (WithLp.ofLp p) i = (Λ *ᵥ shellVec (WithLp.ofLp p)) i.succ from rfl,
      mulVec_shellVec]
  rw [hi]
  have hproj : ∀ j : Fin 3, Measurable (fun p : Mom3 => (WithLp.ofLp p) j) := fun j =>
    (continuous_apply j).measurable.comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  refine Measurable.add (measurable_const.mul measurable_omega_ofLp) ?_
  exact (Finset.stronglyMeasurable_fun_sum _
    (fun j _ => (measurable_const.mul (hproj j)).stronglyMeasurable)).measurable

theorem measurable_TvM (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Measurable (TvM Λ) := by
  rw [measurable_comap_iff]
  exact measurable_Tv_ofLp Λ

theorem TvM_injective {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) :
    Function.Injective (TvM Λ) := by
  intro p q hpq
  refine ofLp_inj (Tv_injective hLor hu ht00 ?_)
  exact (ofLp_TvM p).symm.trans (hpq ▸ (ofLp_TvM q))

theorem TvM_surjective {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) : Function.Surjective (TvM Λ) := by
  intro r
  obtain ⟨p', hp'⟩ := Tv_surjective hLor hu hdet ht00 (WithLp.ofLp r)
  refine ⟨WithLp.toLp 2 p', ?_⟩
  show WithLp.toLp 2 (Tv Λ (WithLp.ofLp (WithLp.toLp 2 p'))) = r
  rw [WithLp.ofLp_toLp, hp']

/-! ### Change of variables for the mass-shell weight on `Mom3` -/

/-- The kinematics CoV transported to `Mom3` (raw weight form). -/
theorem lintegral_shell_Tv_mom {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) (g : Mom3 → ℝ≥0∞) :
    ∫⁻ q : Mom3, g q * ENNReal.ofReal ((2 * omega (WithLp.ofLp q))⁻¹) ∂volume
      = ∫⁻ p : Mom3, g (TvM Λ p) * ENNReal.ofReal ((2 * omega (WithLp.ofLp p))⁻¹) ∂volume := by
  rw [lintegral_mom_toLp, lintegral_mom_toLp]
  exact lintegral_shell_Tv hLor hu hdet ht00 (fun q => g (WithLp.toLp 2 q))

/-- The Fock shell density is the kinematics mass-shell weight. -/
theorem shellDensity_eq (p : Mom3) :
    shellDensity p = ENNReal.ofReal ((2 * omega (WithLp.ofLp p))⁻¹) := by
  unfold shellDensity
  rw [omega1_eq_omega]

/-- The mass-shell measure `d³p/2ω` is invariant under the Lorentz shell map. -/
theorem lintegral_shellMeasure_Tv_mom {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) {F : Mom3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q : Mom3, F q ∂shellMeasure = ∫⁻ p : Mom3, F (TvM Λ p) ∂shellMeasure := by
  have hF' : Measurable (fun p => F (TvM Λ p)) := hF.comp (measurable_TvM Λ)
  simp only [shellMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul volume measurable_shellDensity hF,
    lintegral_withDensity_eq_lintegral_mul volume measurable_shellDensity hF']
  simp only [Pi.mul_apply]
  have e1 : ∫⁻ q : Mom3, shellDensity q * F q ∂volume
      = ∫⁻ q : Mom3, F q * ENNReal.ofReal ((2 * omega (WithLp.ofLp q))⁻¹) ∂volume := by
    refine lintegral_congr fun q => ?_
    rw [shellDensity_eq q, mul_comm]
  have e2 : ∫⁻ p : Mom3, shellDensity p * F (TvM Λ p) ∂volume
      = ∫⁻ p : Mom3, F (TvM Λ p) * ENNReal.ofReal ((2 * omega (WithLp.ofLp p))⁻¹) ∂volume := by
    refine lintegral_congr fun p => ?_
    rw [shellDensity_eq p, mul_comm]
  rw [e1, e2, lintegral_shell_Tv_mom hLor hu hdet ht00]

end ShellTransport

section LorInv

variable {A X Y Λ Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ}

/-! ### Matrix-inverse helpers -/

theorem isUnit_det_inv (hA : IsUnit A.det) : IsUnit (A⁻¹).det := by
  have h1 : (A⁻¹).det * A.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨A.det, h1⟩

theorem matrix_mul_inv (hX : IsUnit X.det) (hY : IsUnit Y.det) : (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  have hXY : IsUnit (X * Y).det := by rw [Matrix.det_mul]; exact hX.mul hY
  have h1 : (X * Y) * (Y⁻¹ * X⁻¹) = 1 := by
    rw [mul_assoc X Y (Y⁻¹ * X⁻¹), ← mul_assoc Y Y⁻¹ X⁻¹, Matrix.mul_nonsing_inv Y hY,
      one_mul, Matrix.mul_nonsing_inv X hX]
  have h2 : (Y⁻¹ * X⁻¹) * (X * Y) = 1 := by
    rw [mul_assoc Y⁻¹ X⁻¹ (X * Y), ← mul_assoc X⁻¹ X Y, Matrix.nonsing_inv_mul X hX,
      one_mul, Matrix.nonsing_inv_mul Y hY]
  have h3 : (X * Y) * ((X * Y)⁻¹ - Y⁻¹ * X⁻¹) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hXY, h1, sub_self]
  have h4 : (X * Y)⁻¹ * ((X * Y) * ((X * Y)⁻¹ - Y⁻¹ * X⁻¹)) = (X * Y)⁻¹ * 0 := by
    rw [h3, mul_zero]
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ hXY, one_mul, mul_zero] at h4
  exact sub_eq_zero.mp h4

theorem matrix_inv_inv (hA : IsUnit A.det) : (A⁻¹)⁻¹ = A := by
  have huI : IsUnit (A⁻¹).det := isUnit_det_inv hA
  have h1 : A⁻¹ * ((A⁻¹)⁻¹ - A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ huI, Matrix.nonsing_inv_mul A hA, sub_self]
  have h2 : (A⁻¹)⁻¹ * (A⁻¹ * ((A⁻¹)⁻¹ - A)) = (A⁻¹)⁻¹ * 0 := by
    rw [h1, mul_zero]
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ huI, one_mul, mul_zero] at h2
  exact sub_eq_zero.mp h2

theorem matrix_inv_transpose (hA : IsUnit A.det) : (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
  have hAT : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hA
  have h1 : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
  have h3 : Aᵀ * ((Aᵀ)⁻¹ - (A⁻¹)ᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hAT, h1, sub_self]
  have h4 : (Aᵀ)⁻¹ * (Aᵀ * ((Aᵀ)⁻¹ - (A⁻¹)ᵀ)) = (Aᵀ)⁻¹ * 0 := by
    rw [h3, mul_zero]
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ hAT, one_mul, mul_zero] at h4
  exact sub_eq_zero.mp h4

theorem eta_inv_self : eta⁻¹ = eta := by
  have huE : IsUnit eta.det :=
    (isUnit_iff_isUnit_det eta).mp (isUnit_iff_exists_inv.mpr ⟨eta, eta_sq⟩)
  have h1 : eta * (eta⁻¹ - eta) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv eta huE, eta_sq, sub_self]
  have h2 : eta⁻¹ * (eta * (eta⁻¹ - eta)) = eta⁻¹ * 0 := by rw [h1, mul_zero]
  rw [← mul_assoc, Matrix.nonsing_inv_mul eta huE, one_mul, mul_zero] at h2
  exact sub_eq_zero.mp h2

/-! ### The Lorentz inverse -/

theorem lorentz_step (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) :
    Λᵀ * eta = eta * Λ⁻¹ := by
  have h1 : (Λᵀ * eta * Λ) * Λ⁻¹ = eta * Λ⁻¹ := by rw [hLor]
  rw [mul_assoc, Matrix.mul_nonsing_inv Λ hu, mul_one] at h1
  exact h1

theorem lorentz_inv_eq (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) :
    Λ⁻¹ = eta * Λᵀ * eta := by
  have hstep := lorentz_step hLor hu
  have h2 : eta * (Λᵀ * eta) = eta * (eta * Λ⁻¹) := by rw [hstep]
  rw [← mul_assoc, ← mul_assoc, eta_sq, one_mul] at h2
  exact h2.symm

/-- Row law: the squared length of the first row of a Lorentz matrix. -/
theorem lorentz_row_sq (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) :
    (Λ 0 0)^2 - ((Λ 0 1)^2 + (Λ 0 2)^2 + (Λ 0 3)^2) = 1 := by
  have h := lorentz_row_law' hLor hu 0 0
  rw [Fin.sum_univ_succ, if_pos (show (0 : Fin 4) = 0 by rfl), dd_zero] at h
  simp only [dd_succ] at h
  rw [Fin.sum_univ_three] at h
  rw [show Λ 0 (Fin.succ (0 : Fin 3)) = Λ 0 1 by rfl,
      show Λ 0 (Fin.succ (1 : Fin 3)) = Λ 0 2 by rfl,
      show Λ 0 (Fin.succ (2 : Fin 3)) = Λ 0 3 by rfl] at h
  linear_combination (norm := ring_nf) h

/-- Column law: the squared length of the first column of a Lorentz matrix. -/
theorem lorentz_col_sq (hLor : Λᵀ * eta * Λ = eta) :
    (Λ 0 0)^2 - ((Λ 1 0)^2 + (Λ 2 0)^2 + (Λ 3 0)^2) = 1 := by
  have h := hLor_entry hLor 0 0
  rw [Fin.sum_univ_succ, if_pos (show (0 : Fin 4) = 0 by rfl), dd_zero] at h
  simp only [dd_succ] at h
  rw [Fin.sum_univ_three] at h
  rw [show Λ (Fin.succ (0 : Fin 3)) 0 = Λ 1 0 by rfl,
      show Λ (Fin.succ (1 : Fin 3)) 0 = Λ 2 0 by rfl,
      show Λ (Fin.succ (2 : Fin 3)) 0 = Λ 3 0 by rfl] at h
  linear_combination (norm := ring_nf) h

/-- Closure of the Lorentz conditions under multiplication. -/
theorem lorentz_good_mul (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hL2 : Λ2ᵀ * eta * Λ2 = eta) :
    (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta := by
  have h : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = Λ2ᵀ * (Λ1ᵀ * eta * Λ1) * Λ2 := by
    rw [Matrix.transpose_mul]
    simp only [mul_assoc]
  rw [h, hL1, hL2]

/-- The 00-entry of a product of normalized Lorentz matrices is strictly positive. -/
theorem lorentz_mul_t00 (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta)
    (ht1 : 0 < Λ1 0 0) (ht2 : 0 < Λ2 0 0) : 0 < (Λ1 * Λ2) 0 0 := by
  have hr1 := lorentz_row_sq hL1 hu1
  have hc2 := lorentz_col_sq hL2
  have hent : (Λ1 * Λ2) 0 0
      = Λ1 0 0 * Λ2 0 0 + (Λ1 0 1 * Λ2 1 0 + Λ1 0 2 * Λ2 2 0 + Λ1 0 3 * Λ2 3 0) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_succ,
      show (Fin.succ (0 : Fin 3) : Fin 4) = 1 by rfl,
      show ((Fin.succ 0).succ : Fin 4) = 2 by rfl,
      show ((Fin.succ 0).succ.succ : Fin 4) = 3 by rfl]
    ring
  have hcs : (Λ1 0 1 * Λ2 1 0 + Λ1 0 2 * Λ2 2 0 + Λ1 0 3 * Λ2 3 0) ^ 2
      ≤ ((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2) * ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2) := by
    have hid : ((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2) * ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2)
        - (Λ1 0 1 * Λ2 1 0 + Λ1 0 2 * Λ2 2 0 + Λ1 0 3 * Λ2 3 0) ^ 2
        = (Λ1 0 1 * Λ2 2 0 - Λ1 0 2 * Λ2 1 0)^2 + (Λ1 0 1 * Λ2 3 0 - Λ1 0 3 * Λ2 1 0)^2
          + (Λ1 0 2 * Λ2 3 0 - Λ1 0 3 * Λ2 2 0)^2 := by ring
    nlinarith [hid, sq_nonneg (Λ1 0 1 * Λ2 2 0 - Λ1 0 2 * Λ2 1 0),
      sq_nonneg (Λ1 0 1 * Λ2 3 0 - Λ1 0 3 * Λ2 1 0),
      sq_nonneg (Λ1 0 2 * Λ2 3 0 - Λ1 0 3 * Λ2 2 0)]
  have ha1 : (1:ℝ) ≤ Λ1 0 0 := by
    have h1 : (1:ℝ) ≤ (Λ1 0 0)^2 := by
      have s1 := sq_nonneg (Λ1 0 1); have s2 := sq_nonneg (Λ1 0 2)
      have s3 := sq_nonneg (Λ1 0 3)
      linarith
    have haSq : Real.sqrt ((Λ1 0 0)^2) = Λ1 0 0 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ht1]
    calc (1:ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ ≤ Real.sqrt ((Λ1 0 0)^2) := Real.sqrt_le_sqrt h1
      _ = Λ1 0 0 := haSq
  have hb1 : (1:ℝ) ≤ Λ2 0 0 := by
    have h1 : (1:ℝ) ≤ (Λ2 0 0)^2 := by
      have s1 := sq_nonneg (Λ2 1 0); have s2 := sq_nonneg (Λ2 2 0)
      have s3 := sq_nonneg (Λ2 3 0)
      linarith
    have hbSq : Real.sqrt ((Λ2 0 0)^2) = Λ2 0 0 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ht2]
    calc (1:ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ ≤ Real.sqrt ((Λ2 0 0)^2) := Real.sqrt_le_sqrt h1
      _ = Λ2 0 0 := hbSq
  have habPos : 0 < Λ1 0 0 * Λ2 0 0 := mul_pos ht1 ht2
  have hsq : ((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2) * ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2)
      < (Λ1 0 0 * Λ2 0 0)^2 := by
    have e1 : ((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2) = (Λ1 0 0)^2 - 1 := by linarith
    have e2 : ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2) = (Λ2 0 0)^2 - 1 := by linarith
    rw [e1, e2]
    nlinarith [ha1, hb1]
  have habs : -(Real.sqrt (((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2)
        * ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2)))
      ≤ Λ1 0 1 * Λ2 1 0 + Λ1 0 2 * Λ2 2 0 + Λ1 0 3 * Λ2 3 0 := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs] at h1
    have h2 := (abs_le.mp h1).1
    linarith
  have hsqrtXY : Real.sqrt (((Λ1 0 1)^2 + (Λ1 0 2)^2 + (Λ1 0 3)^2)
      * ((Λ2 1 0)^2 + (Λ2 2 0)^2 + (Λ2 3 0)^2)) < Λ1 0 0 * Λ2 0 0 := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_pos habPos] at h1
    exact h1
  linarith

/-- Full inverse closure for normalized Lorentz matrices. -/
theorem lorentz_inv_good (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    (Λ⁻¹)ᵀ * eta * (Λ⁻¹) = eta ∧ IsUnit (Λ⁻¹).det ∧ (Λ⁻¹).det = 1 ∧ 0 < (Λ⁻¹) 0 0 := by
  have huLdet : IsUnit (Λ⁻¹).det := isUnit_det_inv hu
  have hstep := lorentz_step hLor hu
  have hB : eta = (Λᵀ)⁻¹ * eta * Λ⁻¹ := by
    have h3 : (Λᵀ)⁻¹ * (Λᵀ * eta) = (Λᵀ)⁻¹ * (eta * Λ⁻¹) := by rw [hstep]
    rw [← mul_assoc, Matrix.nonsing_inv_mul (Λᵀ) (by rw [Matrix.det_transpose]; exact hu),
      one_mul, ← mul_assoc] at h3
    exact h3
  refine ⟨?_, huLdet, ?_, ?_⟩
  · rw [← matrix_inv_transpose hu]
    exact hB.symm
  · have hetaSq : eta.det * eta.det = 1 := by rw [← sq]; exact eta_det_sq
    rw [lorentz_inv_eq hLor hu, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet,
      mul_one]
    exact hetaSq
  · rw [lorentz_inv_eq hLor hu]
    have h00 : (eta * Λᵀ * eta) 0 0 = Λ 0 0 := by
      simp only [Matrix.mul_apply, eta_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [if_pos rfl, dd_zero, one_mul, mul_one]
        · intro b _ hb; rw [if_neg (fun h => hb h.symm), zero_mul]
        · simp
      · intro b _ hb; rw [if_neg hb, mul_zero]
      · simp
    rw [h00]
    exact ht00

/-! ### The one-particle shell transport -/

theorem tvM_shell_measurePreserving (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    MeasurePreserving (TvM Λ) shellMeasure shellMeasure := by
  refine ⟨measurable_TvM Λ, ?_⟩
  refine Measure.ext_of_lintegral shellMeasure fun F hF => ?_
  rw [lintegral_map hF (measurable_TvM Λ)]
  exact (lintegral_shellMeasure_Tv_mom hLor hu hdet ht00 hF).symm

/-- Composition of the shell transport maps. -/
theorem Tv_comp (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (ht2 : 0 < Λ2 0 0)
    (p : Fin 3 → ℝ) : Tv Λ1 (Tv Λ2 p) = Tv (Λ1 * Λ2) p := by
  have hLm := lorentz_good_mul hL1 hL2
  have hum : IsUnit ((Λ1 * Λ2).det) := by rw [Matrix.det_mul]; exact hu1.mul hu2
  have htm := lorentz_mul_t00 hL1 hu1 hL2 ht1 ht2
  apply shellVec_injective
  rw [← mulVec_shellVec_full hL1 hu1 ht1 (Tv Λ2 p), ← mulVec_shellVec_full hL2 hu2 ht2 p,
    Matrix.mulVec_mulVec, mulVec_shellVec_full hLm hum htm p]

theorem TvM_comp (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (ht2 : 0 < Λ2 0 0) (p : Mom3) :
    TvM Λ1 (TvM Λ2 p) = TvM (Λ1 * Λ2) p := by
  simp only [TvM, WithLp.ofLp_toLp]
  exact congrArg (WithLp.toLp 2) (Tv_comp hL1 hu1 ht1 hL2 hu2 ht2 (WithLp.ofLp p))

/-- The one-particle Lorentz operator on the mass-shell space. -/
noncomputable def lorU1mom (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) : (Mom3 →₂[shellMeasure] ℂ) →+ (Mom3 →₂[shellMeasure] ℂ) :=
  Lp.compMeasurePreserving (TvM Λ⁻¹)
    (tvM_shell_measurePreserving (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2)

theorem lorU1mom_isometry (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    Isometry ⇑(lorU1mom Λ hLor hu hdet ht00) :=
  Lp.isometry_compMeasurePreserving
    (tvM_shell_measurePreserving (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2)

theorem lorU1mom_mul (hLm : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta)
    (hum : IsUnit (Λ1 * Λ2).det) (hdm : (Λ1 * Λ2).det = 1) (htm : 0 < (Λ1 * Λ2) 0 0)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det)
    (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det)
    (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1mom (Λ1 * Λ2) hLm hum hdm htm g
      = lorU1mom Λ1 hL1 hu1 hd1 ht1 (lorU1mom Λ2 hL2 hu2 hd2 ht2 g) := by
  obtain ⟨hL1i, hu1i, hd1i, ht1i⟩ := lorentz_inv_good hL1 hu1 hd1 ht1
  obtain ⟨hL2i, hu2i, hd2i, ht2i⟩ := lorentz_inv_good hL2 hu2 hd2 ht2
  have hcomp : (TvM Λ2⁻¹) ∘ (TvM Λ1⁻¹) = TvM (Λ2⁻¹ * Λ1⁻¹) :=
    funext fun p => TvM_comp hL2i hu2i ht2i hL1i hu1i ht1i p
  have e1 : ↑↑(lorU1mom (Λ1 * Λ2) hLm hum hdm htm g)
      =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM ((Λ1 * Λ2)⁻¹) :=
    Lp.coeFn_compMeasurePreserving _ _
  have e2 : ↑↑(lorU1mom Λ1 hL1 hu1 hd1 ht1 (lorU1mom Λ2 hL2 hu2 hd2 ht2 g))
      =ᶠ[ae shellMeasure] (↑↑(lorU1mom Λ2 hL2 hu2 hd2 ht2 g)) ∘ TvM Λ1⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have eA : ↑↑(lorU1mom Λ2 hL2 hu2 hd2 ht2 g)
      =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM Λ2⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have e3 : (↑↑(lorU1mom Λ2 hL2 hu2 hd2 ht2 g)) ∘ TvM Λ1⁻¹
      =ᶠ[ae shellMeasure] ((↑↑g) ∘ TvM Λ2⁻¹) ∘ TvM Λ1⁻¹ := by
    have hT1 := tvM_shell_measurePreserving hL1i hu1i hd1i ht1i
    have eA' : ↑↑(lorU1mom Λ2 hL2 hu2 hd2 ht2 g)
        =ᶠ[ae (Measure.map (TvM Λ1⁻¹) shellMeasure)] (↑↑g) ∘ TvM Λ2⁻¹ := by
      rw [hT1.map_eq]
      exact eA
    exact MeasureTheory.ae_of_ae_map hT1.aemeasurable eA'
  have e4 : ((↑↑g) ∘ TvM Λ2⁻¹) ∘ TvM Λ1⁻¹ = (↑↑g) ∘ (TvM Λ2⁻¹ ∘ TvM Λ1⁻¹) := by
    funext x; simp only [Function.comp_apply]
  have e5 : (↑↑g) ∘ (TvM Λ2⁻¹ ∘ TvM Λ1⁻¹) = (↑↑g) ∘ TvM (Λ2⁻¹ * Λ1⁻¹) := by
    rw [hcomp]
  have e6 : (↑↑g) ∘ TvM (Λ2⁻¹ * Λ1⁻¹) = (↑↑g) ∘ TvM ((Λ1 * Λ2)⁻¹) := by
    rw [matrix_mul_inv hu1 hu2]
  have e4e : ((↑↑g) ∘ TvM Λ2⁻¹) ∘ TvM Λ1⁻¹ =ᶠ[ae shellMeasure]
      (↑↑g) ∘ (TvM Λ2⁻¹ ∘ TvM Λ1⁻¹) := Filter.Eventually.of_forall (congrFun e4)
  have e5e : (↑↑g) ∘ (TvM Λ2⁻¹ ∘ TvM Λ1⁻¹) =ᶠ[ae shellMeasure]
      (↑↑g) ∘ TvM (Λ2⁻¹ * Λ1⁻¹) := Filter.Eventually.of_forall (congrFun e5)
  have e6e : (↑↑g) ∘ TvM (Λ2⁻¹ * Λ1⁻¹) =ᶠ[ae shellMeasure]
      (↑↑g) ∘ TvM ((Λ1 * Λ2)⁻¹) := Filter.Eventually.of_forall (congrFun e6)
  rw [Lp.ext_iff]
  exact (e1.trans e6e.symm).trans
    (e5e.symm.trans (e4e.symm.trans (e3.symm.trans e2.symm)))

/-! ### Unit, inverses, and the linear-isometry packaging -/

theorem Tv_one (q : Fin 3 → ℝ) : Tv (1 : Matrix (Fin 4) (Fin 4) ℝ) q = q := by
  funext i
  simp [Tv, Matrix.one_mulVec, shellVec]

theorem TvM_one (p : Mom3) : TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) p = p := by
  simp only [TvM, Tv_one, WithLp.toLp_ofLp]

theorem lorU1mom_one (hLor : (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * eta
      * (1 : Matrix (Fin 4) (Fin 4) ℝ) = eta)
    (hu : IsUnit (1 : Matrix (Fin 4) (Fin 4) ℝ).det)
    (hdet : (1 : Matrix (Fin 4) (Fin 4) ℝ).det = 1)
    (ht00 : 0 < (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1mom (1 : Matrix (Fin 4) (Fin 4) ℝ) hLor hu hdet ht00 g = g := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := by simp
  have e1 : ↑↑(lorU1mom (1 : Matrix (Fin 4) (Fin 4) ℝ) hLor hu hdet ht00 g)
      =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  rw [h1] at e1
  have e2 : (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) = ↑↑g := by
    funext x; simp only [Function.comp_apply, TvM_one]
  rw [Lp.ext_iff]
  exact e1.trans (Filter.Eventually.of_forall (congrFun e2))

theorem lorU1mom_inv_left (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1mom Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1 (lorentz_inv_good hLor hu hdet ht00).2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.2
      (lorU1mom Λ hLor hu hdet ht00 g) = g := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  have hMP := tvM_shell_measurePreserving hLor hu hdet ht00
  have e1 : ↑↑(lorU1mom Λ⁻¹ hiL hiu hid hit (lorU1mom Λ hLor hu hdet ht00 g))
      =ᶠ[ae shellMeasure] (↑↑(lorU1mom Λ hLor hu hdet ht00 g)) ∘ TvM (Λ⁻¹)⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  rw [matrix_inv_inv hu] at e1
  have e2 : ↑↑(lorU1mom Λ hLor hu hdet ht00 g) =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM Λ⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have e3 : (↑↑(lorU1mom Λ hLor hu hdet ht00 g)) ∘ TvM Λ
      =ᶠ[ae shellMeasure] ((↑↑g) ∘ TvM Λ⁻¹) ∘ TvM Λ := by
    have hT : (↑↑(lorU1mom Λ hLor hu hdet ht00 g))
        =ᶠ[ae (Measure.map (TvM Λ) shellMeasure)] (↑↑g) ∘ TvM Λ⁻¹ := by
      rw [hMP.map_eq]
      exact e2
    exact MeasureTheory.ae_of_ae_map hMP.aemeasurable hT
  have hcomp : (TvM Λ⁻¹) ∘ (TvM Λ) = TvM (Λ⁻¹ * Λ) :=
    funext fun p => TvM_comp hiL hiu hit hLor hu ht00 p
  have e4 : ((↑↑g) ∘ TvM Λ⁻¹) ∘ TvM Λ = (↑↑g) ∘ (TvM Λ⁻¹ ∘ TvM Λ) := by
    funext x; simp only [Function.comp_apply]
  have e5 : (↑↑g) ∘ (TvM Λ⁻¹ ∘ TvM Λ) = (↑↑g) ∘ TvM (Λ⁻¹ * Λ) := by
    rw [hcomp]
  have e6 : (↑↑g) ∘ TvM (Λ⁻¹ * Λ) = (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [Matrix.nonsing_inv_mul Λ hu]
  have e7 : (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) = ↑↑g := by
    funext x; simp only [Function.comp_apply, TvM_one]
  have e4e : ((↑↑g) ∘ TvM Λ⁻¹) ∘ TvM Λ =ᶠ[ae shellMeasure]
      (↑↑g) ∘ (TvM Λ⁻¹ ∘ TvM Λ) := Filter.Eventually.of_forall (congrFun e4)
  have e5e : (↑↑g) ∘ (TvM Λ⁻¹ ∘ TvM Λ) =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM (Λ⁻¹ * Λ) :=
    Filter.Eventually.of_forall (congrFun e5)
  have e6e : (↑↑g) ∘ TvM (Λ⁻¹ * Λ) =ᶠ[ae shellMeasure]
      (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) := Filter.Eventually.of_forall (congrFun e6)
  have e7e : (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) =ᶠ[ae shellMeasure] ↑↑g :=
    Filter.Eventually.of_forall (congrFun e7)
  rw [Lp.ext_iff]
  exact (e1.trans e3).trans (e4e.trans (e5e.trans (e6e.trans e7e)))

theorem lorU1mom_inv_right (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1mom Λ hLor hu hdet ht00
      (lorU1mom Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1 (lorentz_inv_good hLor hu hdet ht00).2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.2 g)
      = g := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  have hMPi := tvM_shell_measurePreserving hiL hiu hid hit
  have e1 : ↑↑(lorU1mom Λ hLor hu hdet ht00 (lorU1mom Λ⁻¹ hiL hiu hid hit g))
      =ᶠ[ae shellMeasure] (↑↑(lorU1mom Λ⁻¹ hiL hiu hid hit g)) ∘ TvM Λ⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have e2 : ↑↑(lorU1mom Λ⁻¹ hiL hiu hid hit g)
      =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM (Λ⁻¹)⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  rw [matrix_inv_inv hu] at e2
  have e3 : (↑↑(lorU1mom Λ⁻¹ hiL hiu hid hit g)) ∘ TvM Λ⁻¹
      =ᶠ[ae shellMeasure] ((↑↑g) ∘ TvM Λ) ∘ TvM Λ⁻¹ := by
    have hT : (↑↑(lorU1mom Λ⁻¹ hiL hiu hid hit g))
        =ᶠ[ae (Measure.map (TvM Λ⁻¹) shellMeasure)] (↑↑g) ∘ TvM Λ := by
      rw [hMPi.map_eq]
      exact e2
    exact MeasureTheory.ae_of_ae_map hMPi.aemeasurable hT
  have hcomp : (TvM Λ) ∘ (TvM Λ⁻¹) = TvM (Λ * Λ⁻¹) :=
    funext fun p => TvM_comp hLor hu ht00 hiL hiu hit p
  have e4 : ((↑↑g) ∘ TvM Λ) ∘ TvM Λ⁻¹ = (↑↑g) ∘ (TvM Λ ∘ TvM Λ⁻¹) := by
    funext x; simp only [Function.comp_apply]
  have e5 : (↑↑g) ∘ (TvM Λ ∘ TvM Λ⁻¹) = (↑↑g) ∘ TvM (Λ * Λ⁻¹) := by
    rw [hcomp]
  have e6 : (↑↑g) ∘ TvM (Λ * Λ⁻¹) = (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [Matrix.mul_nonsing_inv Λ hu]
  have e7 : (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) = ↑↑g := by
    funext x; simp only [Function.comp_apply, TvM_one]
  have e4e : ((↑↑g) ∘ TvM Λ) ∘ TvM Λ⁻¹ =ᶠ[ae shellMeasure]
      (↑↑g) ∘ (TvM Λ ∘ TvM Λ⁻¹) := Filter.Eventually.of_forall (congrFun e4)
  have e5e : (↑↑g) ∘ (TvM Λ ∘ TvM Λ⁻¹) =ᶠ[ae shellMeasure] (↑↑g) ∘ TvM (Λ * Λ⁻¹) :=
    Filter.Eventually.of_forall (congrFun e5)
  have e6e : (↑↑g) ∘ TvM (Λ * Λ⁻¹) =ᶠ[ae shellMeasure]
      (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) := Filter.Eventually.of_forall (congrFun e6)
  have e7e : (↑↑g) ∘ TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) =ᶠ[ae shellMeasure] ↑↑g :=
    Filter.Eventually.of_forall (congrFun e7)
  rw [Lp.ext_iff]
  exact (e1.trans e3).trans (e4e.trans (e5e.trans (e6e.trans e7e)))

theorem lorU1mom_bijective (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    Function.Bijective ⇑(lorU1mom Λ hLor hu hdet ht00) := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  refine ⟨fun a b hab => ?_, fun y => ⟨lorU1mom Λ⁻¹ hiL hiu hid hit y, ?_⟩⟩
  · have h1 := lorU1mom_inv_left hLor hu hdet ht00 a
    have h2 := lorU1mom_inv_left hLor hu hdet ht00 b
    rw [hab] at h1
    exact h1.symm.trans h2
  · exact lorU1mom_inv_right hLor hu hdet ht00 y

theorem lorU1mom_smul (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (c : ℂ) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1mom Λ hLor hu hdet ht00 (c • g) = c • lorU1mom Λ hLor hu hdet ht00 g := by
  have hMP := tvM_shell_measurePreserving (lorentz_inv_good hLor hu hdet ht00).1
    (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
    (lorentz_inv_good hLor hu hdet ht00).2.2.2
  have e1 : ↑↑(lorU1mom Λ hLor hu hdet ht00 (c • g))
      =ᶠ[ae shellMeasure] (↑↑(c • g)) ∘ TvM Λ⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have e2 : (↑↑(c • g)) ∘ TvM Λ⁻¹ =ᶠ[ae shellMeasure] (c • ↑↑g) ∘ TvM Λ⁻¹ := by
    have hT : (↑↑(c • g)) =ᶠ[ae (Measure.map (TvM Λ⁻¹) shellMeasure)] (c • ↑↑g) := by
      rw [hMP.map_eq]
      exact Lp.coeFn_smul c g
    exact MeasureTheory.ae_of_ae_map hMP.aemeasurable hT
  have e3 : (c • ↑↑g) ∘ TvM Λ⁻¹ = c • ((↑↑g) ∘ TvM Λ⁻¹) := by
    funext x; rfl
  have e4base : ↑↑(lorU1mom Λ hLor hu hdet ht00 g) =ᶠ[ae shellMeasure]
      (↑↑g) ∘ TvM Λ⁻¹ := Lp.coeFn_compMeasurePreserving _ _
  have e4 : c • ((↑↑g) ∘ TvM Λ⁻¹) =ᶠ[ae shellMeasure] c • ↑↑(lorU1mom Λ hLor hu hdet ht00 g) := by
    filter_upwards [e4base] with x hx
    simp only [Pi.smul_apply]
    rw [hx]
  rw [Lp.ext_iff]
  exact (e1.trans e2).trans (Filter.Eventually.of_forall (congrFun e3)) |>.trans e4 |>.trans
    (Lp.coeFn_smul c (lorU1mom Λ hLor hu hdet ht00 g)).symm

/-- The one-particle Lorentz action as a linear isometry equivalence. -/
noncomputable def lorU1momEquiv (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) :
    (Mom3 →₂[shellMeasure] ℂ) ≃ₗᵢ[ℂ] (Mom3 →₂[shellMeasure] ℂ) where
  toFun g := lorU1mom Λ hLor hu hdet ht00 g
  invFun g := lorU1mom Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
    (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
    (lorentz_inv_good hLor hu hdet ht00).2.2.2 g
  left_inv g := lorU1mom_inv_left hLor hu hdet ht00 g
  right_inv g := lorU1mom_inv_right hLor hu hdet ht00 g
  map_add' g g' := map_add (lorU1mom Λ hLor hu hdet ht00) g g'
  map_smul' c g := lorU1mom_smul hLor hu hdet ht00 c g
  norm_map' g := Lp.norm_compMeasurePreserving g
    (tvM_shell_measurePreserving (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2)

theorem lorU1momEquiv_mul (hLm : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta)
    (hum : IsUnit (Λ1 * Λ2).det) (hdm : (Λ1 * Λ2).det = 1) (htm : 0 < (Λ1 * Λ2) 0 0)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det)
    (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det)
    (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0) (g : Mom3 →₂[shellMeasure] ℂ) :
    lorU1momEquiv (Λ1 * Λ2) hLm hum hdm htm g
      = lorU1momEquiv Λ1 hL1 hu1 hd1 ht1 (lorU1momEquiv Λ2 hL2 hu2 hd2 ht2 g) := by
  exact lorU1mom_mul hLm hum hdm htm hL1 hu1 hd1 ht1 hL2 hu2 hd2 ht2 g

end LorInv
end YM
