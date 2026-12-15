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

/-! ### 8n18-T: spacetime translations as phase multiplications

Translation covectors are raw coordinate functions `a : Fin 4 → ℝ` (`a 0` = time
component, `a i.succ` = i-th spatial component).  The one-particle translation
phase is `-⟨p̂(q), a⟩_η` with the on-shell 4-vector `p̂(q) = (ω(q), q)`, so a time
translation acts as `e^{-i t ω(q)}` (Stone derivative `-I • H`) and a spatial
translation as `e^{+i s p_i}` (Stone derivative `+I • P_i`), matching DeepMind's
`hamiltonian_generator` / `momentum_generator` sign conventions. -/

/-- One-particle translation phase `-⟨p̂(q), a⟩_η`. -/
noncomputable def transPhase4 (a : Fin 4 → ℝ) (q : Mom3) : ℝ :=
  -(a 0) * omega1 q + ∑ i : Fin 3, a i.succ * WithLp.ofLp q i

/-- Sector-`n` translation phase: the sum of the one-particle phases. -/
noncomputable def transPhase (a : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) : ℝ :=
  ∑ j : Fin n, transPhase4 a (p j)

theorem transPhase4_add (a b : Fin 4 → ℝ) (q : Mom3) :
    transPhase4 (a + b) q = transPhase4 a q + transPhase4 b q := by
  simp only [transPhase4, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem transPhase4_neg (a : Fin 4 → ℝ) (q : Mom3) :
    transPhase4 (-a) q = -(transPhase4 a q) := by
  simp only [transPhase4, Pi.neg_apply, neg_mul]
  rw [Finset.sum_neg_distrib]
  ring

theorem transPhase_add (a b : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    transPhase (a + b) n p = transPhase a n p + transPhase b n p := by
  simp only [transPhase, transPhase4_add, Finset.sum_add_distrib]

theorem transPhase_neg (a : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    transPhase (-a) n p = -(transPhase a n p) := by
  simp only [transPhase, transPhase4_neg, Finset.sum_neg_distrib]

theorem measurable_transPhase4 (a : Fin 4 → ℝ) :
    Measurable (fun q : Mom3 => transPhase4 a q) := by
  have hproj : ∀ j : Fin 3, Measurable (fun q : Mom3 => (WithLp.ofLp q) j) := fun j =>
    (continuous_apply j).measurable.comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  refine Measurable.add
    (Measurable.mul (Measurable.neg measurable_const) measurable_omega1) ?_
  exact (Finset.stronglyMeasurable_fun_sum _
    (fun j _ => (measurable_const.mul (hproj j)).stronglyMeasurable)).measurable

theorem measurable_transPhase (a : Fin 4 → ℝ) (n : ℕ) :
    Measurable (fun p : Fin n → Mom3 => transPhase a n p) := by
  unfold transPhase
  exact (Finset.stronglyMeasurable_fun_sum _
    (fun j _ => ((measurable_transPhase4 a).comp
      (measurable_pi_apply j)).stronglyMeasurable)).measurable

/-- The translation phase in matrix form: `transPhase4 a q = -(a ⬝ᵥ (eta *ᵥ p̂(q)))`. -/
theorem transPhase4_eq (a : Fin 4 → ℝ) (q : Mom3) :
    transPhase4 a q = -(a ⬝ᵥ (eta *ᵥ shellVec (WithLp.ofLp q))) := by
  have hmv : ∀ k : Fin 4, (eta *ᵥ shellVec (WithLp.ofLp q)) k
      = dd k * shellVec (WithLp.ofLp q) k := by
    intro k
    have heta : eta = Matrix.diagonal dd := rfl
    simp only [heta, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply, if_pos rfl]
    · intro b _ hb
      rw [Matrix.diagonal_apply, if_neg (Ne.symm hb), zero_mul]
    · simp
  have h1 : (a ⬝ᵥ (eta *ᵥ shellVec (WithLp.ofLp q)))
      = a 0 * omega (WithLp.ofLp q) - ∑ i : Fin 3, a i.succ * WithLp.ofLp q i := by
    simp only [dotProduct, hmv]
    rw [Fin.sum_univ_succ]
    simp only [shellVec, Fin.cons_zero, Fin.cons_succ, dd_zero]
    rw [Finset.sum_congr rfl (fun x _ => by rw [dd_succ x])]
    have hsum : ∑ x : Fin 3, a x.succ * (-1 * WithLp.ofLp q x)
        = -∑ x : Fin 3, a x.succ * WithLp.ofLp q x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    ring
  rw [transPhase4, omega1_eq_omega]
  rw [h1]
  ring

/-- Bilinear symmetry of the diagonal Minkowski form. -/
theorem dot_eta_symm (x y : Fin 4 → ℝ) : x ⬝ᵥ (eta *ᵥ y) = y ⬝ᵥ (eta *ᵥ x) := by
  have hmv : ∀ (z : Fin 4 → ℝ) (k : Fin 4), (eta *ᵥ z) k = dd k * z k := by
    intro z k
    have heta : eta = Matrix.diagonal dd := rfl
    simp only [heta, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply, if_pos rfl]
    · intro b _ hb
      rw [Matrix.diagonal_apply, if_neg (Ne.symm hb), zero_mul]
    · simp
  simp only [dotProduct, hmv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Ad-invariance: `Λ` transports the diagonal Minkowski form through itself. -/
theorem bilin_eta_mulVec (hLor : Λᵀ * eta * Λ = eta) (x y : Fin 4 → ℝ) :
    (Λ *ᵥ x) ⬝ᵥ (eta *ᵥ (Λ *ᵥ y)) = x ⬝ᵥ (eta *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hLor, ← Matrix.dotProduct_mulVec]

/-- The dual Lorentz identity `(Λ⁻¹)ᵀ eta = eta Λ`. -/
theorem lorentz_dual_eq (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) : (Λ⁻¹)ᵀ * eta = eta * Λ := by
  have h := (lorentz_inv_good hLor hu hdet ht00).1
  have hΛ : (Λ⁻¹) * Λ = 1 := Matrix.nonsing_inv_mul Λ hu
  calc (Λ⁻¹)ᵀ * eta = (Λ⁻¹)ᵀ * eta * (Λ⁻¹ * Λ) := by rw [hΛ, mul_one]
    _ = ((Λ⁻¹)ᵀ * eta * Λ⁻¹) * Λ := by rw [← mul_assoc]
    _ = eta * Λ := by rw [h]

/-- Multiplication by a measurable unit-modulus function stays in `L²`. -/
private theorem memLp_smul_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℂ) (hum : Measurable u) (hun : ∀ x, ‖u x‖ = 1) (f : α →₂[μ] ℂ) :
    MemLp (fun x => u x * (f : α → ℂ) x) 2 μ := by
  refine ⟨(hum.smul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable, ?_⟩
  have hnorm : ∀ x, ‖u x * (f : α → ℂ) x‖ = ‖(f : α → ℂ) x‖ := fun x => by
    simp only [norm_mul, hun x, one_mul]
  rw [eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hnorm)]
  exact MemLp.eLpNorm_lt_top (MeasureTheory.Lp.memLp f)

/-- Multiplication by a measurable unit-modulus function is an isometric
equivalence on `L²(μ)`. -/
noncomputable def mulUnitL2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : α → ℂ) (hum : Measurable u) (hun : ∀ x, ‖u x‖ = 1) :
    (α →₂[μ] ℂ) ≃ₗᵢ[ℂ] (α →₂[μ] ℂ) where
  toFun f := MemLp.toLp _ (memLp_smul_unit u hum hun f)
  invFun f :=
    MemLp.toLp _ (memLp_smul_unit (fun x => starRingEnd ℂ (u x))
      (Complex.continuous_conj.measurable.comp hum)
      (fun x => by show ‖starRingEnd ℂ (u x)‖ = 1; rw [RCLike.norm_conj, hun x]) f)
  left_inv f := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp (memLp_smul_unit (fun x => starRingEnd ℂ (u x))
      (Complex.continuous_conj.measurable.comp hum)
      (fun x => by show ‖starRingEnd ℂ (u x)‖ = 1; rw [RCLike.norm_conj, hun x])
      (MemLp.toLp _ (memLp_smul_unit u hum hun f)))).trans ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_unit u hum hun f)] with x hx
    simp only [hx]
    rw [← mul_assoc, RCLike.conj_mul, hun x]
    norm_num
  right_inv f := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp (memLp_smul_unit u hum hun
      (MemLp.toLp _ (memLp_smul_unit (fun x => starRingEnd ℂ (u x))
        (Complex.continuous_conj.measurable.comp hum)
        (fun x => by show ‖starRingEnd ℂ (u x)‖ = 1; rw [RCLike.norm_conj, hun x]) f)))).trans ?_
    filter_upwards [MemLp.coeFn_toLp
      (memLp_smul_unit (fun x => starRingEnd ℂ (u x))
        (Complex.continuous_conj.measurable.comp hum)
        (fun x => by show ‖starRingEnd ℂ (u x)‖ = 1; rw [RCLike.norm_conj, hun x]) f)] with x hx
    simp only [hx]
    rw [← mul_assoc, RCLike.mul_conj, hun x]
    norm_num
  map_add' f g := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp (memLp_smul_unit u hum hun (f + g))).trans ?_
    filter_upwards [Lp.coeFn_add f g,
      Lp.coeFn_add (MemLp.toLp (fun x => u x * (f : α → ℂ) x) (memLp_smul_unit u hum hun f))
        (MemLp.toLp (fun x => u x * (g : α → ℂ) x) (memLp_smul_unit u hum hun g)),
      MemLp.coeFn_toLp (memLp_smul_unit u hum hun f),
      MemLp.coeFn_toLp (memLp_smul_unit u hum hun g)] with x hx1 hx2 hx3 hx4
    simp only [hx1, Pi.add_apply, hx2, hx3, hx4, mul_add]
  map_smul' c f := by
    rw [Lp.ext_iff, RingHom.id_apply]
    refine (MemLp.coeFn_toLp (memLp_smul_unit u hum hun (c • f))).trans ?_
    filter_upwards [Lp.coeFn_smul c f,
      Lp.coeFn_smul c (MemLp.toLp (fun x => u x * (f : α → ℂ) x) (memLp_smul_unit u hum hun f)),
      MemLp.coeFn_toLp (memLp_smul_unit u hum hun f)] with x hx1 hx2 hx3
    simp only [Pi.smul_apply, smul_eq_mul, hx1, hx2, hx3]
    ring
  norm_map' f := by
    have hnorm : ∀ x, ‖u x * (f : α → ℂ) x‖ = ‖(f : α → ℂ) x‖ := fun x => by
      simp only [norm_mul, hun x, one_mul]
    show ‖(MemLp.toLp _ (memLp_smul_unit u hum hun f) : α →₂[μ] ℂ)‖ = ‖f‖
    rw [Lp.norm_toLp _ (memLp_smul_unit u hum hun f),
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hnorm),
      ← Lp.norm_toLp (f : α → ℂ) (MeasureTheory.Lp.memLp f),
      Lp.toLp_coeFn f (MeasureTheory.Lp.memLp f)]

/-! ### 8n18-U: the one-particle Poincaré representation

`U(a, Λ) ψ (q) = e^{-i⟨p̂(q), a⟩_η} · ψ(T_{Λ⁻¹} q)` on the mass-shell space
`Mom3 →₂[shellMeasure] ℂ`, where `T_Λ = TvM Λ` is the Lorentz shell map and
`p̂(q) = (ω(q), q)` the on-shell four-vector.  The group law
`U(a₁, Λ₁) U(a₂, Λ₂) = U(a₁ + Λ₁ a₂, Λ₁ Λ₂)` rests on the η-adjoint identity
`transPhase4 b (TvM Λ⁻¹ q) = transPhase4 (Λ *ᵥ b) q`. -/

section TransRep

/-- The one-particle translation character `q ↦ e^{-i⟨p̂(q), a⟩_η}`. -/
noncomputable def transPhaseExp (a : Fin 4 → ℝ) (q : Mom3) : ℂ :=
  Complex.exp (Complex.I * (transPhase4 a q : ℂ))

theorem measurable_transPhaseExp (a : Fin 4 → ℝ) : Measurable (transPhaseExp a) := by
  show Measurable fun q : Mom3 => Complex.exp (Complex.I * (transPhase4 a q : ℂ))
  exact Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_transPhase4 a)))

theorem norm_transPhaseExp (a : Fin 4 → ℝ) (q : Mom3) : ‖transPhaseExp a q‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem transPhaseExp_add (a b : Fin 4 → ℝ) (q : Mom3) :
    transPhaseExp (a + b) q = transPhaseExp a q * transPhaseExp b q := by
  show Complex.exp (Complex.I * ((transPhase4 (a + b) q : ℝ) : ℂ))
      = Complex.exp (Complex.I * (transPhase4 a q : ℂ))
        * Complex.exp (Complex.I * (transPhase4 b q : ℂ))
  rw [transPhase4_add]
  push_cast
  rw [mul_add, Complex.exp_add]

/-- Pointwise-equal multiplier functions give equal `mulUnitL2` applications. -/
theorem mulUnitL2_congr_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v : α → ℂ} (hu : Measurable u) (hun : ∀ x, ‖u x‖ = 1)
    (hv : Measurable v) (hvn : ∀ x, ‖v x‖ = 1) (h : ∀ x, u x = v x)
    (f : α →₂[μ] ℂ) :
    mulUnitL2 μ u hu hun f = mulUnitL2 μ v hv hvn f := by
  refine (MemLp.toLp_eq_toLp_iff (memLp_smul_unit u hu hun f)
    (memLp_smul_unit v hv hvn f)).2 (Filter.Eventually.of_forall fun x => ?_)
  show u x * (f : α → ℂ) x = v x * (f : α → ℂ) x
  rw [h x]

/-- `mulUnitL2` composes by pointwise multiplication of the multipliers. -/
theorem mulUnitL2_mul_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v : α → ℂ} (hu : Measurable u) (hun : ∀ x, ‖u x‖ = 1)
    (hv : Measurable v) (hvn : ∀ x, ‖v x‖ = 1) (f : α →₂[μ] ℂ) :
    mulUnitL2 μ u hu hun (mulUnitL2 μ v hv hvn f)
      = mulUnitL2 μ (fun x => u x * v x) (hu.mul hv)
        (fun x => by rw [norm_mul, hun x, hvn x, one_mul]) f := by
  refine (MemLp.toLp_eq_toLp_iff
    (memLp_smul_unit u hu hun (mulUnitL2 μ v hv hvn f))
    (memLp_smul_unit (fun x => u x * v x) (hu.mul hv)
      (fun x => by rw [norm_mul, hun x, hvn x, one_mul]) f)).2 ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_smul_unit v hv hvn f)] with x hx
  show u x * (MemLp.toLp (fun y => v y * (f : α → ℂ) y)
      (memLp_smul_unit v hv hvn f) : α →₂[μ] ℂ) x = u x * v x * (f : α → ℂ) x
  rw [hx]
  ring

/-- Multiplication by the constant unit `1` is the identity application. -/
theorem mulUnitL2_one_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α →₂[μ] ℂ) :
    mulUnitL2 μ (fun _ => (1 : ℂ)) measurable_const (fun _ => norm_one) f = f := by
  rw [Lp.ext_iff]
  refine (MemLp.coeFn_toLp (memLp_smul_unit (fun _ => (1 : ℂ)) measurable_const
    (fun _ => norm_one) f)).trans (Filter.Eventually.of_forall fun x => ?_)
  show (1 : ℂ) * (f : α → ℂ) x = (f : α → ℂ) x
  rw [one_mul]

/-- Lorentz shell maps compose: `T_{Λ₁} ∘ T_{Λ₂} = T_{Λ₁ Λ₂}`. -/
theorem Tv_mul {Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ}
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (ht2 : 0 < Λ2 0 0)
    (p : Fin 3 → ℝ) : Tv Λ1 (Tv Λ2 p) = Tv (Λ1 * Λ2) p := by
  funext i
  show (Λ1 *ᵥ shellVec (Tv Λ2 p)) i.succ = ((Λ1 * Λ2) *ᵥ shellVec p) i.succ
  rw [← mulVec_shellVec_full hL2 hu2 ht2, Matrix.mulVec_mulVec]

/-- The translation phase transports through the Lorentz shell map:
`⟨p̂(T_{Λ⁻¹} q), b⟩_η = ⟨p̂(q), Λ b⟩_η`. -/
theorem transPhase4_TvM (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (b : Fin 4 → ℝ) (q : Mom3) :
    transPhase4 b (TvM Λ⁻¹ q) = transPhase4 (Λ *ᵥ b) q := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  rw [transPhase4_eq, transPhase4_eq]
  have hshell : shellVec (WithLp.ofLp (TvM Λ⁻¹ q))
      = Λ⁻¹ *ᵥ shellVec (WithLp.ofLp q) :=
    (mulVec_shellVec_full hiL hiu hit (WithLp.ofLp q)).symm
  rw [hshell]
  have hinv : eta * Λ⁻¹ = Λᵀ * eta := by
    have hdual := lorentz_dual_eq hLor hu hdet ht00
    calc eta * Λ⁻¹ = ((Λ⁻¹)ᵀ * eta)ᵀ := by
          rw [Matrix.transpose_mul, eta_transpose, Matrix.transpose_transpose]
      _ = (eta * Λ)ᵀ := by rw [hdual]
      _ = Λᵀ * eta := by rw [Matrix.transpose_mul, eta_transpose]
  rw [Matrix.mulVec_mulVec, hinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- The one-particle Poincaré action `U(a, Λ) ψ = e^{-i⟨p̂, a⟩} (ψ ∘ T_{Λ⁻¹})`. -/
noncomputable def Upm1 (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) :
    (Mom3 →₂[shellMeasure] ℂ) ≃ₗᵢ[ℂ] (Mom3 →₂[shellMeasure] ℂ) :=
  (lorU1momEquiv Λ hLor hu hdet ht00).trans
    (mulUnitL2 shellMeasure (transPhaseExp a) (measurable_transPhaseExp a)
      (norm_transPhaseExp a))

/-- Pointwise form of the one-particle Poincaré action. -/
theorem coeFn_Upm1 (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) (ψ : Mom3 →₂[shellMeasure] ℂ) :
    (Upm1 a Λ hLor hu hdet ht00 ψ : Mom3 → ℂ) =ᶠ[ae shellMeasure]
      fun q => transPhaseExp a q * (ψ : Mom3 → ℂ) (TvM Λ⁻¹ q) := by
  have eLor : ((lorU1momEquiv Λ hLor hu hdet ht00 ψ : Mom3 →₂[shellMeasure] ℂ) : Mom3 → ℂ)
      =ᶠ[ae shellMeasure] (ψ : Mom3 → ℂ) ∘ TvM Λ⁻¹ :=
    Lp.coeFn_compMeasurePreserving _ _
  have eP := MemLp.coeFn_toLp (memLp_smul_unit (transPhaseExp a)
    (measurable_transPhaseExp a) (norm_transPhaseExp a)
    (lorU1momEquiv Λ hLor hu hdet ht00 ψ))
  refine eP.trans ?_
  filter_upwards [eLor] with q hq
  rw [hq]
  rfl

/-- The one-particle Poincaré group law:
`U(a₁, Λ₁) U(a₂, Λ₂) = U(a₁ + Λ₁ a₂, Λ₁ Λ₂)`. -/
theorem Upm1_mul_apply (a1 a2 : Fin 4 → ℝ) (Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0)
    (hLm : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta) (hum : IsUnit (Λ1 * Λ2).det)
    (hdm : (Λ1 * Λ2).det = 1) (htm : 0 < (Λ1 * Λ2) 0 0)
    (ψ : Mom3 →₂[shellMeasure] ℂ) :
    Upm1 a1 Λ1 hL1 hu1 hd1 ht1 (Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ)
      = Upm1 (a1 + Λ1 *ᵥ a2) (Λ1 * Λ2) hLm hum hdm htm ψ := by
  obtain ⟨hL1i, hu1i, hd1i, ht1i⟩ := lorentz_inv_good hL1 hu1 hd1 ht1
  obtain ⟨hL2i, hu2i, hd2i, ht2i⟩ := lorentz_inv_good hL2 hu2 hd2 ht2
  have hMP := tvM_shell_measurePreserving hL1i hu1i hd1i ht1i
  have eIn : (Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ : Mom3 → ℂ) =ᶠ[ae shellMeasure]
      fun q => transPhaseExp a2 q * (ψ : Mom3 → ℂ) (TvM Λ2⁻¹ q) :=
    coeFn_Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ
  have eRHS : (Upm1 (a1 + Λ1 *ᵥ a2) (Λ1 * Λ2) hLm hum hdm htm ψ : Mom3 → ℂ)
      =ᶠ[ae shellMeasure] fun q => transPhaseExp (a1 + Λ1 *ᵥ a2) q
        * (ψ : Mom3 → ℂ) (TvM ((Λ1 * Λ2)⁻¹) q) :=
    coeFn_Upm1 _ _ _ _ _ _ ψ
  have hphase : ∀ q : Mom3, transPhaseExp a1 q * transPhaseExp a2 (TvM Λ1⁻¹ q)
      = transPhaseExp (a1 + Λ1 *ᵥ a2) q := fun q => by
    have hsub : transPhaseExp a2 (TvM Λ1⁻¹ q) = transPhaseExp (Λ1 *ᵥ a2) q := by
      show Complex.exp (Complex.I * ((transPhase4 a2 (TvM Λ1⁻¹ q) : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((transPhase4 (Λ1 *ᵥ a2) q : ℝ) : ℂ))
      rw [transPhase4_TvM hL1 hu1 hd1 ht1 a2 q]
    rw [transPhaseExp_add a1 (Λ1 *ᵥ a2) q, hsub]
  have hcomp : ∀ q : Mom3, TvM Λ2⁻¹ (TvM Λ1⁻¹ q) = TvM ((Λ1 * Λ2)⁻¹) q := fun q => by
    rw [TvM_comp hL2i hu2i ht2i hL1i hu1i ht1i q, matrix_mul_inv hu1 hu2]
  have step1 : (Upm1 a1 Λ1 hL1 hu1 hd1 ht1 (Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ) : Mom3 → ℂ)
      =ᶠ[ae shellMeasure] fun q => transPhaseExp a1 q
        * (transPhaseExp a2 (TvM Λ1⁻¹ q) * (ψ : Mom3 → ℂ) (TvM Λ2⁻¹ (TvM Λ1⁻¹ q))) := by
    refine (coeFn_Upm1 a1 Λ1 hL1 hu1 hd1 ht1 _).trans ?_
    have hSub := MeasureTheory.ae_of_ae_map hMP.aemeasurable (by rw [hMP.map_eq]; exact eIn)
    filter_upwards [hSub] with q hq
    show transPhaseExp a1 q * (↑↑(Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ) : Mom3 → ℂ) (TvM Λ1⁻¹ q)
        = transPhaseExp a1 q
          * (transPhaseExp a2 (TvM Λ1⁻¹ q) * (ψ : Mom3 → ℂ) (TvM Λ2⁻¹ (TvM Λ1⁻¹ q)))
    rw [hq]
  have step2 : (Upm1 a1 Λ1 hL1 hu1 hd1 ht1 (Upm1 a2 Λ2 hL2 hu2 hd2 ht2 ψ) : Mom3 → ℂ)
      =ᶠ[ae shellMeasure] fun q => transPhaseExp (a1 + Λ1 *ᵥ a2) q
        * (ψ : Mom3 → ℂ) (TvM ((Λ1 * Λ2)⁻¹) q) := by
    refine step1.trans (Filter.Eventually.of_forall fun q => ?_)
    show transPhaseExp a1 q
        * (transPhaseExp a2 (TvM Λ1⁻¹ q) * (ψ : Mom3 → ℂ) (TvM Λ2⁻¹ (TvM Λ1⁻¹ q)))
      = transPhaseExp (a1 + Λ1 *ᵥ a2) q * (ψ : Mom3 → ℂ) (TvM ((Λ1 * Λ2)⁻¹) q)
    rw [← mul_assoc, hphase q, hcomp q]
  rw [Lp.ext_iff]
  exact step2.trans eRHS.symm

/-- The identity Poincaré element acts trivially on the one-particle space. -/
theorem Upm1_id_apply (ψ : Mom3 →₂[shellMeasure] ℂ) :
    Upm1 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
      (by rw [Matrix.det_one]; exact isUnit_one) Matrix.det_one (by simp) ψ = ψ := by
  have hchar : ∀ q : Mom3, transPhaseExp 0 q = (1 : ℂ) := by
    intro q
    show Complex.exp (Complex.I * ((transPhase4 0 q : ℝ) : ℂ)) = 1
    have h0 : transPhase4 0 q = 0 := by simp [transPhase4]
    rw [h0]
    simp
  have hTv : TvM (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = id := by
    have hu1 : IsUnit ((1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by
      rw [Matrix.det_one]
      exact isUnit_one
    have hinv := Matrix.nonsing_inv_mul (1 : Matrix (Fin 4) (Fin 4) ℝ) hu1
    rw [Matrix.mul_one] at hinv
    rw [hinv]
    exact funext TvM_one
  rw [Lp.ext_iff]
  refine (coeFn_Upm1 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ _ _ ψ).trans
    (Filter.Eventually.of_forall fun q => ?_)
  show transPhaseExp 0 q * (ψ : Mom3 → ℂ) (TvM (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ q)
      = (ψ : Mom3 → ℂ) q
  rw [hchar q, one_mul, hTv]
  rfl

end TransRep

/-! ### 8n18-S: the Poincaré action on `n`-particle sectors

`U_n(a, Λ) ψ (p₁, …, pₙ) = e^{-i∑_j ⟨p̂(p_j), a⟩_η} ψ(T_{Λ⁻¹} p₁, …, T_{Λ⁻¹} pₙ)`
on `SectorL2 n = (Fin n → Mom3) →₂[sectorMeasure n] ℂ`. -/

section SectorRep

/-- The diagonal Lorentz shell map on `n`-point momentum configurations. -/
noncomputable def Pn (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) :
    (Fin n → Mom3) → (Fin n → Mom3) := fun p j => TvM Λ (p j)

theorem measurable_Pn (Λ : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) : Measurable (Pn Λ n) := by
  rw [measurable_pi_iff]
  intro j
  exact (measurable_TvM Λ).comp (measurable_pi_apply j)

theorem Pn_comp (Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (ht2 : 0 < Λ2 0 0) (n : ℕ) :
    (Pn Λ1 n) ∘ (Pn Λ2 n) = Pn (Λ1 * Λ2) n := by
  funext p j
  show TvM Λ1 (TvM Λ2 (p j)) = TvM (Λ1 * Λ2) (p j)
  exact TvM_comp hL1 hu1 ht1 hL2 hu2 ht2 (p j)

theorem Pn_one (n : ℕ) : Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n = id := by
  funext p j
  show TvM (1 : Matrix (Fin 4) (Fin 4) ℝ) (p j) = p j
  exact TvM_one (p j)

theorem measurePreserving_Pn (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (n : ℕ) :
    MeasurePreserving (Pn Λ n) (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_pi (fun _ => shellMeasure) (fun _ => shellMeasure)
    (fun _ => tvM_shell_measurePreserving hLor hu hdet ht00)

/-- The sector-`n` Lorentz pullback `ψ ↦ ψ ∘ P_{Λ⁻¹}`. -/
noncomputable def lorUsec (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (n : ℕ) : SectorL2 n →+ SectorL2 n :=
  Lp.compMeasurePreserving (Pn Λ⁻¹ n)
    (measurePreserving_Pn (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2 n)

theorem lorUsec_smul (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (n : ℕ) (c : ℂ) (g : SectorL2 n) :
    lorUsec Λ hLor hu hdet ht00 n (c • g) = c • lorUsec Λ hLor hu hdet ht00 n g := by
  have hMP := measurePreserving_Pn (lorentz_inv_good hLor hu hdet ht00).1
    (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
    (lorentz_inv_good hLor hu hdet ht00).2.2.2 n
  have e1 : ↑↑(lorUsec Λ hLor hu hdet ht00 n (c • g))
      =ᶠ[ae (sectorMeasure n)] (↑↑(c • g)) ∘ Pn Λ⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  have e2 : (↑↑(c • g)) ∘ Pn Λ⁻¹ n =ᶠ[ae (sectorMeasure n)] (c • ↑↑g) ∘ Pn Λ⁻¹ n := by
    have hT : (↑↑(c • g)) =ᶠ[ae (Measure.map (Pn Λ⁻¹ n) (sectorMeasure n))] (c • ↑↑g) := by
      rw [hMP.map_eq]
      exact Lp.coeFn_smul c g
    exact MeasureTheory.ae_of_ae_map hMP.aemeasurable hT
  have e3 : (c • ↑↑g) ∘ Pn Λ⁻¹ n = c • ((↑↑g) ∘ Pn Λ⁻¹ n) := by
    funext x; rfl
  have e4base : ↑↑(lorUsec Λ hLor hu hdet ht00 n g) =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn Λ⁻¹ n := Lp.coeFn_compMeasurePreserving _ _
  have e4 : c • ((↑↑g) ∘ Pn Λ⁻¹ n) =ᶠ[ae (sectorMeasure n)]
      c • ↑↑(lorUsec Λ hLor hu hdet ht00 n g) := by
    filter_upwards [e4base] with x hx
    simp only [Pi.smul_apply]
    rw [hx]
  rw [Lp.ext_iff]
  exact (e1.trans e2).trans (Filter.Eventually.of_forall (congrFun e3)) |>.trans e4 |>.trans
    (Lp.coeFn_smul c (lorUsec Λ hLor hu hdet ht00 n g)).symm

theorem lorUsec_inv_left (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (n : ℕ) (g : SectorL2 n) :
    lorUsec Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1 (lorentz_inv_good hLor hu hdet ht00).2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.2 n
      (lorUsec Λ hLor hu hdet ht00 n g) = g := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  have hMP := measurePreserving_Pn hLor hu hdet ht00 n
  have e1 : ↑↑(lorUsec Λ⁻¹ hiL hiu hid hit n (lorUsec Λ hLor hu hdet ht00 n g))
      =ᶠ[ae (sectorMeasure n)] (↑↑(lorUsec Λ hLor hu hdet ht00 n g)) ∘ Pn (Λ⁻¹)⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  rw [matrix_inv_inv hu] at e1
  have e2 : ↑↑(lorUsec Λ hLor hu hdet ht00 n g) =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn Λ⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  have e3 : (↑↑(lorUsec Λ hLor hu hdet ht00 n g)) ∘ Pn Λ n
      =ᶠ[ae (sectorMeasure n)] ((↑↑g) ∘ Pn Λ⁻¹ n) ∘ Pn Λ n := by
    have hT : (↑↑(lorUsec Λ hLor hu hdet ht00 n g))
        =ᶠ[ae (Measure.map (Pn Λ n) (sectorMeasure n))] (↑↑g) ∘ Pn Λ⁻¹ n := by
      rw [hMP.map_eq]
      exact e2
    exact MeasureTheory.ae_of_ae_map hMP.aemeasurable hT
  have hcomp : (Pn Λ⁻¹ n) ∘ (Pn Λ n) = Pn (Λ⁻¹ * Λ) n :=
    Pn_comp Λ⁻¹ Λ hiL hiu hit hLor hu ht00 n
  have e4 : ((↑↑g) ∘ Pn Λ⁻¹ n) ∘ Pn Λ n = (↑↑g) ∘ (Pn Λ⁻¹ n ∘ Pn Λ n) := by
    funext x; simp only [Function.comp_apply]
  have e5 : (↑↑g) ∘ (Pn Λ⁻¹ n ∘ Pn Λ n) = (↑↑g) ∘ Pn (Λ⁻¹ * Λ) n := by
    rw [hcomp]
  have e6 : (↑↑g) ∘ Pn (Λ⁻¹ * Λ) n = (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n := by
    rw [Matrix.nonsing_inv_mul Λ hu]
  have e7 : (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n = ↑↑g := by
    funext x; simp only [Function.comp_apply, Pn_one, id_eq]
  have e4e : ((↑↑g) ∘ Pn Λ⁻¹ n) ∘ Pn Λ n =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ (Pn Λ⁻¹ n ∘ Pn Λ n) := Filter.Eventually.of_forall (congrFun e4)
  have e5e : (↑↑g) ∘ (Pn Λ⁻¹ n ∘ Pn Λ n) =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn (Λ⁻¹ * Λ) n := Filter.Eventually.of_forall (congrFun e5)
  have e6e : (↑↑g) ∘ Pn (Λ⁻¹ * Λ) n =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n := Filter.Eventually.of_forall (congrFun e6)
  have e7e : (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n =ᶠ[ae (sectorMeasure n)] ↑↑g :=
    Filter.Eventually.of_forall (congrFun e7)
  rw [Lp.ext_iff]
  exact (e1.trans e3).trans (e4e.trans (e5e.trans (e6e.trans e7e)))

theorem lorUsec_inv_right (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (n : ℕ) (g : SectorL2 n) :
    lorUsec Λ hLor hu hdet ht00 n
      (lorUsec Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
        (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.2 n g) = g := by
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  have hMPi := measurePreserving_Pn hiL hiu hid hit n
  have e1 : ↑↑(lorUsec Λ hLor hu hdet ht00 n (lorUsec Λ⁻¹ hiL hiu hid hit n g))
      =ᶠ[ae (sectorMeasure n)] (↑↑(lorUsec Λ⁻¹ hiL hiu hid hit n g)) ∘ Pn Λ⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  have e2 : ↑↑(lorUsec Λ⁻¹ hiL hiu hid hit n g)
      =ᶠ[ae (sectorMeasure n)] (↑↑g) ∘ Pn (Λ⁻¹)⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  rw [matrix_inv_inv hu] at e2
  have e3 : (↑↑(lorUsec Λ⁻¹ hiL hiu hid hit n g)) ∘ Pn Λ⁻¹ n
      =ᶠ[ae (sectorMeasure n)] ((↑↑g) ∘ Pn Λ n) ∘ Pn Λ⁻¹ n := by
    have hT : (↑↑(lorUsec Λ⁻¹ hiL hiu hid hit n g))
        =ᶠ[ae (Measure.map (Pn Λ⁻¹ n) (sectorMeasure n))] (↑↑g) ∘ Pn Λ n := by
      rw [hMPi.map_eq]
      exact e2
    exact MeasureTheory.ae_of_ae_map hMPi.aemeasurable hT
  have hcomp : (Pn Λ n) ∘ (Pn Λ⁻¹ n) = Pn (Λ * Λ⁻¹) n :=
    Pn_comp Λ Λ⁻¹ hLor hu ht00 hiL hiu hit n
  have e4 : ((↑↑g) ∘ Pn Λ n) ∘ Pn Λ⁻¹ n = (↑↑g) ∘ (Pn Λ n ∘ Pn Λ⁻¹ n) := by
    funext x; simp only [Function.comp_apply]
  have e5 : (↑↑g) ∘ (Pn Λ n ∘ Pn Λ⁻¹ n) = (↑↑g) ∘ Pn (Λ * Λ⁻¹) n := by
    rw [hcomp]
  have e6 : (↑↑g) ∘ Pn (Λ * Λ⁻¹) n = (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n := by
    rw [Matrix.mul_nonsing_inv Λ hu]
  have e7 : (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n = ↑↑g := by
    funext x; simp only [Function.comp_apply, Pn_one, id_eq]
  have e4e : ((↑↑g) ∘ Pn Λ n) ∘ Pn Λ⁻¹ n =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ (Pn Λ n ∘ Pn Λ⁻¹ n) := Filter.Eventually.of_forall (congrFun e4)
  have e5e : (↑↑g) ∘ (Pn Λ n ∘ Pn Λ⁻¹ n) =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn (Λ * Λ⁻¹) n := Filter.Eventually.of_forall (congrFun e5)
  have e6e : (↑↑g) ∘ Pn (Λ * Λ⁻¹) n =ᶠ[ae (sectorMeasure n)]
      (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n := Filter.Eventually.of_forall (congrFun e6)
  have e7e : (↑↑g) ∘ Pn (1 : Matrix (Fin 4) (Fin 4) ℝ) n =ᶠ[ae (sectorMeasure n)] ↑↑g :=
    Filter.Eventually.of_forall (congrFun e7)
  rw [Lp.ext_iff]
  exact (e1.trans e3).trans (e4e.trans (e5e.trans (e6e.trans e7e)))

/-- The sector-`n` Lorentz action as a linear isometry equivalence. -/
noncomputable def lorUsectorEquiv (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) (n : ℕ) :
    SectorL2 n ≃ₗᵢ[ℂ] SectorL2 n where
  toFun g := lorUsec Λ hLor hu hdet ht00 n g
  invFun g := lorUsec Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
    (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
    (lorentz_inv_good hLor hu hdet ht00).2.2.2 n g
  left_inv g := lorUsec_inv_left hLor hu hdet ht00 n g
  right_inv g := lorUsec_inv_right hLor hu hdet ht00 n g
  map_add' g g' := map_add (lorUsec Λ hLor hu hdet ht00 n) g g'
  map_smul' c g := lorUsec_smul hLor hu hdet ht00 n c g
  norm_map' g := Lp.norm_compMeasurePreserving g
    (measurePreserving_Pn (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2 n)

/-- The sector-`n` translation character `e^{-i∑_j ⟨p̂(p_j), a⟩_η}`. -/
noncomputable def sectorPhaseExp (a : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) : ℂ :=
  Complex.exp (Complex.I * (transPhase a n p : ℂ))

theorem measurable_sectorPhaseExp (a : Fin 4 → ℝ) (n : ℕ) : Measurable (sectorPhaseExp a n) :=
  Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_transPhase a n)))

theorem norm_sectorPhaseExp (a : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    ‖sectorPhaseExp a n p‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem sectorPhaseExp_add (a b : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    sectorPhaseExp (a + b) n p = sectorPhaseExp a n p * sectorPhaseExp b n p := by
  show Complex.exp (Complex.I * ((transPhase (a + b) n p : ℝ) : ℂ))
      = Complex.exp (Complex.I * (transPhase a n p : ℂ))
        * Complex.exp (Complex.I * (transPhase b n p : ℂ))
  rw [transPhase_add]
  push_cast
  rw [mul_add, Complex.exp_add]

/-- The sector-`n` Poincaré action. -/
noncomputable def Usector (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (n : ℕ) : SectorL2 n ≃ₗᵢ[ℂ] SectorL2 n :=
  (lorUsectorEquiv Λ hLor hu hdet ht00 n).trans
    (mulUnitL2 (sectorMeasure n) (sectorPhaseExp a n) (measurable_sectorPhaseExp a n)
      (norm_sectorPhaseExp a n))

theorem coeFn_Usector (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (n : ℕ) (ψ : SectorL2 n) :
    (Usector a Λ hLor hu hdet ht00 n ψ : (Fin n → Mom3) → ℂ) =ᶠ[ae (sectorMeasure n)]
      fun p => sectorPhaseExp a n p * (ψ : (Fin n → Mom3) → ℂ) (Pn Λ⁻¹ n p) := by
  have eLor : ((lorUsectorEquiv Λ hLor hu hdet ht00 n ψ : SectorL2 n) : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)] (ψ : (Fin n → Mom3) → ℂ) ∘ Pn Λ⁻¹ n :=
    Lp.coeFn_compMeasurePreserving _ _
  have eP := MemLp.coeFn_toLp (memLp_smul_unit (sectorPhaseExp a n)
    (measurable_sectorPhaseExp a n) (norm_sectorPhaseExp a n)
    (lorUsectorEquiv Λ hLor hu hdet ht00 n ψ))
  refine eP.trans ?_
  filter_upwards [eLor] with p hp
  rw [hp]
  rfl

theorem transPhase_Pn (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (b : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    transPhase b n (Pn Λ⁻¹ n p) = transPhase (Λ *ᵥ b) n p := by
  unfold transPhase
  exact Finset.sum_congr rfl fun j _ => transPhase4_TvM hLor hu hdet ht00 b (p j)

/-- The sector-`n` Poincaré group law. -/
theorem Usector_mul_apply (a1 a2 : Fin 4 → ℝ) (Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0)
    (hLm : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta) (hum : IsUnit (Λ1 * Λ2).det)
    (hdm : (Λ1 * Λ2).det = 1) (htm : 0 < (Λ1 * Λ2) 0 0) (n : ℕ) (ψ : SectorL2 n) :
    Usector a1 Λ1 hL1 hu1 hd1 ht1 n (Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ)
      = Usector (a1 + Λ1 *ᵥ a2) (Λ1 * Λ2) hLm hum hdm htm n ψ := by
  obtain ⟨hL1i, hu1i, hd1i, ht1i⟩ := lorentz_inv_good hL1 hu1 hd1 ht1
  obtain ⟨hL2i, hu2i, hd2i, ht2i⟩ := lorentz_inv_good hL2 hu2 hd2 ht2
  have hMP := measurePreserving_Pn hL1i hu1i hd1i ht1i n
  have eIn : (Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)]
      fun p => sectorPhaseExp a2 n p * (ψ : (Fin n → Mom3) → ℂ) (Pn Λ2⁻¹ n p) :=
    coeFn_Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ
  have eRHS : (Usector (a1 + Λ1 *ᵥ a2) (Λ1 * Λ2) hLm hum hdm htm n ψ : (Fin n → Mom3) → ℂ)
      =ᶠ[ae (sectorMeasure n)] fun p => sectorPhaseExp (a1 + Λ1 *ᵥ a2) n p
        * (ψ : (Fin n → Mom3) → ℂ) (Pn ((Λ1 * Λ2)⁻¹) n p) :=
    coeFn_Usector _ _ _ _ _ _ n ψ
  have hphase : ∀ p : Fin n → Mom3,
      sectorPhaseExp a1 n p * sectorPhaseExp a2 n (Pn Λ1⁻¹ n p)
        = sectorPhaseExp (a1 + Λ1 *ᵥ a2) n p := fun p => by
    have hsub : sectorPhaseExp a2 n (Pn Λ1⁻¹ n p) = sectorPhaseExp (Λ1 *ᵥ a2) n p := by
      show Complex.exp (Complex.I * ((transPhase a2 n (Pn Λ1⁻¹ n p) : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((transPhase (Λ1 *ᵥ a2) n p : ℝ) : ℂ))
      rw [transPhase_Pn hL1 hu1 hd1 ht1 a2 n p]
    rw [sectorPhaseExp_add a1 (Λ1 *ᵥ a2) n p, hsub]
  have hcomp : ∀ p : Fin n → Mom3,
      (Pn Λ2⁻¹ n) ((Pn Λ1⁻¹ n) p) = Pn ((Λ1 * Λ2)⁻¹) n p := fun p => by
    have h1 := Pn_comp Λ2⁻¹ Λ1⁻¹ hL2i hu2i ht2i hL1i hu1i ht1i n
    rw [← matrix_mul_inv hu1 hu2] at h1
    exact congrFun h1 p
  have step1 : (Usector a1 Λ1 hL1 hu1 hd1 ht1 n (Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ)
      : (Fin n → Mom3) → ℂ) =ᶠ[ae (sectorMeasure n)] fun p => sectorPhaseExp a1 n p
        * (sectorPhaseExp a2 n (Pn Λ1⁻¹ n p)
          * (ψ : (Fin n → Mom3) → ℂ) (Pn Λ2⁻¹ n (Pn Λ1⁻¹ n p))) := by
    refine (coeFn_Usector a1 Λ1 hL1 hu1 hd1 ht1 n _).trans ?_
    have hSub := MeasureTheory.ae_of_ae_map hMP.aemeasurable (by rw [hMP.map_eq]; exact eIn)
    filter_upwards [hSub] with p hp
    show sectorPhaseExp a1 n p
        * (↑↑(Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ) : (Fin n → Mom3) → ℂ) (Pn Λ1⁻¹ n p)
      = sectorPhaseExp a1 n p
        * (sectorPhaseExp a2 n (Pn Λ1⁻¹ n p)
          * (ψ : (Fin n → Mom3) → ℂ) (Pn Λ2⁻¹ n (Pn Λ1⁻¹ n p)))
    rw [hp]
  have step2 : (Usector a1 Λ1 hL1 hu1 hd1 ht1 n (Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ)
      : (Fin n → Mom3) → ℂ) =ᶠ[ae (sectorMeasure n)] fun p =>
        sectorPhaseExp (a1 + Λ1 *ᵥ a2) n p
        * (ψ : (Fin n → Mom3) → ℂ) (Pn ((Λ1 * Λ2)⁻¹) n p) := by
    refine step1.trans (Filter.Eventually.of_forall fun p => ?_)
    show sectorPhaseExp a1 n p
        * (sectorPhaseExp a2 n (Pn Λ1⁻¹ n p)
          * (ψ : (Fin n → Mom3) → ℂ) (Pn Λ2⁻¹ n (Pn Λ1⁻¹ n p)))
      = sectorPhaseExp (a1 + Λ1 *ᵥ a2) n p
        * (ψ : (Fin n → Mom3) → ℂ) (Pn ((Λ1 * Λ2)⁻¹) n p)
    rw [← mul_assoc, hphase p, hcomp p]
  rw [Lp.ext_iff]
  exact step2.trans eRHS.symm

/-- The identity Poincaré element acts trivially on each sector. -/
theorem Usector_id_apply (n : ℕ) (ψ : SectorL2 n) :
    Usector 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
      (by rw [Matrix.det_one]; exact isUnit_one) Matrix.det_one (by simp) n ψ = ψ := by
  have hchar : ∀ p : Fin n → Mom3, sectorPhaseExp 0 n p = (1 : ℂ) := by
    intro p
    show Complex.exp (Complex.I * ((transPhase 0 n p : ℝ) : ℂ)) = 1
    have h0 : transPhase 0 n p = 0 := by
      simp [transPhase, transPhase4]
    rw [h0]
    simp
  have hTv : Pn (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ n = id := by
    have hu1 : IsUnit ((1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by
      rw [Matrix.det_one]
      exact isUnit_one
    have hinv := Matrix.nonsing_inv_mul (1 : Matrix (Fin 4) (Fin 4) ℝ) hu1
    rw [Matrix.mul_one] at hinv
    rw [hinv]
    exact Pn_one n
  rw [Lp.ext_iff]
  refine (coeFn_Usector 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ _ _ n ψ).trans
    (Filter.Eventually.of_forall fun p => ?_)
  show sectorPhaseExp 0 n p
      * (ψ : (Fin n → Mom3) → ℂ) (Pn (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ n p)
    = (ψ : (Fin n → Mom3) → ℂ) p
  rw [hchar p, one_mul, hTv]
  rfl

end SectorRep

/-! ### 8n18-F: the Fock-space Poincaré representation

`U(a, Λ)` acts sector-wise by `Usector`, preserving the ℓ²-norm. -/

section FockRep

theorem sectorPhaseExp_Pn (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (b : Fin 4 → ℝ) (n : ℕ) (p : Fin n → Mom3) :
    sectorPhaseExp b n (Pn Λ⁻¹ n p) = sectorPhaseExp (Λ *ᵥ b) n p := by
  show Complex.exp (Complex.I * ((transPhase b n (Pn Λ⁻¹ n p) : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((transPhase (Λ *ᵥ b) n p : ℝ) : ℂ))
  rw [transPhase_Pn hLor hu hdet ht00 b n p]

theorem Usector_vacuumSector (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    Usector a Λ hLor hu hdet ht00 0 vacuumSector = vacuumSector := by
  rw [Lp.ext_iff]
  refine (coeFn_Usector a Λ hLor hu hdet ht00 0 vacuumSector).trans
    (Filter.Eventually.of_forall fun p => ?_)
  show sectorPhaseExp a 0 p * (vacuumSector : (Fin 0 → Mom3) → ℂ) (Pn Λ⁻¹ 0 p)
      = (vacuumSector : (Fin 0 → Mom3) → ℂ) p
  rw [show Pn Λ⁻¹ 0 p = p from Subsingleton.elim _ _]
  show sectorPhaseExp a 0 p * (vacuumSector : (Fin 0 → Mom3) → ℂ) p
      = (vacuumSector : (Fin 0 → Mom3) → ℂ) p
  rw [show sectorPhaseExp a 0 p = 1 from ?_, one_mul]
  show Complex.exp (Complex.I * ((transPhase a 0 p : ℝ) : ℂ)) = 1
  have h0 : transPhase a 0 p = 0 := rfl
  rw [h0]
  simp

theorem Usector_congr (a1 a2 : Fin 4 → ℝ) (Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0)
    (ha : a1 = a2) (hΛ : Λ1 = Λ2) (n : ℕ) (ψ : SectorL2 n) :
    Usector a1 Λ1 hL1 hu1 hd1 ht1 n ψ = Usector a2 Λ2 hL2 hu2 hd2 ht2 n ψ := by
  subst ha
  subst hΛ
  rfl

/-- `U(a, Λ)` inverts `U(-(Λ⁻¹ a), Λ⁻¹)` on each sector. -/
theorem Usector_mul_inv_apply (a a' : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (ha' : a' = -(Λ⁻¹ *ᵥ a)) (n : ℕ) (ψ : SectorL2 n) :
    Usector a Λ hLor hu hdet ht00 n
      (Usector a' Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
        (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.2 n ψ) = ψ := by
  subst ha'
  obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
  rw [Lp.ext_iff]
  refine (coeFn_Usector a Λ hLor hu hdet ht00 n _).trans ?_
  have hMP := measurePreserving_Pn hiL hiu hid hit n
  have eIn := coeFn_Usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ hiL hiu hid hit n ψ
  have eT := MeasureTheory.ae_of_ae_map hMP.aemeasurable (by rw [hMP.map_eq]; exact eIn)
  filter_upwards [eT] with p hp
  show sectorPhaseExp a n p
      * (((Usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ hiL hiu hid hit n ψ) : (Fin n → Mom3) → ℂ) (Pn Λ⁻¹ n p))
    = (ψ : (Fin n → Mom3) → ℂ) p
  rw [hp]
  show sectorPhaseExp a n p
      * (sectorPhaseExp (-(Λ⁻¹ *ᵥ a)) n (Pn Λ⁻¹ n p)
        * (ψ : (Fin n → Mom3) → ℂ) (Pn ((Λ⁻¹)⁻¹) n (Pn Λ⁻¹ n p)))
    = (ψ : (Fin n → Mom3) → ℂ) p
  have hphase : sectorPhaseExp a n p * sectorPhaseExp (-(Λ⁻¹ *ᵥ a)) n (Pn Λ⁻¹ n p) = 1 := by
    rw [sectorPhaseExp_Pn hLor hu hdet ht00 (-(Λ⁻¹ *ᵥ a)) n p,
      ← sectorPhaseExp_add a (Λ *ᵥ (-(Λ⁻¹ *ᵥ a))) n p]
    have hv : Λ *ᵥ (Λ⁻¹ *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hu, Matrix.one_mulVec]
    rw [show a + Λ *ᵥ (-(Λ⁻¹ *ᵥ a)) = (0 : Fin 4 → ℝ) from by
      rw [Matrix.mulVec_neg, hv, add_neg_cancel]]
    show Complex.exp (Complex.I * ((transPhase 0 n p : ℝ) : ℂ)) = 1
    have h0 : transPhase 0 n p = 0 := by
      simp [transPhase, transPhase4]
    rw [h0]
    simp
  have hcomp : Pn ((Λ⁻¹)⁻¹) n (Pn Λ⁻¹ n p) = p := by
    obtain ⟨hjL, hju, -, hjt⟩ := lorentz_inv_good hiL hiu hid hit
    have h1 := Pn_comp ((Λ⁻¹)⁻¹) (Λ⁻¹) hjL hju hjt hiL hiu hit n
    rw [← matrix_mul_inv hu hiu] at h1
    rw [show (Λ * Λ⁻¹)⁻¹ = (1 : Matrix (Fin 4) (Fin 4) ℝ) from by
      rw [Matrix.mul_nonsing_inv Λ hu]; simp] at h1
    exact congrFun (h1.trans (Pn_one n)) p
  rw [← mul_assoc, hphase, one_mul, hcomp]

/-- ℓ²-boundedness of the sector-wise transformed sequence. -/
theorem memℓp_usector (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (u : YMHilb) : Memℓp (fun n => Usector a Λ hLor hu hdet ht00 n (u n)) 2 :=
  memℓp_gen (((lp.memℓp u).summable (by simp)).congr fun n => by
    rw [SemilinearIsometryEquivClass.norm_map (Usector a Λ hLor hu hdet ht00 n) (u n)])

/-- The Fock-space Poincaré action. -/
noncomputable def Ufock (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    YMHilb ≃ₗᵢ[ℂ] YMHilb where
  toFun u := ⟨fun n => Usector a Λ hLor hu hdet ht00 n (u n),
    memℓp_usector a Λ hLor hu hdet ht00 u⟩
  invFun u := ⟨fun n => Usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2 n (u n),
    memℓp_usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
      (lorentz_inv_good hLor hu hdet ht00).2.2.2 u⟩
  left_inv u := by
    refine lp.ext (funext fun n => ?_)
    obtain ⟨hiL, hiu, hid, hit⟩ := lorentz_inv_good hLor hu hdet ht00
    obtain ⟨hjL, hju, hjd, hjt⟩ := lorentz_inv_good hiL hiu hid hit
    have hA : a = -((Λ⁻¹)⁻¹ *ᵥ (-(Λ⁻¹ *ᵥ a))) := by
      rw [matrix_inv_inv hu]
      have hv : Λ *ᵥ (Λ⁻¹ *ᵥ a) = a := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hu, Matrix.one_mulVec]
      rw [Matrix.mulVec_neg, hv, neg_neg]
    show Usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
        (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.2 n
        (Usector a Λ hLor hu hdet ht00 n (u n)) = u n
    rw [← Usector_congr a a ((Λ⁻¹)⁻¹) Λ hjL hju hjd hjt hLor hu hdet ht00 rfl
      (matrix_inv_inv hu) n (u n)]
    exact Usector_mul_inv_apply (-(Λ⁻¹ *ᵥ a)) a Λ⁻¹ hiL hiu hid hit hA n (u n)
  right_inv u := by
    refine lp.ext (funext fun n => ?_)
    show Usector a Λ hLor hu hdet ht00 n
        (Usector (-(Λ⁻¹ *ᵥ a)) Λ⁻¹ (lorentz_inv_good hLor hu hdet ht00).1
          (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.1
          (lorentz_inv_good hLor hu hdet ht00).2.2.2 n (u n)) = u n
    exact Usector_mul_inv_apply a (-(Λ⁻¹ *ᵥ a)) Λ hLor hu hdet ht00 rfl n (u n)
  map_add' u v := by
    refine lp.ext (funext fun n => ?_)
    show Usector a Λ hLor hu hdet ht00 n (u n + v n)
        = Usector a Λ hLor hu hdet ht00 n (u n)
          + Usector a Λ hLor hu hdet ht00 n (v n)
    rw [map_add]
  map_smul' c u := by
    refine lp.ext (funext fun n => ?_)
    show Usector a Λ hLor hu hdet ht00 n (c • u n)
        = (RingHom.id ℂ) c • Usector a Λ hLor hu hdet ht00 n (u n)
    rw [map_smul, RingHom.id_apply]
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
    congr 1
    refine tsum_congr fun n => ?_
    show ‖Usector a Λ hLor hu hdet ht00 n (u n)‖ ^ ENNReal.toReal 2
        = ‖u n‖ ^ ENNReal.toReal 2
    rw [SemilinearIsometryEquivClass.norm_map (Usector a Λ hLor hu hdet ht00 n) (u n)]

/-- Fock-space group law. -/
theorem Ufock_mul (a1 a2 : Fin 4 → ℝ) (Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ)
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (hd1 : Λ1.det = 1) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (hd2 : Λ2.det = 1) (ht2 : 0 < Λ2 0 0)
    (hLm : (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta) (hum : IsUnit (Λ1 * Λ2).det)
    (hdm : (Λ1 * Λ2).det = 1) (htm : 0 < (Λ1 * Λ2) 0 0) (u : YMHilb) :
    Ufock a1 Λ1 hL1 hu1 hd1 ht1 (Ufock a2 Λ2 hL2 hu2 hd2 ht2 u)
      = Ufock (a1 + Λ1 *ᵥ a2) (Λ1 * Λ2) hLm hum hdm htm u := by
  refine lp.ext (funext fun n => ?_)
  exact Usector_mul_apply a1 a2 Λ1 Λ2 hL1 hu1 hd1 ht1 hL2 hu2 hd2 ht2 hLm hum hdm htm n _

theorem Ufock_id (u : YMHilb) :
    Ufock 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
      (by rw [Matrix.det_one]; exact isUnit_one) Matrix.det_one (by simp) u = u := by
  refine lp.ext (funext fun n => ?_)
  exact Usector_id_apply n _

theorem Ufock_vacuum (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) :
    Ufock a Λ hLor hu hdet ht00 vacuumF = vacuumF := by
  refine lp.ext (funext fun n => ?_)
  by_cases h : n = 0
  · subst h
    show Usector a Λ hLor hu hdet ht00 0 vacuumSector = vacuumSector
    exact Usector_vacuumSector a Λ hLor hu hdet ht00
  · show Usector a Λ hLor hu hdet ht00 n (vacuumF n) = vacuumF n
    rw [show vacuumF n = 0 from sectorVec_of_ne h vacuumSector]
    exact map_zero _

end FockRep

/-! ### 8n18-G: energy and momentum generators on the Fock space

The generator domain is the space of Fock vectors dominated by every power of
the sector energy weight `hamWeight n p = ∑_j omega1 (p j)`.  The Hamiltonian
multiplies sector `n` by that weight, the momentum generators multiply by
`∑_j p_{j,i}`; both are dominated by the weight, so all products stay in the
domain, the operators commute, are symmetric, annihilate the vacuum, and
satisfy the Stone laws with the Fock Poincaré action. -/

section Generators

/-- Sector-`n` energy weight: sum of one-particle energies. -/
noncomputable def hamWeight (n : ℕ) : (Fin n → Mom3) → ℝ :=
  fun p => ∑ j : Fin n, omega1 (p j)

/-- Sector-`n` momentum-`i` weight. -/
noncomputable def momWeight (n : ℕ) (i : Fin 3) : (Fin n → Mom3) → ℝ :=
  fun p => ∑ j : Fin n, WithLp.ofLp (p j) i

theorem measurable_coord (i : Fin 3) :
    Measurable fun q : Mom3 => WithLp.ofLp q i :=
  (continuous_apply i).measurable.comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))

theorem norm_le_omega1 (q : Mom3) : ‖q‖ ≤ omega1 q := by
  rw [omega1]
  exact (Real.le_sqrt (by norm_num) (by linarith [sq_nonneg ‖q‖])).2 (by linarith)

theorem hamWeight_nonneg (n : ℕ) (p : Fin n → Mom3) : 0 ≤ hamWeight n p :=
  Finset.sum_nonneg fun j _ => omega1_nonneg _

theorem abs_coord_le_omega1 (q : Mom3) (i : Fin 3) :
    |WithLp.ofLp q i| ≤ omega1 q := by
  simpa using (PiLp.norm_apply_le q i).trans (norm_le_omega1 q)

set_option maxHeartbeats 1000000 in
theorem measurable_hamWeight (n : ℕ) : Measurable (hamWeight n) :=
  (continuous_finset_sum Finset.univ fun j _ =>
    continuous_omega1.comp (continuous_apply j)).measurable

set_option maxHeartbeats 1000000 in
theorem measurable_momWeight (n : ℕ) (i : Fin 3) : Measurable (momWeight n i) :=
  (continuous_finset_sum Finset.univ fun j _ =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))).comp
      (continuous_apply j)).measurable

theorem abs_momWeight_le (n : ℕ) (i : Fin 3) (p : Fin n → Mom3) :
    |momWeight n i p| ≤ hamWeight n p := by
  have h1 : |momWeight n i p| ≤ ∑ j : Fin n, |WithLp.ofLp (p j) i| := by
    rw [momWeight]
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans h1 ?_
  exact Finset.sum_le_sum fun j _ => abs_coord_le_omega1 _ _

theorem measurable_hamWeight_cpow (n k : ℕ) :
    Measurable fun p => ((hamWeight n p) ^ k : ℂ) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_hamWeight n)).pow_const k

/-- The generator-domain condition: every power of the sector energy weight
applied to the vector is square-summable across sectors. -/
def genDomProp (u : YMHilb) : Prop :=
  ∀ k : ℕ, (∀ n : ℕ, eLpNorm
      (fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p) 2
      (sectorMeasure n) ≠ ⊤) ∧
    Summable fun n : ℕ =>
      (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p) 2
        (sectorMeasure n)).toReal ^ 2

theorem genDomProp_zero : genDomProp 0 := by
  intro k
  have hzc : ∀ n : ℕ, ((0 : YMHilb) n : SectorL2 n) = (0 : Lp ℂ 2 (sectorMeasure n)) :=
    fun n => rfl
  refine ⟨fun n => ?_, ?_⟩
  · have h0 : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        ((0 : YMHilb) n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n) = 0 := by
      refine Eq.trans (eLpNorm_congr_ae ?_) eLpNorm_zero'
      rw [hzc n]
      filter_upwards [Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with p hp
      exact Eq.trans (congrArg (fun g : ℂ => ((hamWeight n p) ^ k : ℂ) * g) hp) (mul_zero ((hamWeight n p) ^ k : ℂ))
    rw [h0]
    exact ENNReal.zero_ne_top
  · have h : ∀ n : ℕ, (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        ((0 : YMHilb) n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2 = 0 := by
      intro n
      have h0 : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        ((0 : YMHilb) n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n) = 0 := by
        refine Eq.trans (eLpNorm_congr_ae ?_) eLpNorm_zero'
        rw [hzc n]
        filter_upwards [Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with p hp
        exact Eq.trans (congrArg (fun g : ℂ => ((hamWeight n p) ^ k : ℂ) * g) hp) (mul_zero ((hamWeight n p) ^ k : ℂ))
      rw [h0, ENNReal.toReal_zero, zero_pow two_ne_zero]
    rw [funext h]
    exact summable_zero

theorem genDomProp_add (u v : YMHilb) (hu : genDomProp u) (hv : genDomProp v) :
    genDomProp (u + v) := by
  intro k
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p) (sectorMeasure n) :=
    fun n => (measurable_hamWeight_cpow n k).aestronglyMeasurable.mul
      (MeasureTheory.Lp.memLp (u n)).aestronglyMeasurable
  have hmeas' : ∀ n : ℕ, AEStronglyMeasurable
      (fun p => ((hamWeight n p) ^ k : ℂ) * (v n : (Fin n → Mom3) → ℂ) p) (sectorMeasure n) :=
    fun n => (measurable_hamWeight_cpow n k).aestronglyMeasurable.mul
      (MeasureTheory.Lp.memLp (v n)).aestronglyMeasurable
  have hcongr : ∀ n : ℕ, eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
      = eLpNorm ((fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p)
          + fun p => ((hamWeight n p) ^ k : ℂ) * (v n : (Fin n → Mom3) → ℂ) p)
        2 (sectorMeasure n) := by
    intro n
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (u n) (v n)] with p hp
    simp only [hilb_add_apply, hp, Pi.add_apply, mul_add]
  have hle : ∀ n : ℕ, eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
      ≤ eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p)
        2 (sectorMeasure n)
        + eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) * (v n : (Fin n → Mom3) → ℂ) p)
        2 (sectorMeasure n) := by
    intro n
    rw [hcongr n]
    exact eLpNorm_add_le (hmeas n) (hmeas' n) (by norm_num)
  refine ⟨fun n => ?_, ?_⟩
  · refine lt_top_iff_ne_top.mp ?_
    refine lt_of_le_of_lt (hle n) ?_
    exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨(hu k).1 n, (hv k).1 n⟩)
  · have hnetop : ∀ n : ℕ, eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) ≠ ⊤ :=
      fun n => lt_top_iff_ne_top.mp (lt_of_le_of_lt (hle n)
        (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨(hu k).1 n, (hv k).1 n⟩)))
    have hsumne : ∀ n : ℕ, eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)
        + eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) * (v n : (Fin n → Mom3) → ℂ) p)
        2 (sectorMeasure n) ≠ ⊤ :=
      fun n => ENNReal.add_ne_top.mpr ⟨(hu k).1 n, (hv k).1 n⟩
    have htr : ∀ n : ℕ, (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal
        ≤ (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal
          + (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal := by
      intro n
      rw [← ENNReal.toReal_add ((hu k).1 n) ((hv k).1 n)]
      exact (ENNReal.toReal_le_toReal (hnetop n) (hsumne n)).mpr (hle n)
    have hsq : ∀ n : ℕ, (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal ^ 2
        ≤ (2 : ℝ) * ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2
          + (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2) := by
      intro n
      have h1 := htr n
      have hprod : (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u + v) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal ^ 2
          ≤ ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal
          + (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_self_le_mul_self ENNReal.toReal_nonneg h1
      have hexp : ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal
          + (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal) ^ 2
          ≤ (2 : ℝ) * ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2
          + (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2) := by
        rw [pow_two, pow_two, pow_two]
        nlinarith [sq_nonneg ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal
          - (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (v n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal)]
      exact le_trans hprod hexp
    refine Summable.of_nonneg_of_le (fun n => by positivity) hsq
      (Summable.mul_left (2 : ℝ) (Summable.add (hu k).2 (hv k).2))

theorem genDomProp_smul (c : ℂ) (u : YMHilb) (hu : genDomProp u) :
    genDomProp (c • u) := by
  intro k
  have hae : ∀ n : ℕ, ∀ᵐ p ∂(sectorMeasure n),
      ((hamWeight n p) ^ k : ℂ) * (((c • u) n : (Fin n → Mom3) → ℂ) p)
        = c * (((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p) := by
    intro n
    filter_upwards [Lp.coeFn_smul c (u n)] with p hp
    rw [hilb_smul_apply, hp, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hpi : ∀ n : ℕ, (fun p => c * (((hamWeight n p) ^ k : ℂ) *
      (u n : (Fin n → Mom3) → ℂ) p))
      = c • (fun p => ((hamWeight n p) ^ k : ℂ) * (u n : (Fin n → Mom3) → ℂ) p) := by
    intro n
    funext p
    simp
  have hcongr : ∀ n : ℕ, eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((c • u) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
      = ‖c‖ₑ * eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n) := by
    intro n
    rw [eLpNorm_congr_ae (hae n), hpi n, eLpNorm_const_smul]
  refine ⟨fun n => ?_, ?_⟩
  · rw [hcongr n]
    exact lt_top_iff_ne_top.mp (ENNReal.mul_lt_top enorm_lt_top
      (lt_top_iff_ne_top.mpr ((hu k).1 n)))
  · have hle : ∀ n : ℕ, (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((c • u) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal ^ 2
        ≤ ‖c‖ ^ 2 * ((eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n)).toReal ^ 2) := by
      intro n
      rw [hcongr n, ENNReal.toReal_mul, mul_pow]
      have h2 : ‖c‖ₑ.toReal ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_self_le_mul_self ENNReal.toReal_nonneg (le_of_eq rfl)
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg ENNReal.toReal_nonneg 2)
    exact Summable.of_nonneg_of_le (fun n => by positivity) hle
      (Summable.mul_left (‖c‖ ^ 2 : ℝ) ((hu k).2))

noncomputable def genDomain : Submodule ℂ YMHilb where
  carrier := {u | genDomProp u}
  add_mem' := fun ha hb => genDomProp_add _ _ ha hb
  zero_mem' := genDomProp_zero
  smul_mem' := fun c x hx => genDomProp_smul c x hx

theorem memLp_mulWeight (M : ∀ n : ℕ, (Fin n → Mom3) → ℝ)
    (hm : ∀ n, Measurable (M n)) (hd : ∀ (n : ℕ) (p : Fin n → Mom3), |M n p| ≤ hamWeight n p)
    (u : YMHilb) (hu : genDomProp u) (n : ℕ) :
    MemLp (fun p => ((M n p : ℂ)) * (u n : (Fin n → Mom3) → ℂ) p) 2 (sectorMeasure n) :=
  ⟨(Complex.continuous_ofReal.measurable.comp (hm n)).aestronglyMeasurable.mul
      (MeasureTheory.Lp.memLp (u n)).aestronglyMeasurable, by
    refine lt_of_le_of_lt (eLpNorm_mono_ae ?_) (lt_top_iff_ne_top.mpr ((hu 1).1 n))
    exact Filter.Eventually.of_forall fun p => by
      have hnorm : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => RCLike.norm_ofReal r
      rw [norm_mul, norm_mul, pow_one, hnorm, hnorm,
        abs_of_nonneg (hamWeight_nonneg n p)]
      exact mul_le_mul_of_nonneg_right (hd n p) (norm_nonneg _)⟩

theorem hamiltonian_symm_aux (M : ∀ n : ℕ, (Fin n → Mom3) → ℝ)
    (hm : ∀ n, Measurable (M n)) (hd : ∀ (n : ℕ) (p : Fin n → Mom3), |M n p| ≤ hamWeight n p)
    (u v : YMHilb) (hu : genDomProp u) (hv : genDomProp v) (n : ℕ) :
    inner ℂ (MemLp.toLp (fun p => ((M n p : ℂ)) * (u n : (Fin n → Mom3) → ℂ) p)
        (memLp_mulWeight M hm hd u hu n) : SectorL2 n)
      (v n)
      = inner ℂ (u n)
        (MemLp.toLp (fun p => ((M n p : ℂ)) * (v n : (Fin n → Mom3) → ℂ) p)
          (memLp_mulWeight M hm hd v hv n) : SectorL2 n) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_mulWeight M hm hd u hu n),
    MemLp.coeFn_toLp (memLp_mulWeight M hm hd v hv n)] with p h1 h2
  rw [h1, h2, RCLike.inner_apply', RCLike.inner_apply', map_mul (starRingEnd ℂ),
    Complex.conj_ofReal]
  ring

end Generators

/-! ### Completeness and separability of the Fock Hilbert space -/

section YMHilbTop

instance instNonemptySectorL2 (n : ℕ) : Nonempty (SectorL2 n) := ⟨0⟩

/-- Each sector is separable: the sector measure is countably generated and s-finite, hence
separable, so each `L²` sector is second-countable, hence separable. -/
instance instSeparableSectorL2 (n : ℕ) : TopologicalSpace.SeparableSpace (SectorL2 n) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by
    show ((2 : NNReal) : ℝ≥0∞) ≠ ∞
    exact ENNReal.coe_ne_top⟩
  haveI : MeasureTheory.IsSeparable (sectorMeasure n) := inferInstance
  infer_instance

/-- A countable dense sequence in each sector. -/
noncomputable def ymSectorSeq (n : ℕ) : ℕ → SectorL2 n :=
  TopologicalSpace.denseSeq (α := SectorL2 n)

theorem ymSectorSeq_dense (n : ℕ) : DenseRange (ymSectorSeq n) :=
  TopologicalSpace.denseRange_denseSeq (α := SectorL2 n)

instance instCountableYmDenseIndex : Countable (Σ s : Finset ℕ, {i // i ∈ s} → ℕ) :=
  inferInstance

/-- The squared-norm series of `x` over sectors. -/
noncomputable def ymSqSeries (x : YMHilb) : ℕ → ℝ≥0∞ :=
  fun i => ENNReal.ofReal (‖x i‖ ^ 2)

/-- The squared norm of the finitely supported family, in `ℝ`, as an auxiliary for the
`Memℓp` bound. -/
noncomputable def ymDenseNormSq (U : (n : ℕ) → ℕ → SectorL2 n)
    (p : Σ s : Finset ℕ, {i // i ∈ s} → ℕ) (i : ℕ) : ℝ :=
  ‖(fun j => if h : j ∈ p.1 then U j (p.2 ⟨j, h⟩) else (0 : SectorL2 j)) i‖ ^ (2 : ℝ)

/-- The finitely supported combination of sector-dense values: on the finite set `p.1` of
sectors it takes the `p.2`-selected dense values, off it it vanishes. -/
noncomputable def ymDenseVec (U : (n : ℕ) → ℕ → SectorL2 n)
    (p : Σ s : Finset ℕ, {i // i ∈ s} → ℕ) : YMHilb :=
  ⟨fun i => if h : i ∈ p.1 then U i (p.2 ⟨i, h⟩) else 0, by
    refine memℓp_gen' (C := ∑ i ∈ p.1, ymDenseNormSq U p i) ?_
    rw [show ((2 : ℝ≥0∞)).toReal = (2 : ℝ) from by simp]
    intro t
    have h1 : ∑ i ∈ t, ymDenseNormSq U p i
        = ∑ i ∈ t, (if i ∈ p.1 then ymDenseNormSq U p i else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hip : i ∈ p.1 <;> simp [hip, ymDenseNormSq]
    have h2 : ∑ i ∈ t, (if i ∈ p.1 then ymDenseNormSq U p i else 0)
        = ∑ i ∈ t.filter (· ∈ p.1), ymDenseNormSq U p i :=
      (Finset.sum_filter (· ∈ p.1) (ymDenseNormSq U p)).symm
    calc ∑ i ∈ t,
          ‖(fun j => if h : j ∈ p.1 then U j (p.2 ⟨j, h⟩) else (0 : SectorL2 j)) i‖ ^ (2 : ℝ)
        = ∑ i ∈ t, ymDenseNormSq U p i := Finset.sum_congr rfl fun i _ => rfl
      _ ≤ ∑ i ∈ p.1, ymDenseNormSq U p i := by
          rw [h1, h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i _ _ => Real.rpow_nonneg
              (norm_nonneg ((fun j => if h : j ∈ p.1 then U j (p.2 ⟨j, h⟩) else (0 : SectorL2 j)) i))
              (2 : ℝ))⟩

theorem ymDenseVec_apply (U : (n : ℕ) → ℕ → SectorL2 n)
    (p : Σ s : Finset ℕ, {i // i ∈ s} → ℕ) (i : ℕ) :
    (ymDenseVec U p) i = if h : i ∈ p.1 then U i (p.2 ⟨i, h⟩) else 0 := rfl

/-- The sector-truncation family is dense in `YMHilb`. -/
theorem ymDenseVec_dense (U : (n : ℕ) → ℕ → SectorL2 n) (hU : ∀ n, DenseRange (U n)) :
    DenseRange (ymDenseVec U) := by
  rw [Metric.denseRange_iff]
  intro x r hr
  have hr8 : (0 : ℝ) < r ^ 2 / 8 := by positivity
  have h2 : ((2 : ℝ≥0∞)).toReal = 2 := by simp
  have hx : Summable fun i : ℕ => ‖x i‖ ^ 2 := by
    have h := (lp.memℓp x).summable (by rw [h2]; norm_num)
    simpa only [h2, Real.rpow_two] using h
  have hA_fin : ∑' i : ℕ, ymSqSeries x i ≠ ⊤ := by
    have h : ∑' i : ℕ, ymSqSeries x i = ENNReal.ofReal (∑' i : ℕ, ‖x i‖ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hx).symm
    rw [h]
    exact ENNReal.ofReal_ne_top
  have hT := ENNReal.tendsto_tsum_compl_atTop_zero (f := ymSqSeries x) hA_fin
  have hp8 : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ 2 / 8) := ENNReal.ofReal_pos.mpr hr8
  have hmemN : {t : ℝ≥0∞ | t < ENNReal.ofReal (r ^ 2 / 8)} ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds hp8
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hT.eventually hmemN)
  have hsub : N ⊆ Finset.range (N.sup id + 1) := fun i hi =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (by omega))
  set k : ℕ := N.sup id + 1 with hk
  have htail : (∑' b : {x // x ∉ Finset.range k}, ymSqSeries x b)
      < ENNReal.ofReal (r ^ 2 / 8) :=
    hN (Finset.range k) hsub
  set δ : ℝ := r / Real.sqrt (8 * (k : ℝ) + 8) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact div_pos hr (by positivity)
  have hδsq : δ ^ 2 = r ^ 2 / (8 * (k : ℝ) + 8) := by
    rw [hδdef, div_pow, Real.sq_sqrt (by positivity)]
  have hkpart : (k : ℝ) * δ ^ 2 ≤ r ^ 2 / 8 := by
    rw [hδsq]
    field_simp
    nlinarith [hr, pow_pos hr 2]
  obtain ⟨g, hgprop⟩ : ∃ g : {i // i ∈ Finset.range k} → ℕ,
      ∀ i : {i // i ∈ Finset.range k}, dist (x i.1) (U i.1 (g i)) < δ := by
    have hexist : ∀ i : {i // i ∈ Finset.range k}, ∃ m, dist (x i.1) (U i.1 m) < δ :=
      fun i => Metric.denseRange_iff.mp (hU i.1) (x i.1) δ hδpos
    exact ⟨fun i => Classical.choose (hexist i), fun i => Classical.choose_spec (hexist i)⟩
  set v : YMHilb := ymDenseVec U ⟨Finset.range k, g⟩ with hvdef
  have hvIn : ∀ (i : ℕ) (hi : i ∈ Finset.range k), v i = U i (g ⟨i, hi⟩) := by
    intro i hi
    rw [hvdef, ymDenseVec_apply]
    exact dif_pos hi
  have hvOut : ∀ (i : ℕ) (hi : i ∉ Finset.range k), v i = 0 := by
    intro i hi
    rw [hvdef, ymDenseVec_apply]
    exact dif_neg hi
  have hpt : ∀ i ∈ Finset.range k, ‖x i - v i‖ ^ 2 ≤ δ ^ 2 := by
    intro i hi
    have hv : v i = U i (g ⟨i, hi⟩) := hvIn i hi
    have hdist : ‖x i - v i‖ = dist (x i) (U i (g ⟨i, hi⟩)) := by rw [hv, dist_eq_norm]
    calc ‖x i - v i‖ ^ 2 = dist (x i) (U i (g ⟨i, hi⟩)) ^ 2 := by rw [hdist]
      _ ≤ δ ^ 2 := by
          refine sq_le_sq' ?_ (le_of_lt (hgprop ⟨i, hi⟩))
          have hd0 : 0 ≤ dist (x i) (U i (g ⟨i, hi⟩)) := dist_nonneg
          linarith
  have hfin1 : ∑ i ∈ Finset.range k, ENNReal.ofReal (‖x i - v i‖ ^ 2)
      ≤ ENNReal.ofReal (k * δ ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (Finset.sum_le_sum fun i hi => hpt i hi) ?_)
    rw [Finset.sum_const]
    simp
  have htail1 : ∑' b : ↥((Finset.range k : Set ℕ)ᶜ), ENNReal.ofReal (‖x b - v b‖ ^ 2)
      = ∑' b : ↥((Finset.range k : Set ℕ)ᶜ), ymSqSeries x b := by
    refine tsum_congr fun b => ?_
    have hv : v b = 0 := hvOut b (by simpa using b.2)
    rw [hv, sub_zero]
    rfl
  have hquarter : ENNReal.ofReal (r ^ 2 / 8) + ENNReal.ofReal (r ^ 2 / 8)
      ≤ ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hr, pow_pos hr 2])
  have hmain : ∑' i : ℕ, ENNReal.ofReal (‖x i - v i‖ ^ 2)
      < ENNReal.ofReal (r ^ 2) := by
    have hsplit := ENNReal.sum_add_tsum_compl (Finset.range k)
      (fun i => ENNReal.ofReal (‖x i - v i‖ ^ 2))
    rw [← hsplit, htail1]
    calc ∑ i ∈ Finset.range k, ENNReal.ofReal (‖x i - v i‖ ^ 2)
          + ∑' b : {x // x ∉ Finset.range k}, ymSqSeries x b
        ≤ ENNReal.ofReal (k * δ ^ 2)
          + ∑' b : {x // x ∉ Finset.range k}, ymSqSeries x b :=
      add_le_add hfin1 le_rfl
      _ ≤ ENNReal.ofReal (r ^ 2 / 8)
          + ∑' b : {x // x ∉ Finset.range k}, ymSqSeries x b :=
      add_le_add (ENNReal.ofReal_le_ofReal hkpart) le_rfl
      _ < ENNReal.ofReal (r ^ 2 / 8) + ENNReal.ofReal (r ^ 2 / 8) := by
          refine ENNReal.add_lt_add_left ?_ htail
          exact ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ 2) := hquarter
  have hreal : ∑' i : ℕ, ‖x i - v i‖ ^ 2 < r ^ 2 := by
    by_contra hcon2
    push_neg at hcon2
    have h2' : ((2 : ℝ≥0∞)).toReal = 2 := by simp
    have hxv : Summable fun i : ℕ => ‖x i - v i‖ ^ 2 := by
      have h := (lp.memℓp (x - v)).summable (by rw [h2']; norm_num)
      simpa only [h2', Real.rpow_two] using h
    have hlift : ENNReal.ofReal (r ^ 2) ≤ ∑' i : ℕ, ENNReal.ofReal (‖x i - v i‖ ^ 2) := by
      have hcoe : ENNReal.ofReal (∑' i : ℕ, ‖x i - v i‖ ^ 2)
          = ∑' i : ℕ, ENNReal.ofReal (‖x i - v i‖ ^ 2) :=
        ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hxv
      rw [← hcoe]
      exact ENNReal.ofReal_le_ofReal hcon2
    exact absurd hmain (not_lt.mpr hlift)
  have hsq : ‖x - v‖ ^ 2 = ∑' i : ℕ, ‖x i - v i‖ ^ 2 := by
    rw [normYMHilb_eq (x - v), Real.sq_sqrt (tsum_nonneg fun n => pow_two_nonneg (‖(x - v) n‖))]
    exact tsum_congr fun i => rfl
  refine ⟨⟨Finset.range k, g⟩, ?_⟩
  rw [dist_eq_norm]
  by_contra hcon
  push_neg at hcon
  have hle : r ^ 2 ≤ ∑' i : ℕ, ‖x i - v i‖ ^ 2 := by
    rw [← hsq]
    nlinarith [hcon, norm_nonneg (x - v)]
  exact absurd hreal (not_lt.mpr hle)

instance instCompleteYMHilb : CompleteSpace YMHilb := inferInstance

instance instSeparableYMHilb : TopologicalSpace.SeparableSpace YMHilb :=
  TopologicalSpace.SeparableSpace.of_denseRange (ymDenseVec ymSectorSeq)
    (ymDenseVec_dense ymSectorSeq ymSectorSeq_dense)

end YMHilbTop

end YM
