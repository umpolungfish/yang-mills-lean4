module

/-
Copyright (c) 2025. All rights reserved.
-/
import Judge.DeepMindLieTopology

/-!
# Bridge 13, part 4: continuity of the adjoint action in the group variable

With the Hausdorff separation of `G` in place, this file proves the analytic
tool the Haar-averaging layer needs:

* `exists_conj_nbhd`: conjugation is equicontinuous at the identity — for every
  neighborhood `O` of `1` there is a neighborhood `S` of `1` such that
  conjugating any element of `S` by ANY element of `G` lands in `O` (finite
  subcover of the compact group).
* `exists_nbhd_adj_bound`: the adjoint operator norms are locally bounded near
  `1`. The argument needs no first-countability of `G`: from an unbounded
  sequence of adjoints one builds unit vectors with
  `exp(t • adj kₙ Zuₙ) = kₙ exp(t • Zuₙ) kₙ⁻¹ → 1` for every `t` (equicontinuity),
  extracts a norm-convergent subsequence on the unit sphere of the finite-
  dimensional carrier (proper metric space), and one-parameter uniqueness
  forces the limit to vanish, contradicting unit norm.
* `tendsto_adjG_exp`: `u ↦ adj (exp u) Y` is continuous at `0` in the carrier.
  If it failed, an escaping sequence `uₙ → 0` with `adj (exp uₙ) Y ∉ N'` exists;
  local boundedness confines `adj (exp uₙ) Y` to a compact ball, a convergent
  subsequence has a limit `a` in the closed set `N'ᶜ`, and the identity
  `exp(t • adj (exp u) Y) = exp(u) exp(t•Y) exp(u)⁻¹` forces
  `exp(t • a) = exp(t • Y)` for every `t`, hence `a = Y` by one-parameter
  uniqueness, contradicting `Y ∈ N'`.
* `tendsto_adjG_one` and `continuous_adjG`: continuity everywhere, by the
  decomposition `adj g Y = adj g₀ (adj (g₀⁻¹ g) Y)` and the local chart
  `log` near the identity.

These are the inputs of the Haar-averaging construction of the
`Ad(G)`-invariant positive definite form.
-/

open DMYangMills Judge.DeepMindLieExtract

namespace Judge.DeepMindLieAdCont

variable {G : Type*} [TopologicalSpace G] [Group G] [hG : CompactSimpleLieGroup G]

/-- Equicontinuity of conjugation at the identity. -/
theorem exists_conj_nbhd {O : Set G} (hO : O ∈ nhds (1 : G)) :
    ∃ S : Set G, S ∈ nhds (1 : G) ∧ ∀ k h : G, h ∈ S → k * h * k⁻¹ ∈ O := by
  classical
  have hcmul : Continuous (fun p : G × G => p.1 * p.2) := continuous_mul
  have hcinv : Continuous (fun p : G × G => p.1⁻¹) := continuous_inv.comp continuous_fst
  have hc : Continuous (fun p : G × G => p.1 * p.2 * p.1⁻¹) := hcmul.mul hcinv
  have hpair : ∀ k : G, ∃ A B : Set G, IsOpen A ∧ IsOpen B ∧ k ∈ A ∧ (1 : G) ∈ B ∧
      ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ O := by
    intro k
    have h1 : O ∈ nhds (k * (1 : G) * k⁻¹) := by
      rw [mul_one, mul_inv_cancel]
      exact hO
    have hpre : (fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' O ∈ nhds (k, 1) :=
      (hc.continuousAt (x := (k, 1))).preimage_mem_nhds h1
    rw [nhds_prod_eq] at hpre
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨A', hA'sub, hA'open, hkA'⟩ := mem_nhds_iff.mp hA
    obtain ⟨B', hB'sub, hB'open, h1B'⟩ := mem_nhds_iff.mp hB
    refine ⟨A', B', hA'open, hB'open, hkA', h1B', ?_⟩
    intro a ha b hb
    have hp : (a, b) ∈ (fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' O :=
      hAB (Set.mem_prod.mpr ⟨hA'sub ha, hB'sub hb⟩)
    exact Set.mem_preimage.mp hp
  choose A B hAopen hBopen hmemk hmem1 hAB using hpair
  have hcover : (Set.univ : Set G) ⊆ ⋃ k : G, A k :=
    fun g _ => Set.mem_iUnion.mpr ⟨g, hmemk g⟩
  obtain ⟨t, ht⟩ := hG.is_compact.elim_finite_subcover (fun k : G => A k)
    (fun k => hAopen k) hcover
  refine ⟨⋂ k ∈ (t : Set G), B k, ?_, ?_⟩
  · exact (Filter.biInter_mem t.finite_toSet).mpr (fun k _ => IsOpen.mem_nhds (hBopen k) (hmem1 k))
  · intro k h hS
    have hk : k ∈ ⋃ i ∈ (t : Set G), A i := ht (Set.mem_univ k)
    simp only [Set.mem_iUnion, exists_prop] at hk
    obtain ⟨i, hi, hki⟩ := hk
    have hmem : h ∈ B i := Set.mem_iInter₂.mp hS i hi
    exact hAB i k hki h hmem

/-- The adjoint operator norms are locally bounded near the identity. -/
theorem exists_nbhd_adj_bound :
    ∃ W : Set G, W ∈ nhds (1 : G) ∧ ∃ C : ℝ, ∀ k ∈ W, ∀ Y : LieCarrier G,
      ‖adjG k Y‖ ≤ C * ‖Y‖ := by
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ n : ℕ, ∃ k : G, ∃ Y : LieCarrier G,
      ((n : ℝ) + 1) * ‖Y‖ < ‖adjG k Y‖ := by
    intro n
    obtain ⟨k, -, Y, h⟩ := hcon Set.univ Filter.univ_mem (n + 1 : ℝ)
    exact ⟨k, Y, h⟩
  choose kₒ Yₒ hY using hstep
  have hYne : ∀ n, Yₒ n ≠ 0 := by
    intro n h0
    have h := hY n
    rw [h0, map_zero, norm_zero] at h
    simp at h
  have hYpos : ∀ n, 0 < ‖Yₒ n‖ := fun n => norm_pos_iff.mpr (hYne n)
  -- normalized input vectors (unit norm)
  set Yu : ℕ → LieCarrier G := fun n => (‖Yₒ n‖)⁻¹ • Yₒ n with hYudef
  have hYuunit : ∀ n, ‖Yu n‖ = 1 := by
    intro n
    rw [hYudef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hYpos n)),
      inv_mul_cancel₀ (ne_of_gt (hYpos n))]
  -- adjoint images of the unit vectors, with diverging norms
  set W : ℕ → LieCarrier G := fun n => adjG (kₒ n) (Yu n) with hWdef
  have hWbig : ∀ n : ℕ, ((n : ℝ)) + 1 < ‖W n‖ := by
    intro n
    have h1 : W n = (‖Yₒ n‖)⁻¹ • adjG (kₒ n) (Yₒ n) := by
      show adjG (kₒ n) ((‖Yₒ n‖)⁻¹ • Yₒ n) = _
      rw [map_smul]
    have key : (n : ℝ) + 1
        = (‖Yₒ n‖)⁻¹ * (((n : ℝ) + 1) * ‖Yₒ n‖) := by
      have hnz : ‖Yₒ n‖ ≠ 0 := ne_of_gt (hYpos n)
      field_simp
    have hlt : (‖Yₒ n‖)⁻¹ * (((n : ℝ) + 1) * ‖Yₒ n‖)
        < (‖Yₒ n‖)⁻¹ * ‖adjG (kₒ n) (Yₒ n)‖ := by
      exact mul_lt_mul_of_pos_left (hY n) (inv_pos.mpr (hYpos n))
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hYpos n)), key]
    exact hlt
  -- second normalization: unit vectors on the adjoint side
  set Zu : ℕ → LieCarrier G := fun n => (‖W n‖)⁻¹ • Yu n with hZudef
  set Wu : ℕ → LieCarrier G := fun n => adjG (kₒ n) (Zu n) with hWudef
  have hWuimg : ∀ n, Wu n = (‖W n‖)⁻¹ • W n := by
    intro n
    show adjG (kₒ n) ((‖W n‖)⁻¹ • Yu n) = _
    rw [map_smul]
  have hWuunit : ∀ n, ‖Wu n‖ = 1 := by
    intro n
    rw [hWuimg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by have := hWbig n; linarith)),
      inv_mul_cancel₀ (by have := hWbig n; linarith)]
  have hWusphere : ∀ n, Wu n ∈ Metric.sphere (0 : LieCarrier G) 1 := by
    intro n
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, hWuunit]
  -- a convergent subsequence on the unit sphere (carrier is proper)
  obtain ⟨a, ha_mem, φ, hφmono, hφtend⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_sphere (fun n => hWusphere n)
  have ha_sphere : a ∈ Metric.sphere (0 : LieCarrier G) 1 := by
    have hclosed : IsClosed (Metric.sphere (0 : LieCarrier G) 1) := Metric.isClosed_sphere
    exact hclosed.closure_eq ▸ ha_mem
  have ha_norm : ‖a‖ = 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at ha_sphere
    exact ha_sphere
  -- the key limit: exp(t • Wuₙ) → 1 for every t, uniformly in the group elements
  have hlim : ∀ t : ℝ, Filter.Tendsto
      (fun n => expG (t • (Wu ∘ φ) n)) Filter.atTop (nhds (1 : G)) := by
    intro t
    have hWpos : ∀ n, 0 < ‖W n‖ := by
      intro n
      have := hWbig n
      linarith
    have hZt0 : Filter.Tendsto (fun n => (t / ‖W n‖) • Yu n)
        Filter.atTop (nhds (0 : LieCarrier G)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (|t| / ε) + 1, fun n hn => ?_⟩
      have hn1 : (n : ℝ) + 1 > |t| / ε := by
        have h1 : ((Nat.ceil (|t| / ε) : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (by omega)
        linarith [Nat.le_ceil (|t| / ε)]
      have hdist : dist ((t / ‖W n‖) • Yu n) (0 : LieCarrier G) = |t| / ‖W n‖ := by
        rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (hWpos n), hYuunit, mul_one]
      rw [hdist, div_lt_iff₀ (hWpos n)]
      have hmul : ε * ‖W n‖ > |t| := by
        have h3 : ε * (|t| / ε) = |t| := by field_simp
        have h3' : ε * ((n : ℝ) + 1) > ε * (|t| / ε) :=
          mul_lt_mul_of_pos_left hn1 hε
        rw [h3] at h3'
        have h4 : ε * ‖W n‖ > ε * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left (hWbig n) hε
        linarith
      exact hmul
    have hZt1 : Filter.Tendsto (fun n => expG ((t / ‖W n‖) • Yu n))
        Filter.atTop (nhds (1 : G)) := by
      have h1 : Filter.Tendsto (fun n => expG ((t / ‖W n‖) • Yu n))
          Filter.atTop (nhds (expG (0 : LieCarrier G))) :=
        (expG_continuous.tendsto (0 : LieCarrier G)).comp hZt0
      rwa [expG_zero] at h1
    intro O hO
    obtain ⟨S, hS, hSok⟩ := exists_conj_nbhd hO
    have hEV' : ∀ᶠ n in Filter.atTop, expG ((t / ‖W (φ n)‖) • Yu (φ n)) ∈ S :=
      (hZt1.comp hφmono.tendsto_atTop).eventually hS
    rw [Filter.mem_map]
    filter_upwards [hEV'] with n hn
    show expG (t • (Wu ∘ φ) n) ∈ O
    simp only [Function.comp_apply]
    have hid : expG (t • Wu (φ n))
        = kₒ (φ n) * expG ((t / ‖W (φ n)‖) • Yu (φ n)) * (kₒ (φ n))⁻¹ := by
      have hstep1 : t • Wu (φ n) = adjG (kₒ (φ n)) ((t / ‖W (φ n)‖) • Yu (φ n)) := by
        show t • adjG (kₒ (φ n)) ((‖W (φ n)‖)⁻¹ • Yu (φ n)) = _
        rw [map_smul (adjG (kₒ (φ n))) (‖W (φ n)‖)⁻¹ (Yu (φ n)), smul_smul,
          div_eq_mul_inv, map_smul (adjG (kₒ (φ n))) (t * ‖W (φ n)‖⁻¹) (Yu (φ n))]
      rw [hstep1, expG_adjoint_conj]
    rw [hid]
    exact hSok (kₒ (φ n)) _ hn
  -- the limit vector generates the trivial one-parameter subgroup
  have hzerolim : ∀ t : ℝ, expG (t • a) = expG (t • (0 : LieCarrier G)) := by
    intro t
    have h1 : Filter.Tendsto (fun n => expG (t • (Wu ∘ φ) n))
        Filter.atTop (nhds (expG (t • a))) :=
      (expG_continuous.tendsto (t • a)).comp
        (((continuous_const_smul t).tendsto a).comp hφtend)
    have h2 : expG (t • a) = (1 : G) := tendsto_nhds_unique h1 (hlim t)
    rw [h2, smul_zero, expG_zero]
  have ha0 : a = 0 := expG_one_param_unique hzerolim
  rw [ha0] at ha_norm
  simp at ha_norm

/-- The exponential-conjugation identity for the scaled adjoint orbit. -/
theorem expG_conj_scaled (Y : LieCarrier G) (u : LieCarrier G) (t : ℝ) :
    expG (t • adjG (expG u) Y) = expG u * expG (t • Y) * (expG u)⁻¹ :=
  (expG_t_adjoint (expG u) Y t).symm

/-- `u ↦ adj (exp u) Y` is continuous at `0` in the carrier. -/
theorem tendsto_adjG_exp (Y : LieCarrier G) :
    Filter.Tendsto (fun u : LieCarrier G => adjG (expG u) Y) (nhds 0) (nhds Y) := by
  by_contra hcon
  rw [Filter.tendsto_def] at hcon
  push_neg at hcon
  obtain ⟨N, hN, hpre⟩ := hcon
  obtain ⟨N', hN'sub, hN'open, hYN'⟩ := mem_nhds_iff.mp hN
  have hpreN' :
      (fun u : LieCarrier G => adjG (expG u) Y) ⁻¹' N' ∉ nhds (0 : LieCarrier G) :=
    fun hmem => hpre (Filter.mem_of_superset hmem fun u hu => hN'sub hu)
  -- an escaping sequence: uₙ → 0 with adj (exp uₙ) Y outside N'
  have hesc : ∀ n : ℕ, ∃ u : LieCarrier G,
      u ∈ Metric.ball (0 : LieCarrier G) (1 / (n + 1)) ∧ adjG (expG u) Y ∉ N' := by
    intro n
    by_contra habs
    push_neg at habs
    refine hpreN' (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) habs)
    exact Metric.mem_ball_self (by positivity)
  choose u hball hescN using hesc
  have hu0 : Filter.Tendsto u Filter.atTop (nhds (0 : LieCarrier G)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε), fun n hn => ?_⟩
    have hn1 : (n : ℝ) + 1 > 1 / ε := by
      have h1 : ((Nat.ceil (1 / ε) : ℕ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith [Nat.le_ceil (1 / ε)]
    have hballn : u n ∈ Metric.ball (0 : LieCarrier G) (1 / ((n : ℝ) + 1)) := hball n
    rw [Metric.mem_ball] at hballn
    have h3 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h4 : ε * ((n : ℝ) + 1) > ε * (1 / ε) := mul_lt_mul_of_pos_left hn1 hε
      rw [one_div, mul_inv_cancel₀ (ne_of_gt hε)] at h4
      linarith
    linarith [hballn]
  -- local boundedness confines the escaping sequence to a compact ball
  obtain ⟨W₀, hW₀, C, hC⟩ := exists_nbhd_adj_bound (G := G)
  obtain ⟨W₀', hW₀'sub, hW₀'open, h1W₀'⟩ := mem_nhds_iff.mp hW₀
  have hpreW : expG ⁻¹' W₀' ∈ nhds (0 : LieCarrier G) := by
    refine expG_continuous.continuousAt.preimage_mem_nhds ?_
    rw [expG_zero]
    exact hW₀'open.mem_nhds h1W₀'
  obtain ⟨r₀, hr₀pos, hr₀sub⟩ := Metric.isOpen_iff.mp
    (expG_continuous.isOpen_preimage W₀' hW₀'open) (0 : LieCarrier G)
    (Set.mem_preimage.mpr (by rw [expG_zero]; exact h1W₀'))
  set Z : ℕ → LieCarrier G := fun n => adjG (expG (u n)) Y with hZdef
  -- eventually 1/(n+1) < r₀, so expG (u n) lands in the bounded neighborhood
  have hNbound : ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖Z n‖ ≤ C * ‖Y‖ := by
    refine ⟨Nat.ceil (1 / r₀), fun n hn => ?_⟩
    have h1 : ((Nat.ceil (1 / r₀) : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have h2 : (1 / r₀ : ℝ) ≤ ((Nat.ceil (1 / r₀) : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (n : ℝ) + 1 > 1 / r₀ := by linarith
    have h4 : (1 : ℝ) / ((n : ℝ) + 1) < r₀ := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
      have h5 : r₀ * ((n : ℝ) + 1) > r₀ * (1 / r₀) := mul_lt_mul_of_pos_left h3 hr₀pos
      rw [one_div, mul_inv_cancel₀ (ne_of_gt hr₀pos)] at h5
      linarith
    have hballn : u n ∈ Metric.ball (0 : LieCarrier G) (1 / ((n : ℝ) + 1)) := hball n
    rw [Metric.mem_ball] at hballn
    have huin : u n ∈ Metric.ball (0 : LieCarrier G) r₀ := by
      rw [Metric.mem_ball]
      linarith [hballn, h4]
    have hexpin : expG (u n) ∈ W₀' := hr₀sub huin
    exact hC (expG (u n)) (hW₀'sub hexpin) Y
  -- extract a convergent subsequence from the frequently-bounded escaping sequence
  have hfreqA : ∃ᶠ n in Filter.atTop, ‖Z n‖ ≤ C * ‖Y‖ ∧ adjG (expG (u n)) Y ∉ N' := by
    rw [Filter.frequently_iff]
    intro T hT
    obtain ⟨N₀, hN₀⟩ := hNbound
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hT
    exact ⟨max N₀ M, hM _ (le_max_right _ _), hN₀ _ (le_max_left _ _), hescN _⟩
  obtain ⟨φ, hφmono, hφA⟩ := Filter.extraction_of_frequently_atTop hfreqA
  obtain ⟨a, ha_mem, ψ, hψmono, hZψtend⟩ :=
    tendsto_subseq_of_bounded (x := Z ∘ φ)
      (s := Metric.closedBall (0 : LieCarrier G) (C * ‖Y‖))
      Metric.isBounded_closedBall (fun n => by
        have h := (hφA n).1
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        simpa using h)
  have haN : a ∉ N' := by
    intro hain
    obtain ⟨ε, hεpos, hballsub⟩ := Metric.isOpen_iff.mp hN'open a hain
    rw [Metric.tendsto_atTop] at hZψtend
    obtain ⟨N₁, hN₁⟩ := hZψtend ε hεpos
    exact (hφA (ψ N₁)).2 (hballsub (hN₁ N₁ (le_refl N₁)))
  -- one-parameter uniqueness forces the limit to be Y
  have hφge : ∀ n, n ≤ φ n := fun n => hφmono.id_le n
  have hφtop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφmono.tendsto_atTop
  have huφ0 : Filter.Tendsto (fun n => u (φ (ψ n))) Filter.atTop
      (nhds (0 : LieCarrier G)) :=
    hu0.comp (hφtop.comp hψmono.tendsto_atTop)
  have hexpφ1 : Filter.Tendsto (fun n => expG (u (φ (ψ n)))) Filter.atTop
      (nhds (1 : G)) := by
    have h := (expG_continuous (G := G)).tendsto (0 : LieCarrier G)
    have h2 := h.comp huφ0
    rwa [expG_zero] at h2
  have hzt : ∀ t : ℝ, expG (t • a) = expG (t • Y) := by
    intro t
    have h1 : Filter.Tendsto (fun n => expG (t • Z (φ (ψ n)))) Filter.atTop
        (nhds (expG (t • a))) :=
      (expG_continuous.tendsto (t • a)).comp
        (((continuous_const_smul t).tendsto a).comp hZψtend)
    have h2 : Filter.Tendsto (fun n => expG (t • Z (φ (ψ n)))) Filter.atTop
        (nhds (expG (t • Y))) := by
      have hc : Continuous (fun g : G => g * expG (t • Y) * g⁻¹) :=
        (continuous_mul_right _).mul continuous_inv
      have hval : (1 : G) * expG (t • Y) * (1 : G)⁻¹ = expG (t • Y) := by simp
      have hconj : Filter.Tendsto
          (fun g : G => g * expG (t • Y) * g⁻¹) (nhds (1 : G)) (nhds (expG (t • Y))) := by
        have h := (hc.continuousAt (x := (1 : G))).tendsto
        rwa [hval] at h
      refine (hconj.comp hexpφ1).congr ?_
      intro n
      exact (expG_conj_scaled Y (u (φ (ψ n))) t).symm
    exact tendsto_nhds_unique h1 h2
  have hzY : a = Y := expG_one_param_unique hzt
  rw [hzY] at haN
  exact haN hYN'

/-- The adjoint action is continuous at the identity, through the local chart. -/
theorem tendsto_adjG_one (Y : LieCarrier G) :
    Filter.Tendsto (fun g : G => adjG g Y) (nhds 1) (nhds Y) := by
  obtain ⟨U, V, hUopen, h0U, hVopen, h1V, hBij, hContLog, hlogexp, hexplog, hnhds⟩ :=
    expG_local_homeo (G := G)
  have hlog1 : logG (1 : G) = 0 := by
    have h2 : logG (expG 0) = 0 := hlogexp 0 h0U
    rwa [expG_zero] at h2
  have hlogcont : Filter.Tendsto (logG (G := G)) (nhds (1 : G)) (nhds (0 : LieCarrier G)) := by
    have h := (hContLog.continuousAt (hVopen.mem_nhds h1V)).tendsto
    rwa [hlog1] at h
  have hcomp : Filter.Tendsto (fun g : G => adjG (expG (logG g)) Y) (nhds 1) (nhds Y) :=
    (tendsto_adjG_exp Y).comp hlogcont
  refine hcomp.congr' ?_
  filter_upwards [hVopen.mem_nhds h1V] with g hg
  rw [hexplog g hg]

/-- The adjoint action is continuous in the group variable. -/
theorem continuous_adjG (Y : LieCarrier G) : Continuous (fun g : G => adjG g Y) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  have hdec : ∀ g : G, adjG g Y = adjG g₀ (adjG (g₀⁻¹ * g) Y) := by
    intro g
    rw [← adjG_mul, mul_inv_cancel_left]
  have hinner : Filter.Tendsto (fun g : G => adjG (g₀⁻¹ * g) Y) (nhds g₀) (nhds Y) := by
    have hm : Filter.Tendsto (fun g : G => g₀⁻¹ * g) (nhds g₀) (nhds 1) := by
      have hc : Continuous (fun g : G => g₀⁻¹ * g) := continuous_mul_left _
      have h := (hc.continuousAt (x := g₀)).tendsto
      rwa [inv_mul_cancel] at h
    exact (tendsto_adjG_one Y).comp hm
  rw [funext hdec]
  have hinner' : Filter.Tendsto (fun g : G => adjG (g₀⁻¹ * g) Y) (nhds g₀)
      (nhds (adjG (g₀⁻¹ * g₀) Y)) := by
    have h1 : adjG (g₀⁻¹ * g₀) Y = Y := by
      rw [inv_mul_cancel, adjG_one, LinearMap.id_apply]
    rw [h1]
    exact hinner
  exact Filter.Tendsto.comp
    ((LinearMap.toContinuousLinearMap (adjG g₀)).continuous.tendsto
      (adjG (g₀⁻¹ * g₀) Y)) hinner'

end Judge.DeepMindLieAdCont
