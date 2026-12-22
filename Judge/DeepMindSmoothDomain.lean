module

import Mathlib
import Judge.DeepMindPoincare
import Judge.DeepMindInvariance

/-!
# Bridge 9: the smooth domain — preservation and commutativity of the momentum fields

DeepMind's `WightmanQuantumYangMills` (PR #7636) demands, on the single dense
domain, that each momentum field preserve the domain
(`momentum_domain_invariant`) and that the momentum fields commute
(`momentum_commute`). Neither holds for the first-derivative domain
`momDomain W` itself: a state carrying first derivatives need not carry
second ones. The standard repair is the iterated domain tower. This file
builds it for the momentum sector of the reconstructed theory:

    `momTower W 0 = momDomain W`,
    `momTower W (n+1) = {ψ ∈ momDomain W | ∀ j, momMap W j ψ ∈ momTower W n}`,
    `smoothDomain W = ⨅ n, momTower W n`.

On the tower, unconditionally:

* `momTower_translation_mem`: every level is invariant under every spacetime
  translation `W.U ⟨a, 1⟩` (induction on the level through Bridge 8's
  `momDomain_invariant` and `momMap_commute_translation`), hence
  `smoothDomain_invariant` for the intersection.
* `smoothMomentum_mem`: each momentum field maps the smooth domain into
  itself; this is DeepMind's `momentum_domain_invariant` field, which is
  false on `momDomain W` and true on the tower.
* `momMap_commute_momMap`: the momentum fields commute on the level-one
  tower domain, hence `smoothMomentum_commute` on the smooth domain. This is
  DeepMind's `momentum_commute` field. The proof: the pointwise identity
  `momMap W j (momQ W i ψ s) = momQ W i (Pⱼψ) s` (translation commutation
  plus linearity) identifies the `momMap`-image of the difference-quotient
  family with the difference-quotient family of `Pⱼψ`; a sequence extracted
  from the punctured limit together with Bridge 8's closedness theorem
  `isMomPair_of_tendsto` forces the cross derivatives of `Pᵢψ` and `Pⱼψ` to
  agree, and uniqueness of the strong derivative gives the field identity.
* The vacuum lies in every level (`momTower_vac_mem`, `smoothVacuum_mem`)
  and is annihilated (`smoothMomentum_vacuum`); symmetry and the Stone
  generator law hold on the smooth domain (`smoothMomentum_symm`,
  `smoothMomentum_generator`); the package `dmSmoothMomentumFields` collects
  every momentum-sector field requirement DeepMind states.

The Hamiltonian side is not touched here: preservation of `hamDomainOf W`
under the translations is not part of the reconstruction data, so
`hamiltonian_domain_invariant` and `hamiltonian_momentum_commute` remain
open at the level of the reconstruction, as does density.
-/

namespace Judge.DeepMindSmoothDomain

open scoped InnerProductSpace Topology
open Filter YangMills
open Judge.DeepMindPoincare Judge.DeepMindInvariance

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-! ### The iterated derivative domain tower -/

/-- The `n`-th iterated spatial derivative domain: level `0` is the
first-derivative domain `momDomain W` of Bridge 6, and level `n+1` consists
of the momentum-domain states all of whose momentum images lie at level
`n`. -/
noncomputable def momTower (W : YangMills.WightmanQFT4DStrict Δ) : ℕ → Submodule ℂ W.H
  | 0 => momDomain W
  | (n + 1) =>
    momDomain W ⊓ ⨅ j : Fin 3,
      Submodule.map (Submodule.subtype (momDomain W))
        (Submodule.comap (momMap W j) (momTower W n))

theorem momTower_zero : momTower W 0 = momDomain W := rfl

theorem momTower_succ (n : ℕ) :
    momTower W (n + 1)
      = momDomain W ⊓ ⨅ j : Fin 3,
        Submodule.map (Submodule.subtype (momDomain W))
          (Submodule.comap (momMap W j) (momTower W n)) := rfl

/-- The momentum field depends on a momentum-domain element only through
its underlying vector. -/
private theorem momMap_congr_val {j : Fin 3} {φ χ : momDomain W}
    (h : (φ : W.H) = (χ : W.H)) : momMap W j φ = momMap W j χ := by
  cases φ with
  | mk x hx =>
    cases χ with
    | mk y hy =>
      have h' : x = y := h
      subst h'
      rfl

/-- A level-`(n+1)` state is a momentum-domain state. -/
theorem momMem_of_mem_succ {n : ℕ} {ψ : W.H} (h : ψ ∈ momTower W (n + 1)) :
    ψ ∈ momDomain W := by
  rw [momTower_succ] at h
  exact (Submodule.mem_inf.mp h).1

theorem momTower_le_momDomain (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, momTower W n ≤ momDomain W := by
  intro n
  induction n with
  | zero => intro ψ hψ; exact hψ
  | succ n _ => intro ψ hψ; exact momMem_of_mem_succ W hψ

/-- The momentum-field image of a level-`(n+1)` state lies at level `n`. -/
theorem momMap_mem_of_mem_succ {n : ℕ} {ψ : W.H} (h : ψ ∈ momTower W (n + 1))
    (j : Fin 3) :
    momMap W j (⟨ψ, momMem_of_mem_succ W h⟩ : momDomain W) ∈ momTower W n := by
  rw [momTower_succ] at h
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp h
  have h3 := (Submodule.mem_iInf _).mp h2 j
  obtain ⟨φ, hφ, hval⟩ := Submodule.mem_map.mp h3
  have h' : ((⟨ψ, momMem_of_mem_succ W h⟩ : momDomain W) : W.H) = (φ : W.H) := hval.symm
  rw [momMap_congr_val W h']
  exact Submodule.mem_comap.mp hφ

/-- Level `n+1` membership from momentum-domain membership of the state and
level-`n` membership of all its momentum images. -/
theorem mem_momTower_succ' {n : ℕ} {ψ : W.H} (h0 : ψ ∈ momDomain W)
    (hj : ∀ j : Fin 3, momMap W j (⟨ψ, h0⟩ : momDomain W) ∈ momTower W n) :
    ψ ∈ momTower W (n + 1) := by
  rw [momTower_succ]
  refine Submodule.mem_inf.mpr ⟨h0, ?_⟩
  exact (Submodule.mem_iInf _).mpr fun j =>
    Submodule.mem_map.mpr ⟨⟨ψ, h0⟩, hj j, rfl⟩

/-- Level `n+1` membership from level-`n` membership of the state and of all
its momentum images. -/
theorem mem_momTower_succ {n : ℕ} {ψ : W.H} (h0 : ψ ∈ momTower W n)
    (hj : ∀ j : Fin 3, momMap W j (⟨ψ, momTower_le_momDomain W n h0⟩ : momDomain W)
      ∈ momTower W n) : ψ ∈ momTower W (n + 1) :=
  mem_momTower_succ' W (momTower_le_momDomain W n h0) hj

theorem momTower_mono (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, momTower W (n + 1) ≤ momTower W n := by
  intro n
  induction n with
  | zero => intro ψ hψ; exact momMem_of_mem_succ W hψ
  | succ n ih =>
    intro ψ hψ
    refine mem_momTower_succ' W (momMem_of_mem_succ W hψ) fun j => ?_
    exact ih (momMap_mem_of_mem_succ W hψ j)

/-! ### Translation invariance at every level -/

/-- Every level of the tower is invariant under every spacetime
translation. -/
theorem momTower_translation_mem (W : YangMills.WightmanQFT4DStrict Δ) (a : Space4) :
    ∀ (n : ℕ) {ψ : W.H}, ψ ∈ momTower W n → W.U ⟨a, 1⟩ ψ ∈ momTower W n := by
  intro n
  induction n with
  | zero => intro ψ h; exact momDomain_invariant W a ⟨ψ, h⟩
  | succ n ih =>
    intro ψ h
    rw [momTower_succ]
    refine Submodule.mem_inf.mpr
      ⟨momDomain_invariant W a ⟨ψ, momMem_of_mem_succ W h⟩, ?_⟩
    refine (Submodule.mem_iInf _).mpr fun j => ?_
    refine Submodule.mem_map.mpr
      ⟨⟨W.U ⟨a, 1⟩ ψ, momDomain_invariant W a ⟨ψ, momMem_of_mem_succ W h⟩⟩, ?_, rfl⟩
    show momMap W j
        (⟨W.U ⟨a, 1⟩ ψ, momDomain_invariant W a ⟨ψ, momMem_of_mem_succ W h⟩⟩ : momDomain W)
      ∈ momTower W n
    rw [momMap_commute_translation W a j ⟨ψ, momMem_of_mem_succ W h⟩]
    exact ih (momMap_mem_of_mem_succ W h j)

/-! ### The smooth domain -/

/-- The smooth domain: the states carrying iterated spatial derivatives of
every order. -/
noncomputable def smoothDomain : Submodule ℂ W.H := ⨅ n : ℕ, momTower W n

theorem mem_smoothDomain (ψ : W.H) : ψ ∈ smoothDomain W ↔ ∀ n : ℕ, ψ ∈ momTower W n :=
  Submodule.mem_iInf (momTower W)

theorem smoothDomain_mom_mem {ψ : W.H} (h : ψ ∈ smoothDomain W) : ψ ∈ momDomain W :=
  (mem_smoothDomain W ψ).mp h 0

theorem smoothDomain_le_momDomain : smoothDomain W ≤ momDomain W := fun _ h =>
  smoothDomain_mom_mem W h

theorem momTower_vac_mem (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, W.Ω_phys ∈ momTower W n := by
  intro n
  induction n with
  | zero => exact momDomain_vac_mem W
  | succ n ih =>
    refine mem_momTower_succ W ih ?_
    intro j
    rw [momMap_vacuum W j
      (⟨W.Ω_phys, momTower_le_momDomain W n ih⟩ : momDomain W) rfl]
    exact Submodule.zero_mem (momTower W n)

theorem smoothVacuum_mem : W.Ω_phys ∈ smoothDomain W :=
  (Submodule.mem_iInf (momTower W)).mpr (momTower_vac_mem W)

/-- The vacuum as an element of the smooth domain. -/
noncomputable def smoothVacuum : smoothDomain W := ⟨W.Ω_phys, smoothVacuum_mem W⟩

theorem smoothDomain_invariant (a : Space4) {ψ : W.H} (h : ψ ∈ smoothDomain W) :
    W.U ⟨a, 1⟩ ψ ∈ smoothDomain W :=
  (Submodule.mem_iInf _).mpr
    fun n => momTower_translation_mem W a n ((mem_smoothDomain W ψ).mp h n)

/-! ### The momentum field on the smooth domain -/

/-- DeepMind's `momentum_domain_invariant` field: each momentum field maps
the smooth domain into itself. -/
theorem smoothMomentum_mem {ψ : W.H} (h : ψ ∈ smoothDomain W) (i : Fin 3) :
    momMap W i (⟨ψ, smoothDomain_mom_mem W h⟩ : momDomain W) ∈ smoothDomain W := by
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  exact momMap_mem_of_mem_succ W ((mem_smoothDomain W ψ).mp h (n + 1)) i

/-- The spatial momentum field restricted to the smooth domain. -/
noncomputable def smoothMomentum (i : Fin 3) : smoothDomain W →ₗ[ℂ] W.H :=
  (momMap W i).comp (Submodule.inclusion (smoothDomain_le_momDomain W))

theorem smoothMomentum_val (i : Fin 3) (χ : smoothDomain W) :
    (smoothMomentum W i χ : W.H)
      = momMap W i (⟨(χ : W.H), smoothDomain_mom_mem W χ.2⟩ : momDomain W) := rfl

theorem smoothMomentum_range (i : Fin 3) (ψ : smoothDomain W) :
    smoothMomentum W i ψ ∈ smoothDomain W := smoothMomentum_mem W ψ.2 i

theorem smoothMomentum_symm (i : Fin 3) (ψ φ : smoothDomain W) :
    ⟪smoothMomentum W i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), smoothMomentum W i φ⟫_ℂ :=
  momMap_symm W i (⟨(ψ : W.H), smoothDomain_mom_mem W ψ.2⟩ : momDomain W)
    (⟨(φ : W.H), smoothDomain_mom_mem W φ.2⟩ : momDomain W)

theorem smoothMomentum_generator (i : Fin 3) (ψ : smoothDomain W) :
    HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
      (Complex.I • smoothMomentum W i ψ) 0 :=
  momMap_generator W i (⟨(ψ : W.H), smoothDomain_mom_mem W ψ.2⟩ : momDomain W)

theorem smoothMomentum_vacuum (i : Fin 3) : smoothMomentum W i (smoothVacuum W) = 0 :=
  momMap_vacuum W i
    (⟨W.Ω_phys, smoothDomain_mom_mem W (smoothVacuum_mem W)⟩ : momDomain W) rfl

theorem smoothMomentum_commute_translation (a : Space4) (j : Fin 3) (ψ : smoothDomain W) :
    smoothMomentum W j
        (⟨W.U ⟨a, 1⟩ (ψ : W.H), smoothDomain_invariant W a ψ.2⟩ : smoothDomain W)
      = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (smoothMomentum W j ψ) :=
  momMap_commute_translation W a j (⟨(ψ : W.H), smoothDomain_mom_mem W ψ.2⟩ : momDomain W)

/-! ### Difference quotients of momentum-domain states -/

/-- The difference quotient of a momentum-domain state along axis `i` is
again a momentum-domain state. -/
theorem momQ_mem (i : Fin 3) {ψ : W.H} (h0 : ψ ∈ momDomain W) (s : ℝ) :
    momQ W i ψ s ∈ momDomain W :=
  (momDomain W).smul_mem ((s : ℂ)⁻¹)
    ((momDomain W).sub_mem (momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩) h0)

/-- Linearity of the momentum field on the difference quotient: the
`momMap`-image of the axis-`i` difference quotient of `ψ` is the axis-`i`
difference quotient built from the axis-`j` momentum field. -/
theorem momMap_momQ_apply (i j : Fin 3) (s : ℝ) {ψ : W.H} (h0 : ψ ∈ momDomain W) :
    momMap W j (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W)
      = ((s : ℂ)⁻¹) •
        (momMap W j (⟨W.U (spatialTrans i s) ψ,
            momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩⟩ : momDomain W)
          - momMap W j (⟨ψ, h0⟩ : momDomain W)) := by
  have e1 : (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W)
      = ((s : ℂ)⁻¹) •
        (⟨W.U (spatialTrans i s) ψ - ψ,
          (momDomain W).sub_mem (momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩) h0⟩
        : momDomain W) := rfl
  have e2 : (⟨W.U (spatialTrans i s) ψ - ψ,
        (momDomain W).sub_mem (momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩) h0⟩
      : momDomain W)
      = (⟨W.U (spatialTrans i s) ψ,
          momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩⟩ : momDomain W)
        - (⟨ψ, h0⟩ : momDomain W) := rfl
  rw [e1, e2, map_smul, map_sub]

/-- The pointwise commutation identity: the axis-`j` momentum field of the
axis-`i` difference quotient of `ψ` is the axis-`i` difference quotient of
the axis-`j` momentum field of `ψ`. -/
theorem momMap_apply_momQ (i j : Fin 3) (s : ℝ) {ψ : W.H} (h0 : ψ ∈ momDomain W) :
    momMap W j (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W)
      = momQ W i (momMap W j (⟨ψ, h0⟩ : momDomain W)) s := by
  have hcomm : momMap W j (⟨W.U (spatialTrans i s) ψ,
      momDomain_invariant W (spaceShift i s) ⟨ψ, h0⟩⟩ : momDomain W)
      = (W.U (spatialTrans i s) : W.H →ₗ[ℂ] W.H)
        (momMap W j (⟨ψ, h0⟩ : momDomain W)) :=
    momMap_commute_translation W (spaceShift i s) j (⟨ψ, h0⟩ : momDomain W)
  rw [momMap_momQ_apply W i j s h0, hcomm]
  rfl

/-! ### Sequence extraction from the punctured limit -/

/-- Any punctured neighborhood of `0` contains nonzero points of
arbitrarily small modulus inside a given filter set. -/
theorem exists_small_punctured {S : Set ℝ} (hS : S ∈ nhdsWithin (0 : ℝ) {0}ᶜ)
    {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, t ≠ 0 ∧ |t| < ε ∧ t ∈ S := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hS
  have hpos : (0:ℝ) < min (δ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
  refine ⟨min (δ / 2) (ε / 2), ne_of_gt hpos, ?_, ?_⟩
  · calc |min (δ / 2) (ε / 2)| = min (δ / 2) (ε / 2) := abs_of_pos hpos
      _ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · have hmem1 : min (δ / 2) (ε / 2) ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmem2 : min (δ / 2) (ε / 2) ∈ ({0}ᶜ : Set ℝ) := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ne_of_gt hpos
    exact hδ ⟨hmem1, hmem2⟩

/-- A pair of families tending along the punctured neighborhood of `0`
admits a sequence restriction through nonzero points. -/
theorem exists_seq_punctured_tendsto (f g : ℝ → W.H) {x z : W.H}
    (hf : Filter.Tendsto f (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 x))
    (hg : Filter.Tendsto g (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 z)) :
    ∃ s : ℕ → ℝ, (∀ n : ℕ, s n ≠ 0) ∧
      Filter.Tendsto (fun n => f (s n)) Filter.atTop (𝓝 x) ∧
      Filter.Tendsto (fun n => g (s n)) Filter.atTop (𝓝 z) := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / ε), fun n hn => ?_⟩
    have hposn : (0:ℝ) < (n : ℝ) + 1 := by positivity
    show dist (((n : ℝ) + 1)⁻¹) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hposn),
      inv_lt_comm₀ hposn hε, inv_eq_one_div]
    have hceil : ((Nat.ceil (1 / ε) : ℕ) : ℝ) ≥ 1 / ε := Nat.le_ceil _
    have h1 : ((n : ℝ)) ≥ ((Nat.ceil (1 / ε) : ℕ) : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hex : ∀ n : ℕ, ∃ t : ℝ, t ≠ 0 ∧ |t| < ((n : ℝ) + 1)⁻¹ ∧
      dist (f t) x < ((n : ℝ) + 1)⁻¹ ∧ dist (g t) z < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hr : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have h1 : {t : ℝ | dist (f t) x < ((n : ℝ) + 1)⁻¹ ∧ dist (g t) z < ((n : ℝ) + 1)⁻¹}
        ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
      (hf.eventually (Metric.ball_mem_nhds x hr)).and
        (hg.eventually (Metric.ball_mem_nhds z hr))
    exact exists_small_punctured h1 hr
  choose s hs using hex
  refine ⟨s, fun n => (hs n).1, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hinv.eventually (Metric.ball_mem_nhds (0:ℝ) hε))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h2 : ((n : ℝ) + 1)⁻¹ < ε := by
      have h3 := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ) < (n : ℝ) + 1))] at h3
    calc dist (f (s n)) x < ((n : ℝ) + 1)⁻¹ := (hs n).2.2.1
      _ < ε := h2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hinv.eventually (Metric.ball_mem_nhds (0:ℝ) hε))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h2 : ((n : ℝ) + 1)⁻¹ < ε := by
      have h3 := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ) < (n : ℝ) + 1))] at h3
    calc dist (g (s n)) z < ((n : ℝ) + 1)⁻¹ := (hs n).2.2.2
      _ < ε := h2

/-! ### Mutual commutativity of the momentum fields -/

/-- **Mutual commutativity of the momentum fields** on the level-one tower
domain: for a state all of whose momentum images again admit momentum
derivatives, `Pᵢ Pⱼ ψ = Pⱼ Pᵢ ψ`. -/
theorem momMap_commute_momMap {ψ : W.H} (h0 : ψ ∈ momDomain W)
    (h1 : ∀ j : Fin 3, momMap W j (⟨ψ, h0⟩ : momDomain W) ∈ momDomain W)
    (i j : Fin 3) :
    momMap W i (⟨momMap W j (⟨ψ, h0⟩ : momDomain W), h1 j⟩ : momDomain W)
      = momMap W j (⟨momMap W i (⟨ψ, h0⟩ : momDomain W), h1 i⟩ : momDomain W) := by
  have h0' : ∀ i : Fin 3, ∃ v, IsMomPair W i ψ v := h0
  have h1' : ∀ k i : Fin 3,
      ∃ v, IsMomPair W i (momMap W k (⟨ψ, h0⟩ : momDomain W)) v :=
    fun k => h1 k
  have hψi : Filter.Tendsto (momQ W i ψ) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose (h0' i))) :=
    Classical.choose_spec (h0' i)
  have hφji : Filter.Tendsto
      (momQ W i (momMap W j (⟨ψ, h0⟩ : momDomain W))) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose ((h1' j) i))) :=
    Classical.choose_spec ((h1' j) i)
  have hgid : ∀ s : ℝ, momMap W j (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W)
      = momQ W i (momMap W j (⟨ψ, h0⟩ : momDomain W)) s :=
    fun s => momMap_apply_momQ W i j s h0
  have hg : Filter.Tendsto
      (fun s : ℝ => momMap W j (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W))
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose ((h1' j) i))) :=
    hφji.congr' (Filter.Eventually.of_forall fun s => (hgid s).symm)
  obtain ⟨sn, hsn0, hfx, hgz⟩ :=
    exists_seq_punctured_tendsto W (momQ W i ψ)
      (fun s : ℝ => momMap W j (⟨momQ W i ψ s, momQ_mem W i h0 s⟩ : momDomain W))
      (x := Classical.choose (h0' i))
      (z := Classical.choose ((h1' j) i))
      hψi hg
  have hclosed := isMomPair_of_tendsto W j
    (ψ := fun n : ℕ => ⟨momQ W i ψ (sn n), momQ_mem W i h0 (sn n)⟩)
    (x := Classical.choose (h0' i))
    (z := Classical.choose ((h1' j) i))
    hfx hgz
  have hφij : IsMomPair W j (momMap W i (⟨ψ, h0⟩ : momDomain W))
      (Classical.choose ((h1' i) j)) :=
    Classical.choose_spec ((h1' i) j)
  have hcirel : Classical.choose (h0' i)
      = Complex.I • momMap W i (⟨ψ, h0⟩ : momDomain W) := by
    show _ = Complex.I • ((-Complex.I) • Classical.choose (h0' i))
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hpair2 : IsMomPair W j (Complex.I • momMap W i (⟨ψ, h0⟩ : momDomain W))
      (Complex.I • Classical.choose ((h1' i) j)) :=
    isMomPair_smul W j Complex.I hφij
  rw [hcirel] at hclosed
  have huniq := isMomPair_unique W hclosed hpair2
  have hdjeq : Classical.choose ((h1' j) i) = Classical.choose ((h1' i) j) :=
    smul_right_injective W.H Complex.I_ne_zero huniq
  show ((-Complex.I) • Classical.choose ((h1' j) i) : W.H)
      = ((-Complex.I) • Classical.choose ((h1' i) j) : W.H)
  rw [hdjeq]

/-- DeepMind's `momentum_commute` field on the smooth domain. -/
theorem smoothMomentum_commute (i j : Fin 3) (ψ : smoothDomain W) :
    smoothMomentum W i
        (⟨smoothMomentum W j ψ, smoothMomentum_mem W ψ.2 j⟩ : smoothDomain W)
      = smoothMomentum W j
        (⟨smoothMomentum W i ψ, smoothMomentum_mem W ψ.2 i⟩ : smoothDomain W) := by
  have h0 : (ψ : W.H) ∈ momDomain W := smoothDomain_mom_mem W ψ.2
  have h1 : ∀ k : Fin 3, momMap W k (⟨(ψ : W.H), h0⟩ : momDomain W) ∈ momDomain W :=
    fun k => momMap_mem_of_mem_succ W (((mem_smoothDomain W (ψ : W.H)).mp ψ.2) 1) k
  exact momMap_commute_momMap W h0 h1 i j

/-! ### The DeepMind momentum-sector package -/

/-- **Bridge 9 (DeepMind momentum-sector package on the smooth domain,
unconditional).** On `smoothDomain W` the reconstructed theory supplies the
three momentum fields with every momentum-sector field requirement DeepMind
states: linearity (by construction), preservation of the domain
(`momentum_domain_invariant`), symmetry, the Stone generator law under the
Poincare representation `W.U`, mutual commutativity (`momentum_commute`),
vacuum membership, vacuum annihilation, invariance of the domain under
every spacetime translation, and commutation of the fields with the
translations. -/
theorem dmSmoothMomentumFields :
    ∃ P : Fin 3 → (smoothDomain W →ₗ[ℂ] W.H),
      (∀ (i : Fin 3) (ψ : smoothDomain W), P i ψ ∈ smoothDomain W) ∧
      (∀ (i : Fin 3) (ψ φ : smoothDomain W),
        ⟪P i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), P i φ⟫_ℂ) ∧
      (∀ (i : Fin 3) (ψ : smoothDomain W),
        HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
          (Complex.I • P i ψ) 0) ∧
      (∀ (pres : ∀ (k : Fin 3) (χ : smoothDomain W), P k χ ∈ smoothDomain W),
        ∀ (i j : Fin 3) (ψ : smoothDomain W),
          P i (⟨P j ψ, pres j ψ⟩ : smoothDomain W)
            = P j (⟨P i ψ, pres i ψ⟩ : smoothDomain W)) ∧
      (∀ i : Fin 3, P i (smoothVacuum W) = 0) ∧
      (∀ (a : Space4) (ψ : smoothDomain W),
        W.U ⟨a, 1⟩ (ψ : W.H) ∈ smoothDomain W) ∧
      (∀ (a : Space4) (j : Fin 3) (ψ : smoothDomain W),
        P j (⟨W.U ⟨a, 1⟩ (ψ : W.H), smoothDomain_invariant W a ψ.2⟩ : smoothDomain W)
          = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (P j ψ)) :=
  ⟨smoothMomentum W, smoothMomentum_range W, smoothMomentum_symm W,
    smoothMomentum_generator W, fun _ => smoothMomentum_commute W,
    smoothMomentum_vacuum W, fun a ψ => smoothDomain_invariant W a ψ.2,
    smoothMomentum_commute_translation W⟩

end Judge.DeepMindSmoothDomain
