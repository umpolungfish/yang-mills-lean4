module

import Mathlib
import Judge.DeepMindBridges

/-!
# Bridge 6: spatial momentum fields from the Poincaré representation

`WightmanQFT4DStrict` carries a unitary representation `U` of the Poincaré
group `Poincare4 = ℝ⁴ ⋊ O(1,3)` with continuous translations (`U_trans_cont`)
and invariant vacuum (`U_vac`). This file constructs DeepMind's spatial
momentum fields from `U` by the strong-derivative route:

* `momDomain W`: the states `ψ` on which, for every spatial axis `i`, the
  difference quotient `s ↦ s⁻¹ (U(⟨eᵢ s, 1⟩) ψ - ψ)` converges strongly as
  `s → 0` (two-sided). This is a `ℂ`-submodule containing the vacuum.
* `momMap W i`: the derivative value, twisted by `-i` so that DeepMind's
  generator law `HasDerivAt (fun s => U (spatialTrans i s) ψ) (i • P i ψ) 0`
  holds verbatim (`momMap_generator`).
* `momSkew`: the strong derivative of a unitary representation is
  skew-symmetric, proved pointwise from unitarity alone (the inner product
  `⟪U(g)ψ, U(g)φ⟫` is constant along the group, its difference quotient is
  identically zero, and the quotient splits into the two one-sided
  derivatives). The `-i` twist turns skew into DeepMind's required symmetry
  (`momMap_symm`).
* `momMap_vacuum`: the vacuum is annihilated (`U_vac` plus uniqueness of the
  strong derivative).
* `dmMomentumFields_strict`: DeepMind's momentum field package — generator
  law, symmetry, vacuum annihilation — for the pair
  `(momDomain W, momMap W)`, unconditionally.

The `spatialTrans i s` translation vector is the `Space4 = Fin 4 → ℝ` vector
vanishing except at coordinate `Fin.succ i`, matching DeepMind's
`spatialVec i s` (whose coordinate form is `ofCoords (Pi.single (Fin.succ i) s)`).

Still open: density of `momDomain W`, domain preservation `P i ψ ∈ D`, and
the joint domain unifying `momDomain W` with `hamDomainOf W`.
-/

namespace Judge.DeepMindPoincare

open scoped InnerProductSpace Topology
open YangMills

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-- Spatial shift vector `eᵢ s` on `Space4 = Fin 4 → ℝ` (axis `Fin.succ i`). -/
def spaceShift (i : Fin 3) (s : ℝ) : Space4 := fun j => if j = Fin.succ i then s else 0

/-- Pure spatial translation `(eᵢ s, 1)` in `Poincare4`. -/
def spatialTrans (i : Fin 3) (s : ℝ) : Poincare4 := ⟨spaceShift i s, 1⟩

theorem spatialTrans_zero (i : Fin 3) : spatialTrans i 0 = 1 := by
  ext : 1
  · funext j
    by_cases h : j = Fin.succ i
    · simp only [spatialTrans, spaceShift, if_pos h]
      rfl
    · simp only [spatialTrans, spaceShift, if_neg h]
      rfl
  · rfl

/-- The spatial difference quotient of `U` along axis `i`. -/
noncomputable def momQ (i : Fin 3) (ψ : W.H) (s : ℝ) : W.H :=
  ((s : ℂ)⁻¹) • (W.U (spatialTrans i s) ψ - ψ)

/-- `ψ` admits a strong two-sided derivative of `U` along spatial axis `i`. -/
def IsMomPair (i : Fin 3) (ψ v : W.H) : Prop :=
  Filter.Tendsto (momQ W i ψ) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds v)

/-- The difference quotient is additive in the state. -/
theorem isMomPair_add {i : Fin 3} {ψ φ v w : W.H}
    (hψ : IsMomPair W i ψ v) (hφ : IsMomPair W i φ w) :
    IsMomPair W i (ψ + φ) (v + w) := by
  have hab : ∀ s : ℝ,
      ((W.U (spatialTrans i s) ψ + W.U (spatialTrans i s) φ) - (ψ + φ))
      = (W.U (spatialTrans i s) ψ - ψ) + (W.U (spatialTrans i s) φ - φ) :=
    fun s => by abel
  have hpt : ∀ s : ℝ, momQ W i (ψ + φ) s = momQ W i ψ s + momQ W i φ s := by
    intro s
    simp only [momQ, map_add]
    rw [hab s, smul_add]
  show Filter.Tendsto (momQ W i (ψ + φ)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (v + w))
  refine (hψ.add hφ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [hpt s]

/-- The difference quotient is homogeneous in the state. -/
theorem isMomPair_smul (i : Fin 3) (c : ℂ) {ψ v : W.H} (h : IsMomPair W i ψ v) :
    IsMomPair W i (c • ψ) (c • v) := by
  have hpt : ∀ s : ℝ, momQ W i (c • ψ) s = c • momQ W i ψ s := by
    intro s
    simp only [momQ, map_smul]
    module
  show Filter.Tendsto (momQ W i (c • ψ)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (c • v))
  refine (h.const_smul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [hpt s]

/-- The states admitting strong spatial derivatives on every axis form a
`ℂ`-submodule. -/
noncomputable def momDomain : Submodule ℂ W.H where
  carrier := {ψ | ∀ i : Fin 3, ∃ v, IsMomPair W i ψ v}
  zero_mem' := fun i => ⟨0, by
    show Filter.Tendsto (momQ W i (0 : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : W.H))
    have hfun : ∀ s : ℝ, momQ W i (0 : W.H) s = (0 : W.H) := fun s => by
      simp only [momQ, map_zero, sub_zero, smul_zero]
    exact (tendsto_const_nhds (x := (0 : W.H))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [hfun s])⟩
  add_mem' := by
    intro ψ φ hψ hφ i
    obtain ⟨v, hv⟩ := hψ i
    obtain ⟨w, hw⟩ := hφ i
    exact ⟨v + w, isMomPair_add W hv hw⟩
  smul_mem' := by
    intro c ψ hψ i
    obtain ⟨v, hv⟩ := hψ i
    exact ⟨c • v, isMomPair_smul W i c hv⟩

/-- The vacuum belongs to the momentum domain. -/
theorem momDomain_vac_mem : W.Ω_phys ∈ momDomain W := by
  intro i
  refine ⟨0, ?_⟩
  show Filter.Tendsto (momQ W i W.Ω_phys) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : W.H))
  have hfun : ∀ s : ℝ, momQ W i W.Ω_phys s = (0 : W.H) := fun s => by
    rw [momQ, W.U_vac (spatialTrans i s), sub_self, smul_zero]
  exact (tendsto_const_nhds (x := (0 : W.H))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [hfun s])

/-- Uniqueness of the strong derivative. -/
theorem isMomPair_unique {i : Fin 3} {ψ v w : W.H}
    (h1 : IsMomPair W i ψ v) (h2 : IsMomPair W i ψ w) : v = w :=
  tendsto_nhds_unique h1 h2

/-- **Bridge to DeepMind's `HasDerivAt` law.** The strong derivative along
`spatialTrans i` is the ordinary derivative at `0`. -/
theorem isMomPair_hasDerivAt {i : Fin 3} {ψ v : W.H} (h : IsMomPair W i ψ v) :
    HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) ψ) v 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [slope_def_module, sub_zero]
  have h0 : W.U (spatialTrans i 0) ψ = ψ := by
    rw [spatialTrans_zero, W.U_one]
    rfl
  rw [h0, momQ, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact (RCLike.ofReal_inv s).symm

/-- The spatial momentum field along axis `i`: the strong derivative,
twisted by `-i`. -/
noncomputable def momMap (i : Fin 3) : momDomain W →ₗ[ℂ] W.H where
  toFun ψ := (-Complex.I) • Classical.choose (ψ.2 i)
  map_add' := by
    intro ψ φ
    have h1 : IsMomPair W i ((↑ψ + ↑φ : W.H))
        (Classical.choose (((momDomain W).add_mem ψ.2 φ.2) i)) :=
      Classical.choose_spec (((momDomain W).add_mem ψ.2 φ.2) i)
    have hsum := isMomPair_add W (Classical.choose_spec (ψ.2 i))
      (Classical.choose_spec (φ.2 i))
    have key : Classical.choose (((momDomain W).add_mem ψ.2 φ.2) i)
        = Classical.choose (ψ.2 i) + Classical.choose (φ.2 i) :=
      isMomPair_unique W h1 hsum
    show ((-Complex.I) • Classical.choose (((momDomain W).add_mem ψ.2 φ.2) i) : W.H)
        = ((-Complex.I) • Classical.choose (ψ.2 i)
          + (-Complex.I) • Classical.choose (φ.2 i) : W.H)
    rw [key, smul_add]
  map_smul' := by
    intro c ψ
    have h1 : IsMomPair W i (c • (ψ : W.H))
        (Classical.choose (((momDomain W).smul_mem c ψ.2) i)) :=
      Classical.choose_spec (((momDomain W).smul_mem c ψ.2) i)
    have hsm := isMomPair_smul W i c (Classical.choose_spec (ψ.2 i))
    have key : Classical.choose (((momDomain W).smul_mem c ψ.2) i)
        = c • Classical.choose (ψ.2 i) :=
      isMomPair_unique W h1 hsm
    show ((-Complex.I) • Classical.choose (((momDomain W).smul_mem c ψ.2) i) : W.H)
        = ((c : ℂ) • ((-Complex.I) • Classical.choose (ψ.2 i)) : W.H)
    rw [key, smul_comm]

/-- **Skew-symmetry of the spatial generator.** The strong derivative of a
unitary representation is skew: `⟪Aψ, φ⟫ + ⟪ψ, Aφ⟫ = 0`. The inner product
`⟪U(g)ψ, U(g)φ⟫` is constant along the group, so its difference quotient is
identically zero; splitting that quotient into the two one-sided derivatives
gives the identity. -/
theorem momSkew (i : Fin 3) (ψ φ : momDomain W) :
    ⟪Classical.choose (ψ.2 i), (φ : W.H)⟫_ℂ
      + ⟪(ψ : W.H), Classical.choose (φ.2 i)⟫_ℂ = (0 : ℂ) := by
  have htψ : Filter.Tendsto (momQ W i (ψ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose (ψ.2 i))) := Classical.choose_spec (ψ.2 i)
  have htφ : Filter.Tendsto (momQ W i (φ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose (φ.2 i))) := Classical.choose_spec (φ.2 i)
  have h0φ : W.U (spatialTrans i 0) (φ : W.H) = (φ : W.H) := by
    rw [spatialTrans_zero, W.U_one]
    rfl
  have hUφ : Filter.Tendsto (fun s : ℝ => W.U (spatialTrans i s) (φ : W.H))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (φ : W.H)) := by
    have hc := (isMomPair_hasDerivAt W (Classical.choose_spec (φ.2 i))).continuousAt.tendsto
    rw [h0φ] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hG : ∀ s : ℝ, ⟪W.U (spatialTrans i s) (ψ : W.H),
      W.U (spatialTrans i s) (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), (φ : W.H)⟫_ℂ :=
    fun s => W.U_unitary _ _ _
  have hzero : Filter.Tendsto
      (fun s : ℝ => ((s : ℂ)⁻¹) •
        (⟪W.U (spatialTrans i s) (ψ : W.H), W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
          - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : ℂ)) := by
    have heq : (fun s : ℝ => ((s : ℂ)⁻¹) •
          (⟪W.U (spatialTrans i s) (ψ : W.H), W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
            - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ))
        = fun _ : ℝ => (0 : ℂ) := by
      funext s
      rw [hG s, sub_self, smul_zero]
    rw [heq]
    exact tendsto_const_nhds
  have hdec : ∀ s : ℝ, ((s : ℂ)⁻¹) •
        (⟪W.U (spatialTrans i s) (ψ : W.H), W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
          - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ)
      = ⟪momQ W i (ψ : W.H) s, W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), momQ W i (φ : W.H) s⟫_ℂ := by
    intro s
    simp only [momQ, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    have hconj : (starRingEnd ℂ) ((s : ℂ)⁻¹) = ((s : ℂ)⁻¹) := by
      simp [Complex.conj_ofReal, map_inv₀]
    rw [hconj, smul_eq_mul]
    ring
  have hsplit : Filter.Tendsto
      (fun s : ℝ => ⟪momQ W i (ψ : W.H) s, W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), momQ W i (φ : W.H) s⟫_ℂ)
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (⟪Classical.choose (ψ.2 i), (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), Classical.choose (φ.2 i)⟫_ℂ)) := by
    have t1 : Filter.Tendsto
        (fun s : ℝ => ⟪momQ W i (ψ : W.H) s, W.U (spatialTrans i s) (φ : W.H)⟫_ℂ)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (⟪Classical.choose (ψ.2 i), (φ : W.H)⟫_ℂ)) :=
      htψ.inner hUφ
    have t2 : Filter.Tendsto
        (fun s : ℝ => ⟪(ψ : W.H), momQ W i (φ : W.H) s⟫_ℂ)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (⟪(ψ : W.H), Classical.choose (φ.2 i)⟫_ℂ)) :=
      tendsto_const_nhds.inner htφ
    exact t1.add t2
  have hrhs : Filter.Tendsto
      (fun s : ℝ => ⟪momQ W i (ψ : W.H) s, W.U (spatialTrans i s) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), momQ W i (φ : W.H) s⟫_ℂ)
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : ℂ)) :=
    hzero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [hdec s])
  exact (tendsto_nhds_unique hsplit hrhs)

/-- **DeepMind's generator law.** `momMap W i` is the `-i`-twisted strong
derivative of `U` along the spatial axis `i`. -/
theorem momMap_generator (i : Fin 3) (ψ : momDomain W) :
    HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
      (Complex.I • momMap W i ψ) 0 := by
  obtain ⟨v, hv⟩ := ψ.2 i
  have hval : (Complex.I • momMap W i ψ : W.H) = v := by
    have hch : Classical.choose (ψ.2 i) = v :=
      isMomPair_unique W (Classical.choose_spec (ψ.2 i)) hv
    show (Complex.I • ((-Complex.I) • Classical.choose (ψ.2 i)) : W.H) = v
    rw [hch, smul_smul]
    have hmul : (Complex.I * (-Complex.I) : ℂ) = 1 := by
      rw [mul_neg, Complex.I_mul_I]
      norm_num
    rw [hmul, one_smul]
  rw [hval]
  exact isMomPair_hasDerivAt W hv

/-- **DeepMind's symmetry field.** The `-i` twist of the skew generator is
symmetric. -/
theorem momMap_symm (i : Fin 3) (ψ φ : momDomain W) :
    ⟪momMap W i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), momMap W i φ⟫_ℂ := by
  have hskew := momSkew W i ψ φ
  have hX : ⟪Classical.choose (ψ.2 i), (φ : W.H)⟫_ℂ
      = -⟪(ψ : W.H), Classical.choose (φ.2 i)⟫_ℂ :=
    eq_neg_of_add_eq_zero_left hskew
  have hconjI : (starRingEnd ℂ) (-Complex.I) = Complex.I := by
    simp
  show ⟪(-Complex.I) • Classical.choose (ψ.2 i), (φ : W.H)⟫_ℂ
      = ⟪(ψ : W.H), (-Complex.I) • Classical.choose (φ.2 i)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hX, hconjI]
  ring

/-- **DeepMind's vacuum annihilation field.** The spatial momentum
annihilates the vacuum, from `U_vac` and uniqueness of the strong
derivative. -/
theorem momMap_vacuum (i : Fin 3) (Ωdom : momDomain W)
    (hΩ : (Ωdom : W.H) = W.Ω_phys) : momMap W i Ωdom = 0 := by
  obtain ⟨v, hv⟩ := Ωdom.2 i
  have hv0 : IsMomPair W i (Ωdom : W.H) 0 := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [momQ, hΩ, W.U_vac (spatialTrans i s), sub_self, smul_zero]
  have hvz : v = 0 := isMomPair_unique W hv hv0
  have hch : Classical.choose (Ωdom.2 i) = v :=
    isMomPair_unique W (Classical.choose_spec (Ωdom.2 i)) hv
  show ((-Complex.I) • Classical.choose (Ωdom.2 i) : W.H) = 0
  rw [hch, hvz]
  simp

/-- **Bridge 6 (DeepMind momentum field package, unconditional).** DeepMind's
`momentum_generator`, `momentum_symmetric`, and `momentum_vacuum` fields hold
for the pair `(momDomain W, momMap W)` built from the Poincaré
representation `W.U` of the reconstructed theory. Domain density and domain
preservation remain open; the temporal field is Bridge 5's `hamiltonianMap`
on `hamDomainOf W`. -/
theorem dmMomentumFields_strict :
    ∃ P : Fin 3 → (momDomain W →ₗ[ℂ] W.H),
      (∀ (i : Fin 3) (ψ : momDomain W),
        HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
          (Complex.I • P i ψ) 0) ∧
      (∀ (i : Fin 3) (ψ φ : momDomain W),
        ⟪P i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), P i φ⟫_ℂ) ∧
      (∀ i : Fin 3,
        P i ⟨W.Ω_phys, momDomain_vac_mem W⟩ = 0) :=
  ⟨momMap W, momMap_generator W, momMap_symm W,
    fun i => momMap_vacuum W i ⟨W.Ω_phys, momDomain_vac_mem W⟩ rfl⟩

end Judge.DeepMindPoincare
