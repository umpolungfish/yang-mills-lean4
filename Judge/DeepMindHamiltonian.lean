module

import Mathlib
import Judge.DeepMindPoincare
import Judge.DeepMindInvariance
import Judge.DeepMindSmoothDomain

/-!
# Bridge 10: the Hamiltonian from time translations, and the four-field smooth domain

DeepMind's `WightmanQuantumYangMills` (PR #7636) carries four translation
generators on one dense domain: the Hamiltonian `H` and three momentum fields
`P i`. Bridge 6 built the momentum fields from the spatial part of the
Poincare representation `W.U`; the temporal part of the same representation
supplies the Hamiltonian by the identical construction. DeepMind's
`hamiltonian_generator` field is stated through the time translation of the
Poincare group, and `WightmanQFT4DStrict` represents the full group `U`:
`Poincare4` contains the pure time translations `poincareTimeTrans t`, so the
raw derivative of `t ↦ W.U (timeTrans t) ψ` exists on a `ℂ`-submodule
`timeDomain W`, the twist `Complex.I` produces DeepMind's sign convention
(`d/dt = -i · H`, against `d/ds = +i · P` for the spatial axes), symmetry
follows from unitarity exactly as in Bridge 6's `momSkew`, and the vacuum is
annihilated by `U_vac`.

On top of both first-order domains the file builds one common smooth domain:

    `baseDomain W = momDomain W ⊓ timeDomain W`,
    `fullTower W 0 = baseDomain W`,
    `fullTower W (n+1) = baseDomain W ⊓ (images of all three momentum fields
      at level n) ⊓ (image of the time field at level n)`,
    `fullDomain W = ⨅ n, fullTower W n`.

Unconditionally on `fullDomain W`:

* `fullDomain_invariant`: invariant under every spacetime translation
  `W.U ⟨a, 1⟩` (induction through Bridge 8's `momDomain_invariant`,
  `momMap_commute_translation` and their time analogues).
* `fullMomentum_mem`, `fullTime_mem`: all four fields preserve the domain
  (`momentum_domain_invariant` and `hamiltonian_domain_invariant`).
* `fullMomentum_commute`: `[P i, P j] = 0` (Bridge 9's theorem, restricted).
* `fullHamiltonian_momentum_commute`: `[H, P i] = 0`
  (`hamiltonian_momentum_commute`). The proof mirrors Bridge 9's commutator:
  the pointwise identity `timeMap (momQ i ψ s) = momQ i (timeMap ψ) s` holds
  by pure linearity of the spatial slices, a sequence extracted from the
  punctured limit together with the closedness theorem `isHamPair_of_tendsto`
  forces the mixed derivatives of `ψ` to agree, and uniqueness of the strong
  derivative gives the field identity.
* `dmFullFields` packages every field requirement DeepMind states for the
  four generators on one domain: linearity, symmetry, both Stone laws,
  preservation of the domain, both commutativities, vacuum membership and
  annihilation, translation invariance, and commutation with translations.

Still open at the reconstruction level: density of `fullDomain W`, DeepMind's
`vacuum_unique` for the time-translation Hamiltonian (the kernel characterization
`ker H ∩ D = ℂΩ` needs a decay estimate for the Minkowski time-translation
unitaries, which the reconstruction supplies only for the Euclidean semigroup
`T_E`), and the full light-cone spectral condition for non-vacuum states.
-/

namespace Judge.DeepMindHamiltonian

open scoped InnerProductSpace Topology
open Filter YangMills
open Judge.DeepMindPoincare Judge.DeepMindInvariance Judge.DeepMindSmoothDomain

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-! ### Time translations -/

/-- Time shift vector `t e₀` on `Space4 = Fin 4 → ℝ` (coordinate `0`),
matching DeepMind's `vec4 t 0 0 0`. -/
def timeShift (t : ℝ) : Space4 := fun j => if j = 0 then t else 0

/-- Pure time translation `(t e₀, 1)` in `Poincare4`, matching DeepMind's
`PoincareGroup.ofTranslation (vec4 t 0 0 0)`. -/
def timeTrans (t : ℝ) : Poincare4 := ⟨timeShift t, 1⟩

theorem timeTrans_zero : timeTrans 0 = 1 := by
  ext : 1
  · funext j
    by_cases h : j = 0
    · simp only [timeTrans, timeShift, if_pos h]
      rfl
    · simp only [timeTrans, timeShift, if_neg h]
      rfl
  · rfl

theorem timeTrans_mul (s t : ℝ) :
    timeTrans (s + t) = timeTrans s * timeTrans t := by
  have hun : ∀ g h : Poincare4,
      (g * h).trans = g.trans + Matrix.mulVec g.lorentz.1 h.trans := fun _ _ => rfl
  ext : 1
  · rw [hun]
    simp only [timeTrans]
    rw [one_lorentz_mulVec]
    funext j
    by_cases hj : j = 0
    · simp [timeShift, hj]
    · simp [timeShift, hj]
  · show (1 : LorentzMatrix4) = (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
    rw [one_mul]

/-- Spacetime translations commute in `Poincare4`. -/
theorem timeTrans_mul_comm (t : ℝ) (a : Space4) :
    timeTrans t * ⟨a, 1⟩ = ⟨a, 1⟩ * timeTrans t := by
  have hun : ∀ g h : Poincare4,
      (g * h).trans = g.trans + Matrix.mulVec g.lorentz.1 h.trans := fun _ _ => rfl
  ext : 1
  · rw [hun, hun]
    simp only [timeTrans]
    rw [one_lorentz_mulVec, one_lorentz_mulVec]
    funext k
    simp [timeShift]
    ring
  · show (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
        = (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
    rfl

theorem U_timeTrans_add (s t : ℝ) (x : W.H) :
    W.U (timeTrans (s + t)) x
      = W.U (timeTrans s) (W.U (timeTrans t) x) := by
  rw [← ContinuousLinearMap.comp_apply, ← W.U_mul, timeTrans_mul]

/-! ### The time difference quotient and its calculus -/

/-- The time difference quotient of `U`. -/
noncomputable def hamQ (ψ : W.H) (t : ℝ) : W.H :=
  ((t : ℂ)⁻¹) • (W.U (timeTrans t) ψ - ψ)

/-- `ψ` admits a strong two-sided derivative of `U` along the time axis. -/
def IsHamPair (ψ v : W.H) : Prop :=
  Filter.Tendsto (hamQ W ψ) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds v)

/-- The time difference quotient is additive in the state. -/
theorem isHamPair_add {ψ φ v w : W.H}
    (hψ : IsHamPair W ψ v) (hφ : IsHamPair W φ w) :
    IsHamPair W (ψ + φ) (v + w) := by
  have hab : ∀ t : ℝ,
      ((W.U (timeTrans t) ψ + W.U (timeTrans t) φ) - (ψ + φ))
      = (W.U (timeTrans t) ψ - ψ) + (W.U (timeTrans t) φ - φ) :=
    fun t => by abel
  have hpt : ∀ t : ℝ, hamQ W (ψ + φ) t = hamQ W ψ t + hamQ W φ t := by
    intro t
    simp only [hamQ, map_add]
    rw [hab t, smul_add]
  show Filter.Tendsto (hamQ W (ψ + φ)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (v + w))
  refine (hψ.add hφ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [hpt t]

/-- The time difference quotient is homogeneous in the state. -/
theorem isHamPair_smul (c : ℂ) {ψ v : W.H} (h : IsHamPair W ψ v) :
    IsHamPair W (c • ψ) (c • v) := by
  have hpt : ∀ t : ℝ, hamQ W (c • ψ) t = c • hamQ W ψ t := by
    intro t
    simp only [hamQ, map_smul]
    module
  show Filter.Tendsto (hamQ W (c • ψ)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (c • v))
  refine (h.const_smul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [hpt t]

/-- The states admitting strong time derivatives form a `ℂ`-submodule. -/
noncomputable def timeDomain : Submodule ℂ W.H where
  carrier := {ψ | ∃ v, IsHamPair W ψ v}
  zero_mem' := ⟨0, by
    show Filter.Tendsto (hamQ W (0 : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : W.H))
    have hfun : ∀ t : ℝ, hamQ W (0 : W.H) t = (0 : W.H) := fun t => by
      simp only [hamQ, map_zero, sub_zero, smul_zero]
    exact (tendsto_const_nhds (x := (0 : W.H))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [hfun t])⟩
  add_mem' := by
    intro ψ φ hψ hφ
    obtain ⟨v, hv⟩ := hψ
    obtain ⟨w, hw⟩ := hφ
    exact ⟨v + w, isHamPair_add W hv hw⟩
  smul_mem' := by
    intro c ψ hψ
    obtain ⟨v, hv⟩ := hψ
    exact ⟨c • v, isHamPair_smul W c hv⟩

/-- The vacuum belongs to the time domain. -/
theorem timeDomain_vac_mem : W.Ω_phys ∈ timeDomain W := by
  refine ⟨0, ?_⟩
  show Filter.Tendsto (hamQ W W.Ω_phys) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : W.H))
  have hfun : ∀ t : ℝ, hamQ W W.Ω_phys t = (0 : W.H) := fun t => by
    rw [hamQ, W.U_vac (timeTrans t), sub_self, smul_zero]
  exact (tendsto_const_nhds (x := (0 : W.H))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [hfun t])

/-- Uniqueness of the strong time derivative. -/
theorem isHamPair_unique {ψ v w : W.H}
    (h1 : IsHamPair W ψ v) (h2 : IsHamPair W ψ w) : v = w :=
  tendsto_nhds_unique h1 h2

/-- The strong time derivative is the ordinary derivative at `0`. -/
theorem isHamPair_hasDerivAt {ψ v : W.H} (h : IsHamPair W ψ v) :
    HasDerivAt (fun t : ℝ => W.U (timeTrans t) ψ) v 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [slope_def_module, sub_zero]
  have h0 : W.U (timeTrans 0) ψ = ψ := by
    rw [timeTrans_zero, W.U_one]
    rfl
  rw [h0, hamQ, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact (RCLike.ofReal_inv t).symm

/-- The temporal generator field: the strong time derivative, twisted by
`+i` (DeepMind's convention `d/dt = -i · H`). -/
noncomputable def timeMap : timeDomain W →ₗ[ℂ] W.H where
  toFun ψ := Complex.I • Classical.choose ψ.2
  map_add' := by
    intro ψ φ
    have h1 : IsHamPair W ((↑ψ + ↑φ : W.H))
        (Classical.choose ((timeDomain W).add_mem ψ.2 φ.2)) :=
      Classical.choose_spec ((timeDomain W).add_mem ψ.2 φ.2)
    have hsum := isHamPair_add W (Classical.choose_spec ψ.2)
      (Classical.choose_spec φ.2)
    have key : Classical.choose ((timeDomain W).add_mem ψ.2 φ.2)
        = Classical.choose ψ.2 + Classical.choose φ.2 :=
      isHamPair_unique W h1 hsum
    show ((Complex.I) • Classical.choose ((timeDomain W).add_mem ψ.2 φ.2) : W.H)
        = ((Complex.I) • Classical.choose ψ.2
          + (Complex.I) • Classical.choose φ.2 : W.H)
    rw [key, smul_add]
  map_smul' := by
    intro c ψ
    have h1 : IsHamPair W (c • (ψ : W.H))
        (Classical.choose ((timeDomain W).smul_mem c ψ.2)) :=
      Classical.choose_spec ((timeDomain W).smul_mem c ψ.2)
    have hsm := isHamPair_smul W c (Classical.choose_spec ψ.2)
    have key : Classical.choose ((timeDomain W).smul_mem c ψ.2)
        = c • Classical.choose ψ.2 :=
      isHamPair_unique W h1 hsm
    show ((Complex.I) • Classical.choose ((timeDomain W).smul_mem c ψ.2) : W.H)
        = ((c : ℂ) • ((Complex.I) • Classical.choose ψ.2) : W.H)
    rw [key, smul_comm]

/-- **Skew-symmetry of the temporal generator.** The strong derivative of a
unitary representation is skew: `⟪Aψ, φ⟫ + ⟪ψ, Aφ⟫ = 0`. -/
theorem timeSkew (ψ φ : timeDomain W) :
    ⟪Classical.choose ψ.2, (φ : W.H)⟫_ℂ
      + ⟪(ψ : W.H), Classical.choose φ.2⟫_ℂ = (0 : ℂ) := by
  have htψ : Filter.Tendsto (hamQ W (ψ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose ψ.2)) := Classical.choose_spec ψ.2
  have htφ : Filter.Tendsto (hamQ W (φ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose φ.2)) := Classical.choose_spec φ.2
  have h0φ : W.U (timeTrans 0) (φ : W.H) = (φ : W.H) := by
    rw [timeTrans_zero, W.U_one]
    rfl
  have hUφ : Filter.Tendsto (fun t : ℝ => W.U (timeTrans t) (φ : W.H))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (φ : W.H)) := by
    have hc := (isHamPair_hasDerivAt W (Classical.choose_spec φ.2)).continuousAt.tendsto
    rw [h0φ] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hG : ∀ t : ℝ, ⟪W.U (timeTrans t) (ψ : W.H),
      W.U (timeTrans t) (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), (φ : W.H)⟫_ℂ :=
    fun t => W.U_unitary _ _ _
  have hzero : Filter.Tendsto
      (fun t : ℝ => ((t : ℂ)⁻¹) •
        (⟪W.U (timeTrans t) (ψ : W.H), W.U (timeTrans t) (φ : W.H)⟫_ℂ
          - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : ℂ)) := by
    have heq : (fun t : ℝ => ((t : ℂ)⁻¹) •
          (⟪W.U (timeTrans t) (ψ : W.H), W.U (timeTrans t) (φ : W.H)⟫_ℂ
            - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ))
        = fun _ : ℝ => (0 : ℂ) := by
      funext t
      rw [hG t, sub_self, smul_zero]
    rw [heq]
    exact tendsto_const_nhds
  have hdec : ∀ t : ℝ, ((t : ℂ)⁻¹) •
        (⟪W.U (timeTrans t) (ψ : W.H), W.U (timeTrans t) (φ : W.H)⟫_ℂ
          - ⟪(ψ : W.H), (φ : W.H)⟫_ℂ)
      = ⟪hamQ W (ψ : W.H) t, W.U (timeTrans t) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), hamQ W (φ : W.H) t⟫_ℂ := by
    intro t
    simp only [hamQ, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    have hconj : (starRingEnd ℂ) ((t : ℂ)⁻¹) = ((t : ℂ)⁻¹) := by
      simp [Complex.conj_ofReal, map_inv₀]
    rw [hconj, smul_eq_mul]
    ring
  have hsplit : Filter.Tendsto
      (fun t : ℝ => ⟪hamQ W (ψ : W.H) t, W.U (timeTrans t) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), hamQ W (φ : W.H) t⟫_ℂ)
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (⟪Classical.choose ψ.2, (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), Classical.choose φ.2⟫_ℂ)) := by
    have t1 : Filter.Tendsto
        (fun t : ℝ => ⟪hamQ W (ψ : W.H) t, W.U (timeTrans t) (φ : W.H)⟫_ℂ)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (⟪Classical.choose ψ.2, (φ : W.H)⟫_ℂ)) :=
      htψ.inner hUφ
    have t2 : Filter.Tendsto
        (fun t : ℝ => ⟪(ψ : W.H), hamQ W (φ : W.H) t⟫_ℂ)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (⟪(ψ : W.H), Classical.choose φ.2⟫_ℂ)) :=
      tendsto_const_nhds.inner htφ
    exact t1.add t2
  have hrhs : Filter.Tendsto
      (fun t : ℝ => ⟪hamQ W (ψ : W.H) t, W.U (timeTrans t) (φ : W.H)⟫_ℂ
        + ⟪(ψ : W.H), hamQ W (φ : W.H) t⟫_ℂ)
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (0 : ℂ)) :=
    hzero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [hdec t])
  exact (tendsto_nhds_unique hsplit hrhs)

/-- **DeepMind's `hamiltonian_generator` law.** `timeMap W` is the `+i`-twisted
strong derivative of `U` along the time axis, so the derivative carries the
`-i` factor DeepMind states. -/
theorem timeMap_generator (ψ : timeDomain W) :
    HasDerivAt (fun t : ℝ => W.U (timeTrans t) (ψ : W.H))
      ((-Complex.I) • timeMap W ψ) 0 := by
  obtain ⟨v, hv⟩ := ψ.2
  have hval : ((-Complex.I) • timeMap W ψ : W.H) = v := by
    have hch : Classical.choose ψ.2 = v :=
      isHamPair_unique W (Classical.choose_spec ψ.2) hv
    show (((-Complex.I)) • ((Complex.I) • Classical.choose ψ.2) : W.H) = v
    rw [hch, smul_smul]
    have hmul : ((-Complex.I) * Complex.I : ℂ) = 1 := by
      rw [neg_mul, Complex.I_mul_I]
      norm_num
    rw [hmul, one_smul]
  rw [hval]
  exact isHamPair_hasDerivAt W hv

/-- **DeepMind's `hamiltonian_symmetric` field.** The `+i` twist of the skew
temporal generator is symmetric. -/
theorem timeMap_symm (ψ φ : timeDomain W) :
    ⟪timeMap W ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), timeMap W φ⟫_ℂ := by
  have hskew := timeSkew W ψ φ
  have hX : ⟪Classical.choose ψ.2, (φ : W.H)⟫_ℂ
      = -⟪(ψ : W.H), Classical.choose φ.2⟫_ℂ :=
    eq_neg_of_add_eq_zero_left hskew
  have hconjI : (starRingEnd ℂ) Complex.I = -Complex.I := by
    simp
  show ⟪(Complex.I) • Classical.choose ψ.2, (φ : W.H)⟫_ℂ
      = ⟪(ψ : W.H), (Complex.I) • Classical.choose φ.2⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hX, hconjI]
  ring

/-- **DeepMind's `hamiltonian_vacuum` field.** The temporal generator
annihilates the vacuum, from `U_vac` and uniqueness of the strong
derivative. -/
theorem timeMap_vacuum (Ωdom : timeDomain W)
    (hΩ : (Ωdom : W.H) = W.Ω_phys) : timeMap W Ωdom = 0 := by
  obtain ⟨v, hv⟩ := Ωdom.2
  have hv0 : IsHamPair W (Ωdom : W.H) 0 := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [hamQ, hΩ, W.U_vac (timeTrans t), sub_self, smul_zero]
  have hvz : v = 0 := isHamPair_unique W hv hv0
  have hch : Classical.choose Ωdom.2 = v :=
    isHamPair_unique W (Classical.choose_spec Ωdom.2) hv
  show ((Complex.I) • Classical.choose Ωdom.2 : W.H) = 0
  rw [hch, hvz]
  simp

/-! ### Invariance of the time domain under translations -/

/-- The difference quotient of a translated state is the translate of the
difference quotient. -/
theorem hamQ_translation (a : Space4) (x : W.H) (t : ℝ) :
    hamQ W (W.U ⟨a, 1⟩ x) t = W.U ⟨a, 1⟩ (hamQ W x t) := by
  show ((t : ℂ)⁻¹) • (W.U (timeTrans t) (W.U ⟨a, 1⟩ x) - W.U ⟨a, 1⟩ x)
      = W.U ⟨a, 1⟩ (((t : ℂ)⁻¹) • (W.U (timeTrans t) x - x))
  rw [map_smul, map_sub, ← ContinuousLinearMap.comp_apply, ← W.U_mul,
    timeTrans_mul_comm, W.U_mul, ContinuousLinearMap.comp_apply]

/-- A translated time-domain state is a time pair with translated
derivative. -/
theorem isHamPair_translation (a : Space4) (ψ : timeDomain W) :
    IsHamPair W (W.U ⟨a, 1⟩ (ψ : W.H))
      (W.U ⟨a, 1⟩ (Classical.choose ψ.2)) := by
  have h1 : Filter.Tendsto (hamQ W (ψ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose ψ.2)) := Classical.choose_spec ψ.2
  have h2 : Filter.Tendsto
      (fun t : ℝ => W.U ⟨a, 1⟩ (hamQ W (ψ : W.H) t))
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (W.U ⟨a, 1⟩ (Classical.choose ψ.2))) :=
    ((W.U ⟨a, 1⟩ : W.H →L[ℂ] W.H).continuous.tendsto
      (Classical.choose ψ.2)).comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  exact (hamQ_translation W a (ψ : W.H) t).symm

/-- The time domain is invariant under every spacetime translation. -/
theorem timeDomain_invariant (a : Space4) (ψ : timeDomain W) :
    W.U ⟨a, 1⟩ (ψ : W.H) ∈ timeDomain W :=
  ⟨W.U ⟨a, 1⟩ (Classical.choose ψ.2), isHamPair_translation W a ψ⟩

/-- The temporal field commutes with the translations. -/
theorem timeMap_commute_translation (a : Space4) (ψ : timeDomain W) :
    timeMap W (⟨W.U ⟨a, 1⟩ (ψ : W.H), timeDomain_invariant W a ψ⟩ : timeDomain W)
      = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (timeMap W ψ) := by
  have hin : ∃ v, IsHamPair W (W.U ⟨a, 1⟩ (ψ : W.H)) v :=
    timeDomain_invariant W a ψ
  have hun : Classical.choose hin
      = W.U ⟨a, 1⟩ (Classical.choose ψ.2) :=
    isHamPair_unique W (Classical.choose_spec hin)
      (isHamPair_translation W a ψ)
  show ((Complex.I) • Classical.choose hin : W.H)
      = (W.U ⟨a, 1⟩ : W.H →L[ℂ] W.H)
        ((Complex.I) • Classical.choose ψ.2)
  rw [hun, ← ContinuousLinearMap.map_smul]

/-! ### Strong continuity and differentiability along the time axis -/

/-- Strong continuity of the representation along the time axis. -/
theorem continuous_U_timeTrans (ψ : W.H) :
    Continuous (fun t : ℝ => W.U (timeTrans t) ψ) := by
  have h1 : Continuous (fun t : ℝ => timeShift t) := by
    have heq : (fun t : ℝ => timeShift t)
        = fun (t : ℝ) (k : Fin 4) => (if k = 0 then (t : ℝ) else (0 : ℝ)) := rfl
    rw [heq]
    exact continuous_pi fun k => by
      by_cases hk : k = 0
      · simp only [hk, if_pos]; exact continuous_id
      · simp only [hk]; exact continuous_const
  exact (W.U_trans_cont ψ).comp h1

/-- The curve `t ↦ U(timeTrans t) ψ` is differentiable everywhere, with value
`U(timeTrans y) w` at `y` whenever `w` is the strong derivative at `0`. -/
theorem hasDerivAt_U_timeTrans {ψ w : W.H} (h : IsHamPair W ψ w) (y : ℝ) :
    HasDerivAt (fun u : ℝ => W.U (timeTrans u) ψ) (W.U (timeTrans y) w) y := by
  rw [hasDerivAt_iff_tendsto_slope]
  have htransport : Filter.Tendsto
      (fun u : ℝ => (W.U (timeTrans y) : W.H →L[ℂ] W.H) (hamQ W ψ (u - y)))
      (nhdsWithin y {y}ᶜ) (𝓝 (W.U (timeTrans y) w)) :=
    ((W.U (timeTrans y) : W.H →L[ℂ] W.H).continuous.tendsto _) |>.comp
      (h.comp (tendsto_sub_const_nhdsWithin y))
  refine htransport.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [slope_def_module]
  have hty : (W.U (timeTrans y) : W.H →L[ℂ] W.H) (W.U (timeTrans (u - y)) ψ)
      = W.U (timeTrans u) ψ := by
    rw [← ContinuousLinearMap.comp_apply, ← W.U_mul]
    congr 1
    rw [← timeTrans_mul y (u - y)]
    congr 1
    ring
  rw [hamQ, map_smul, map_sub, hty, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact (RCLike.ofReal_inv (u - y)).symm

/-- Fundamental theorem of calculus along the time axis: for a time pair,
`U(t) ψ - ψ` is the interval integral of the translated derivative. -/
theorem integral_U_timeTrans {ψ w : W.H} (h : IsHamPair W ψ w) (t : ℝ) :
    ∫ y in (0:ℝ)..t, W.U (timeTrans y) w = W.U (timeTrans t) ψ - ψ := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) t,
      HasDerivAt (fun u => W.U (timeTrans u) ψ) (W.U (timeTrans x) w) x :=
    fun x _ => hasDerivAt_U_timeTrans W h x
  have hint : IntervalIntegrable (fun y : ℝ => W.U (timeTrans y) w)
      MeasureTheory.volume (0:ℝ) t :=
    (continuous_U_timeTrans W w).intervalIntegrable _ _
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : W.U (timeTrans 0) ψ = ψ := by
    rw [timeTrans_zero, W.U_one]
    rfl
  rw [h0] at hid
  exact hid

/-! ### Closedness of the time domain under graph limits -/

/-- Closedness of the temporal generator: a strong limit of time-domain states
whose temporal images converge strongly again admits the time derivative,
with raw value `-i z` for image limit `z`. -/
theorem isHamPair_of_tendsto {x z : W.H} {χ : ℕ → timeDomain W}
    (hx : Filter.Tendsto (fun n => ((χ n : timeDomain W) : W.H)) Filter.atTop (𝓝 x))
    (hz : Filter.Tendsto (fun n => timeMap W (χ n)) Filter.atTop (𝓝 z)) :
    IsHamPair W x ((-Complex.I) • z) := by
  set v : W.H := (-Complex.I) • z with hvdef
  have hmap : ∀ n : ℕ, timeMap W (χ n) = Complex.I • Classical.choose ((χ n).2) :=
    fun _ => rfl
  have hvn : ∀ n : ℕ, Classical.choose ((χ n).2) = (-Complex.I) • timeMap W (χ n) := by
    intro n
    rw [hmap n, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hconv : Filter.Tendsto (fun n => Classical.choose ((χ n).2)) Filter.atTop (𝓝 v) := by
    have h2 : (fun n => Classical.choose ((χ n).2))
        = fun n => (-Complex.I) • timeMap W (χ n) := funext hvn
    rw [h2]
    simpa [hvdef] using hz.const_smul (-Complex.I)
  -- the limit identity: U(t) x - x = ∫₀..t U(y) v for every t
  have hident : ∀ t : ℝ, W.U (timeTrans t) x - x
      = ∫ y in (0:ℝ)..t, W.U (timeTrans y) v := by
    intro t
    have hIdn : ∀ n : ℕ, W.U (timeTrans t) ((χ n : timeDomain W) : W.H)
        - ((χ n : timeDomain W) : W.H)
        = ∫ y in (0:ℝ)..t, W.U (timeTrans y) (Classical.choose ((χ n).2)) :=
      fun n => (integral_U_timeTrans W (Classical.choose_spec ((χ n).2)) t).symm
    have hb : ∀ n : ℕ, ‖W.U (timeTrans t) x - x
        - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v‖
        ≤ 2 * ‖x - ((χ n : timeDomain W) : W.H)‖
          + |t| * ‖Classical.choose ((χ n).2) - v‖ := by
      intro n
      have hIsub : (∫ y in (0:ℝ)..t, W.U (timeTrans y) (Classical.choose ((χ n).2)))
          - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v
          = ∫ y in (0:ℝ)..t, (W.U (timeTrans y) (Classical.choose ((χ n).2))
              - W.U (timeTrans y) v) :=
        (intervalIntegral.integral_sub
          ((continuous_U_timeTrans W (Classical.choose ((χ n).2))).intervalIntegrable 0 t)
          ((continuous_U_timeTrans W v).intervalIntegrable 0 t)).symm
      have hvec : W.U (timeTrans t) x - x
          - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v
          = W.U (timeTrans t) (x - ((χ n : timeDomain W) : W.H))
            + (((χ n : timeDomain W) : W.H) - x)
            + (W.U (timeTrans t) ((χ n : timeDomain W) : W.H)
                - ((χ n : timeDomain W) : W.H)
               - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v) := by
        rw [map_sub]; abel
      calc ‖W.U (timeTrans t) x - x - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v‖
          = ‖W.U (timeTrans t) (x - ((χ n : timeDomain W) : W.H))
              + (((χ n : timeDomain W) : W.H) - x)
              + ((∫ y in (0:ℝ)..t, W.U (timeTrans y) (Classical.choose ((χ n).2)))
                 - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v)‖ := by
              rw [hvec, hIdn n]
        _ ≤ ‖W.U (timeTrans t) (x - ((χ n : timeDomain W) : W.H))‖
              + ‖((χ n : timeDomain W) : W.H) - x‖
              + ‖∫ y in (0:ℝ)..t, W.U (timeTrans y)
                  (Classical.choose ((χ n).2) - v)‖ := by
              refine le_trans (norm_add_le _ _) ?_
              refine add_le_add (norm_add_le _ _) ?_
              simp only [hIsub, ← map_sub]
              exact le_refl _
        _ ≤ 2 * ‖x - ((χ n : timeDomain W) : W.H)‖
              + |t| * ‖Classical.choose ((χ n).2) - v‖ := by
              rw [norm_U W (timeTrans t) (x - ((χ n : timeDomain W) : W.H))]
              have hpair : ‖x - ((χ n : timeDomain W) : W.H)‖
                  + ‖((χ n : timeDomain W) : W.H) - x‖
                  = 2 * ‖x - ((χ n : timeDomain W) : W.H)‖ := by
                rw [norm_sub_rev ((χ n : timeDomain W) : W.H) x]; ring
              rw [hpair]
              refine add_le_add (le_refl _) ?_
              have hint := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := 0) (b := t) (C := ‖Classical.choose ((χ n).2) - v‖)
                (f := fun y : ℝ => W.U (timeTrans y) (Classical.choose ((χ n).2) - v))
                (fun y _ => by
                  rw [norm_U W (timeTrans y)
                    (Classical.choose ((χ n).2) - v)])
              refine le_trans hint ?_
              have hz : (|t - (0:ℝ)| : ℝ) = |t| := by simp
              rw [hz, mul_comm ‖Classical.choose ((χ n).2) - v‖ |t|]
    have hnorm : Filter.Tendsto (fun n : ℕ => 2 * ‖x - ((χ n : timeDomain W) : W.H)‖
        + |t| * ‖Classical.choose ((χ n).2) - v‖) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2:ℝ) * ‖x - ((χ n : timeDomain W) : W.H)‖)
          Filter.atTop (𝓝 0) := by
        have h := (hx.const_sub x).norm
        simpa using h.const_mul 2
      have h2 : Filter.Tendsto (fun n : ℕ => (|t|) * ‖Classical.choose ((χ n).2) - v‖)
          Filter.atTop (𝓝 0) := by
        have h := (hconv.sub_const v).norm
        simpa using h.const_mul |t|
      simpa using h1.add h2
    have hC : ∀ r : ℝ, 0 < r →
        ‖W.U (timeTrans t) x - x - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v‖ < r := by
      intro r hr
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hnorm.eventually (Iio_mem_nhds hr))
      exact lt_of_le_of_lt (hb n) (hn n (le_refl _))
    have hC0 : ‖W.U (timeTrans t) x - x
        - ∫ y in (0:ℝ)..t, W.U (timeTrans y) v‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      exact lt_irrefl _ (hC _ (by linarith))
    exact sub_eq_zero.mp (norm_eq_zero.mp hC0)
  -- decompose the integral: ∫₀..s U(y) v = s • v + ∫₀..s (U(y) v - v)
  have hdec : ∀ s : ℝ, ∫ y in (0:ℝ)..s, W.U (timeTrans y) v
      = (s:ℝ) • v + ∫ y in (0:ℝ)..s, (W.U (timeTrans y) v - v) := by
    intro s
    have h1 : ∫ y in (0:ℝ)..s, W.U (timeTrans y) v
        = (∫ y in (0:ℝ)..s, (v : W.H))
          + ∫ y in (0:ℝ)..s, (W.U (timeTrans y) v - v) := by
      have hpt : Set.EqOn (fun y : ℝ => W.U (timeTrans y) v)
          (fun y : ℝ => (v : W.H) + (W.U (timeTrans y) v - v)) (Set.uIcc (0:ℝ) s) :=
        fun y _ => by abel
      rw [← intervalIntegral.integral_add
        ((continuous_const).intervalIntegrable 0 s)
        (((continuous_U_timeTrans W v).sub continuous_const).intervalIntegrable 0 s),
        intervalIntegral.integral_congr hpt]
    rw [h1, intervalIntegral.integral_const, sub_zero]
  -- the error term tends to 0
  have hrest : Filter.Tendsto (fun s : ℝ =>
      ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (timeTrans y) v - v))
      (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 (0:W.H)) := by
    set g : ℝ → W.H := fun y => W.U (timeTrans y) v - v with hgdef
    have hg0 : g 0 = 0 := by
      have h : W.U (timeTrans 0) v = v := by
        rw [timeTrans_zero, W.U_one]; rfl
      simpa [hgdef, sub_eq_zero] using h
    have hcontg : Continuous g := (continuous_U_timeTrans W v).sub continuous_const
    have hgl : Filter.Tendsto g (𝓝 (0:ℝ)) (𝓝 (0:W.H)) := by
      have ht : Filter.Tendsto g (𝓝 (0:ℝ)) (𝓝 (g 0)) := hcontg.continuousAt.tendsto
      rwa [hg0] at ht
    have key : ∀ ε > 0, Filter.Eventually
        (fun s : ℝ => ‖((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, g y‖ < ε)
        (nhdsWithin (0:ℝ) {0}ᶜ) := by
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhds_nhds.mp hgl (ε / 2) (half_pos hε)
      have hev : ∀ᶠ s in nhdsWithin (0:ℝ) {0}ᶜ, |s| < δ := by
        have h0 : ∀ᶠ s in 𝓝 (0:ℝ), dist s (0:ℝ) < δ := Metric.ball_mem_nhds (0:ℝ) hδ0
        refine (h0.filter_mono nhdsWithin_le_nhds).mono (fun s hmem => ?_)
        rwa [Real.dist_eq, sub_zero] at hmem
      filter_upwards [hev, self_mem_nhdsWithin] with s habs hs0
      have hbound : ∀ y ∈ Set.uIcc (0:ℝ) s, ‖g y‖ ≤ ε / 2 := by
        intro y hy
        have hyabs : |y| ≤ |s| := by
          rcases le_total 0 s with hhs | hhs
          · have hy' : y ∈ Set.Icc (0:ℝ) s := by
              rwa [Set.uIcc_of_le hhs] at hy
            rw [abs_of_nonneg hy'.1, abs_of_nonneg hhs]
            exact hy'.2
          · have hy' : y ∈ Set.Icc s (0:ℝ) := by
              rwa [Set.uIcc_of_ge hhs] at hy
            rw [abs_of_nonpos hy'.2, abs_of_nonpos hhs]
            linarith [hy'.1]
        have hdist : ‖g y‖ < ε / 2 := by
          have hdy : dist y (0:ℝ) < δ := by
            rw [Real.dist_eq, sub_zero]
            calc |y| ≤ |s| := hyabs
              _ < δ := habs
          have hgg := hδ hdy
          rwa [dist_eq_norm, sub_zero] at hgg
        exact le_of_lt hdist
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / 2) (a := 0) (b := s) (f := g)
        (fun y hy => hbound y (Set.uIoc_subset_uIcc hy))
      simp only [sub_zero] at hint
      calc ‖((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, g y‖
          = ‖(s:ℂ)⁻¹‖ * ‖∫ y in (0:ℝ)..s, g y‖ := norm_smul _ _
        _ = |s|⁻¹ * ‖∫ y in (0:ℝ)..s, g y‖ := by
              have hnorm : ‖(s:ℂ)‖ = |s| := RCLike.norm_ofReal s
              rw [norm_inv, hnorm]
        _ ≤ |s|⁻¹ * ((ε / 2) * |s|) := by
              exact mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ε / 2 := by
              rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt (abs_pos.mpr hs0)), mul_one]
        _ < ε := by linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hk := key ε hε
    filter_upwards [hk] with s hs
    simpa [hgdef] using hs
  -- assemble: hamQ x s = v + error(s) for s ≠ 0
  show Filter.Tendsto (hamQ W x) (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 v)
  have hpoint : ∀ s : ℝ, s ≠ 0 → hamQ W x s
      = v + ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (timeTrans y) v - v) := by
    intro s hs0
    rw [hamQ, hident s, hdec s, smul_add]
    have hv : ((s:ℂ)⁻¹) • ((s:ℝ) • v) = v := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      show ((s:ℂ)⁻¹ * (s:ℂ)) • v = v
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs0), one_smul]
    rw [hv]
  have hfin : Filter.Tendsto (fun s : ℝ =>
      v + ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (timeTrans y) v - v))
      (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 v) := by
    simpa using hrest.const_add v
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hpoint s hs).symm

/-! ### Difference quotients of time-domain states -/

/-- The spatial difference quotient of a state carrying both a spatial and a
time derivative is again a time-domain state: its raw time derivative is the
spatial difference quotient of the time derivative, by pure linearity of the
spatial slices. -/
theorem momQ_timeDomain_mem (i : Fin 3) {ψ : W.H}
    (h0t : ψ ∈ timeDomain W) (s : ℝ) :
    momQ W i ψ s ∈ timeDomain W := by
  have htψ : Filter.Tendsto (hamQ W ψ) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose h0t)) := Classical.choose_spec h0t
  have hU : Filter.Tendsto (hamQ W (W.U (spatialTrans i s) ψ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (W.U (spatialTrans i s) (Classical.choose h0t))) :=
    isHamPair_translation W (spaceShift i s) ⟨ψ, h0t⟩
  have hpt : ∀ t : ℝ, hamQ W (momQ W i ψ s) t
      = ((s : ℂ)⁻¹) • (hamQ W (W.U (spatialTrans i s) ψ) t - hamQ W ψ t) := by
    intro t
    simp only [hamQ, momQ, map_smul, map_sub]
    module
  refine ⟨((s : ℂ)⁻¹) • (W.U (spatialTrans i s) (Classical.choose h0t)
    - Classical.choose h0t), ?_⟩
  show Filter.Tendsto (hamQ W (momQ W i ψ s)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (((s : ℂ)⁻¹) • (W.U (spatialTrans i s) (Classical.choose h0t)
        - Classical.choose h0t)))
  refine (hU.sub htψ).const_smul ((s : ℂ)⁻¹) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  exact (hpt t).symm

/-- The pointwise commutation identity between the temporal field and the
spatial difference quotient: the temporal field of the axis-`i` difference
quotient of `ψ` is the axis-`i` difference quotient of the temporal field of
`ψ`. -/
theorem timeMap_momQ_apply (i : Fin 3) (s : ℝ) {ψ : W.H}
    (h0t : ψ ∈ timeDomain W) :
    timeMap W (⟨momQ W i ψ s, momQ_timeDomain_mem W i h0t s⟩ : timeDomain W)
      = momQ W i (timeMap W (⟨ψ, h0t⟩ : timeDomain W)) s := by
  have e1 : (⟨momQ W i ψ s, momQ_timeDomain_mem W i h0t s⟩ : timeDomain W)
      = ((s : ℂ)⁻¹) •
        (⟨W.U (spatialTrans i s) ψ - ψ,
          (timeDomain W).sub_mem (timeDomain_invariant W (spaceShift i s) ⟨ψ, h0t⟩) h0t⟩
        : timeDomain W) := rfl
  have e2 : (⟨W.U (spatialTrans i s) ψ - ψ,
        (timeDomain W).sub_mem (timeDomain_invariant W (spaceShift i s) ⟨ψ, h0t⟩) h0t⟩
      : timeDomain W)
      = (⟨W.U (spatialTrans i s) ψ,
          timeDomain_invariant W (spaceShift i s) ⟨ψ, h0t⟩⟩ : timeDomain W)
        - (⟨ψ, h0t⟩ : timeDomain W) := rfl
  have hcomm : timeMap W (⟨W.U (spatialTrans i s) ψ,
      timeDomain_invariant W (spaceShift i s) ⟨ψ, h0t⟩⟩ : timeDomain W)
      = (W.U (spatialTrans i s) : W.H →ₗ[ℂ] W.H)
        (timeMap W (⟨ψ, h0t⟩ : timeDomain W)) :=
    timeMap_commute_translation W (spaceShift i s) (⟨ψ, h0t⟩ : timeDomain W)
  rw [e1, e2, map_smul, map_sub, hcomm]
  rfl

/-! ### Mutual commutativity of the temporal and spatial fields -/

/-- **Mutual commutativity of the temporal and spatial momentum fields** on
the level-one joint data: for a state carrying all three spatial derivatives
and the time derivative, with every momentum image again time-differentiable
and the time image again spatially differentiable, `H Pᵢ ψ = Pᵢ H ψ`. -/
theorem timeMap_commute_momMap {ψ : W.H} (h0 : ψ ∈ momDomain W)
    (h0t : ψ ∈ timeDomain W)
    (h1 : ∀ j : Fin 3, momMap W j (⟨ψ, h0⟩ : momDomain W) ∈ timeDomain W)
    (h1t : timeMap W (⟨ψ, h0t⟩ : timeDomain W) ∈ momDomain W) (i : Fin 3) :
    timeMap W (⟨momMap W i (⟨ψ, h0⟩ : momDomain W), h1 i⟩ : timeDomain W)
      = momMap W i (⟨timeMap W (⟨ψ, h0t⟩ : timeDomain W), h1t⟩ : momDomain W) := by
  have h0' : ∀ j : Fin 3, ∃ v, IsMomPair W j ψ v := h0
  have h0t' : ∃ v, IsHamPair W ψ v := h0t
  have h1' : ∀ j : Fin 3, ∃ v, IsHamPair W (momMap W j (⟨ψ, h0⟩ : momDomain W)) v :=
    fun j => h1 j
  have h1t' : ∀ j : Fin 3, ∃ v, IsMomPair W j (timeMap W (⟨ψ, h0t⟩ : timeDomain W)) v :=
    h1t
  have hψi : Filter.Tendsto (momQ W i ψ) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose (h0' i))) :=
    Classical.choose_spec (h0' i)
  have hφit : Filter.Tendsto (momQ W i (timeMap W (⟨ψ, h0t⟩ : timeDomain W)))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (Classical.choose (h1t' i))) :=
    Classical.choose_spec (h1t' i)
  have hgid : ∀ t : ℝ,
      timeMap W (⟨momQ W i ψ t, momQ_timeDomain_mem W i h0t t⟩ : timeDomain W)
        = momQ W i (timeMap W (⟨ψ, h0t⟩ : timeDomain W)) t :=
    fun t => timeMap_momQ_apply W i t h0t
  have hg : Filter.Tendsto
      (fun t : ℝ => timeMap W (⟨momQ W i ψ t, momQ_timeDomain_mem W i h0t t⟩ : timeDomain W))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 (Classical.choose (h1t' i))) :=
    hφit.congr' (Filter.Eventually.of_forall fun t => (hgid t).symm)
  obtain ⟨sn, hsn0, hfx, hgz⟩ :=
    exists_seq_punctured_tendsto W (momQ W i ψ)
      (fun t : ℝ => timeMap W (⟨momQ W i ψ t, momQ_timeDomain_mem W i h0t t⟩ : timeDomain W))
      (x := Classical.choose (h0' i))
      (z := Classical.choose (h1t' i))
      hψi hg
  have hclosed := isHamPair_of_tendsto W
    (χ := fun n : ℕ => ⟨momQ W i ψ (sn n), momQ_timeDomain_mem W i h0t (sn n)⟩)
    (x := Classical.choose (h0' i))
    (z := Classical.choose (h1t' i))
    hfx hgz
  have hφit2 : IsHamPair W ((-Complex.I) • Classical.choose (h0' i))
      (Classical.choose (h1' i)) :=
    Classical.choose_spec (h1' i)
  have hkey := isHamPair_unique W (isHamPair_smul W (-Complex.I) hclosed) hφit2
  show ((Complex.I) • Classical.choose (h1' i) : W.H)
      = ((-Complex.I) • Classical.choose (h1t' i) : W.H)
  rw [← hkey, smul_smul, smul_smul]
  have hI : (((Complex.I) * (-Complex.I)) * (-Complex.I) : ℂ) = -Complex.I := by
    simp [Complex.I_mul_I]
  rw [hI]

/-! ### The four-field tower and the common smooth domain -/

/-- The joint first-order domain: states carrying all three spatial
derivatives and the time derivative. -/
noncomputable def baseDomain : Submodule ℂ W.H := momDomain W ⊓ timeDomain W

private theorem base_le_momDomain : baseDomain W ≤ momDomain W :=
  fun _ hx => (Submodule.mem_inf.mp hx).1

private theorem base_le_timeDomain : baseDomain W ≤ timeDomain W :=
  fun _ hx => (Submodule.mem_inf.mp hx).2

/-- The spatial momentum field viewed on the joint base domain. -/
noncomputable def momBase (i : Fin 3) : baseDomain W →ₗ[ℂ] W.H :=
  (momMap W i).comp (Submodule.inclusion (base_le_momDomain W))

/-- The temporal field viewed on the joint base domain. -/
noncomputable def timeBase : baseDomain W →ₗ[ℂ] W.H :=
  (timeMap W).comp (Submodule.inclusion (base_le_timeDomain W))

theorem momBase_val (i : Fin 3) {x : W.H} (hx : x ∈ baseDomain W) :
    (momBase W i (⟨x, hx⟩ : baseDomain W) : W.H)
      = momMap W i (⟨x, (Submodule.mem_inf.mp hx).1⟩ : momDomain W) := rfl

theorem timeBase_val {x : W.H} (hx : x ∈ baseDomain W) :
    (timeBase W (⟨x, hx⟩ : baseDomain W) : W.H)
      = timeMap W (⟨x, (Submodule.mem_inf.mp hx).2⟩ : timeDomain W) := rfl

private theorem momBase_congr_val {i : Fin 3} {φ χ : baseDomain W}
    (h : (φ : W.H) = (χ : W.H)) : momBase W i φ = momBase W i χ := by
  cases φ with
  | mk x hx =>
    cases χ with
    | mk y hy =>
      have h' : x = y := h
      subst h'
      rfl

private theorem timeBase_congr_val {φ χ : baseDomain W}
    (h : (φ : W.H) = (χ : W.H)) : timeBase W φ = timeBase W χ := by
  cases φ with
  | mk x hx =>
    cases χ with
    | mk y hy =>
      have h' : x = y := h
      subst h'
      rfl

/-- The `n`-th level of the four-field tower: level `0` is the joint
first-order domain, and level `n+1` consists of the base states whose three
momentum images and whose temporal image all lie at level `n`. -/
noncomputable def fullTower (W : YangMills.WightmanQFT4DStrict Δ) :
    ℕ → Submodule ℂ W.H
  | 0 => baseDomain W
  | (n + 1) =>
    baseDomain W ⊓
      (⨅ i : Fin 3, Submodule.map (Submodule.subtype (baseDomain W))
        (Submodule.comap (momBase W i) (fullTower W n))) ⊓
      Submodule.map (Submodule.subtype (baseDomain W))
        (Submodule.comap (timeBase W) (fullTower W n))

theorem fullTower_zero : fullTower W 0 = baseDomain W := rfl

theorem fullTower_succ (n : ℕ) :
    fullTower W (n + 1)
      = baseDomain W ⊓
        (⨅ i : Fin 3, Submodule.map (Submodule.subtype (baseDomain W))
          (Submodule.comap (momBase W i) (fullTower W n))) ⊓
        Submodule.map (Submodule.subtype (baseDomain W))
          (Submodule.comap (timeBase W) (fullTower W n)) := rfl

/-- A level-`(n+1)` state is a base state. -/
theorem baseMem_of_mem_succ {n : ℕ} {ψ : W.H} (h : ψ ∈ fullTower W (n + 1)) :
    ψ ∈ baseDomain W := by
  rw [fullTower_succ] at h
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp h).1).1

/-- The momentum-field image of a level-`(n+1)` state lies at level `n`. -/
theorem momBase_mem_of_mem_succ {n : ℕ} {ψ : W.H} (h : ψ ∈ fullTower W (n + 1))
    (i : Fin 3) :
    momBase W i (⟨ψ, baseMem_of_mem_succ W h⟩ : baseDomain W) ∈ fullTower W n := by
  rw [fullTower_succ] at h
  obtain ⟨h12, _⟩ := Submodule.mem_inf.mp h
  obtain ⟨_, h3⟩ := Submodule.mem_inf.mp h12
  have h3' := (Submodule.mem_iInf _).mp h3 i
  obtain ⟨φ, hφ, hval⟩ := Submodule.mem_map.mp h3'
  have h' : ((⟨ψ, baseMem_of_mem_succ W h⟩ : baseDomain W) : W.H) = (φ : W.H) :=
    hval.symm
  rw [momBase_congr_val W h']
  exact Submodule.mem_comap.mp hφ

/-- The temporal-field image of a level-`(n+1)` state lies at level `n`. -/
theorem timeBase_mem_of_mem_succ {n : ℕ} {ψ : W.H} (h : ψ ∈ fullTower W (n + 1)) :
    timeBase W (⟨ψ, baseMem_of_mem_succ W h⟩ : baseDomain W) ∈ fullTower W n := by
  rw [fullTower_succ] at h
  obtain ⟨h12, h4⟩ := Submodule.mem_inf.mp h
  obtain ⟨_, _⟩ := Submodule.mem_inf.mp h12
  obtain ⟨φ, hφ, hval⟩ := Submodule.mem_map.mp h4
  have h' : ((⟨ψ, baseMem_of_mem_succ W h⟩ : baseDomain W) : W.H) = (φ : W.H) :=
    hval.symm
  rw [timeBase_congr_val W h']
  exact Submodule.mem_comap.mp hφ

/-- Level `n+1` membership from base membership of the state and level-`n`
membership of all four images. -/
theorem mem_fullTower_succ' {n : ℕ} {ψ : W.H} (h0 : ψ ∈ baseDomain W)
    (hm : ∀ i : Fin 3, momBase W i (⟨ψ, h0⟩ : baseDomain W) ∈ fullTower W n)
    (ht : timeBase W (⟨ψ, h0⟩ : baseDomain W) ∈ fullTower W n) :
    ψ ∈ fullTower W (n + 1) := by
  rw [fullTower_succ]
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨h0, ?_⟩, ?_⟩
  · exact (Submodule.mem_iInf _).mpr fun i =>
      Submodule.mem_map.mpr ⟨⟨ψ, h0⟩, Submodule.mem_comap.mpr (hm i), rfl⟩
  · exact Submodule.mem_map.mpr ⟨⟨ψ, h0⟩, Submodule.mem_comap.mpr ht, rfl⟩

theorem fullTower_le_base (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, fullTower W n ≤ baseDomain W := by
  intro n
  induction n with
  | zero => intro ψ hψ; exact hψ
  | succ n _ => intro ψ hψ; exact baseMem_of_mem_succ W hψ

theorem fullTower_mono (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, fullTower W (n + 1) ≤ fullTower W n := by
  intro n
  induction n with
  | zero => intro ψ hψ; exact baseMem_of_mem_succ W hψ
  | succ m ih =>
    intro ψ hψ
    have hb := baseMem_of_mem_succ W hψ
    refine mem_fullTower_succ' W hb ?_ (ih (timeBase_mem_of_mem_succ W hψ))
    intro i
    exact ih (momBase_mem_of_mem_succ W hψ i)

theorem fullTower_vac_mem (W : YangMills.WightmanQFT4DStrict Δ) :
    ∀ n : ℕ, W.Ω_phys ∈ fullTower W n := by
  intro n
  induction n with
  | zero => exact Submodule.mem_inf.mpr ⟨momDomain_vac_mem W, timeDomain_vac_mem W⟩
  | succ n ih =>
    have hb : W.Ω_phys ∈ baseDomain W :=
      Submodule.mem_inf.mpr ⟨momDomain_vac_mem W, timeDomain_vac_mem W⟩
    refine mem_fullTower_succ' W hb ?_ ?_
    · intro i
      have hv0 : momBase W i (⟨W.Ω_phys, hb⟩ : baseDomain W) = 0 := by
        rw [momBase_val W i hb]
        exact momMap_vacuum W i (⟨W.Ω_phys, (Submodule.mem_inf.mp hb).1⟩ : momDomain W) rfl
      rw [hv0]
      exact Submodule.zero_mem (fullTower W n)
    · have hv0 : timeBase W (⟨W.Ω_phys, hb⟩ : baseDomain W) = 0 := by
        rw [timeBase_val W hb]
        exact timeMap_vacuum W (⟨W.Ω_phys, (Submodule.mem_inf.mp hb).2⟩ : timeDomain W) rfl
      rw [hv0]
      exact Submodule.zero_mem (fullTower W n)

/-- Every level of the four-field tower is invariant under every spacetime
translation. -/
theorem fullTower_translation_mem (W : YangMills.WightmanQFT4DStrict Δ) (a : Space4) :
    ∀ (n : ℕ) {ψ : W.H}, ψ ∈ fullTower W n → W.U ⟨a, 1⟩ ψ ∈ fullTower W n := by
  intro n
  induction n with
  | zero =>
    intro ψ h
    have hbm := Submodule.mem_inf.mp h
    exact Submodule.mem_inf.mpr
      ⟨momDomain_invariant W a ⟨ψ, hbm.1⟩, timeDomain_invariant W a ⟨ψ, hbm.2⟩⟩
  | succ n ih =>
    intro ψ h
    have hb := baseMem_of_mem_succ W h
    have hbm := Submodule.mem_inf.mp hb
    have hUb : W.U ⟨a, 1⟩ ψ ∈ baseDomain W :=
      Submodule.mem_inf.mpr
        ⟨momDomain_invariant W a ⟨ψ, hbm.1⟩, timeDomain_invariant W a ⟨ψ, hbm.2⟩⟩
    rw [fullTower_succ]
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hUb, ?_⟩, ?_⟩
    · refine (Submodule.mem_iInf _).mpr fun i => ?_
      refine Submodule.mem_map.mpr ⟨⟨W.U ⟨a, 1⟩ ψ, hUb⟩, ?_, rfl⟩
      show momBase W i (⟨W.U ⟨a, 1⟩ ψ, hUb⟩ : baseDomain W) ∈ fullTower W n
      rw [momBase_val W i hUb]
      show momMap W i
          (⟨W.U ⟨a, 1⟩ (ψ : W.H), momDomain_invariant W a (⟨ψ, hbm.1⟩ : momDomain W)⟩
            : momDomain W) ∈ fullTower W n
      rw [momMap_commute_translation W a i (⟨ψ, hbm.1⟩ : momDomain W)]
      exact ih (momBase_mem_of_mem_succ W h i)
    · refine Submodule.mem_map.mpr ⟨⟨W.U ⟨a, 1⟩ ψ, hUb⟩, ?_, rfl⟩
      show timeBase W (⟨W.U ⟨a, 1⟩ ψ, hUb⟩ : baseDomain W) ∈ fullTower W n
      rw [timeBase_val W hUb]
      show timeMap W
          (⟨W.U ⟨a, 1⟩ (ψ : W.H), timeDomain_invariant W a (⟨ψ, hbm.2⟩ : timeDomain W)⟩
            : timeDomain W) ∈ fullTower W n
      rw [timeMap_commute_translation W a (⟨ψ, hbm.2⟩ : timeDomain W)]
      exact ih (timeBase_mem_of_mem_succ W h)

/-! ### The common smooth domain -/

/-- The four-field smooth domain: the states carrying iterated spatial and
temporal derivatives of every order. -/
noncomputable def fullDomain : Submodule ℂ W.H := ⨅ n : ℕ, fullTower W n

theorem mem_fullDomain (ψ : W.H) : ψ ∈ fullDomain W ↔ ∀ n : ℕ, ψ ∈ fullTower W n :=
  Submodule.mem_iInf (fullTower W)

theorem fullDomain_base_mem {ψ : W.H} (h : ψ ∈ fullDomain W) : ψ ∈ baseDomain W :=
  (mem_fullDomain W ψ).mp h 0

theorem fullDomain_le_momDomain : fullDomain W ≤ momDomain W := fun _ h =>
  (Submodule.mem_inf.mp (fullDomain_base_mem W h)).1

theorem fullDomain_le_timeDomain : fullDomain W ≤ timeDomain W := fun _ h =>
  (Submodule.mem_inf.mp (fullDomain_base_mem W h)).2

theorem fullVacuum_mem : W.Ω_phys ∈ fullDomain W :=
  (Submodule.mem_iInf (fullTower W)).mpr (fullTower_vac_mem W)

/-- The vacuum as an element of the four-field smooth domain. -/
noncomputable def fullVacuum : fullDomain W := ⟨W.Ω_phys, fullVacuum_mem W⟩

theorem fullDomain_invariant (a : Space4) {ψ : W.H} (h : ψ ∈ fullDomain W) :
    W.U ⟨a, 1⟩ ψ ∈ fullDomain W :=
  (Submodule.mem_iInf _).mpr
    fun n => fullTower_translation_mem W a n ((mem_fullDomain W ψ).mp h n)

/-! ### The four fields on the smooth domain -/

/-- DeepMind's `momentum_domain_invariant` field: each momentum field maps
the four-field smooth domain into itself. -/
theorem fullMomentum_mem {ψ : W.H} (h : ψ ∈ fullDomain W) (i : Fin 3) :
    momMap W i (⟨(ψ : W.H), fullDomain_le_momDomain W h⟩ : momDomain W)
      ∈ fullDomain W := by
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  have h1 := (mem_fullDomain W ψ).mp h (n + 1)
  have him := momBase_mem_of_mem_succ W h1 i
  rw [momBase_val W i (baseMem_of_mem_succ W h1)] at him
  exact him

/-- DeepMind's `hamiltonian_domain_invariant` field: the temporal field maps
the four-field smooth domain into itself. -/
theorem fullTime_mem {ψ : W.H} (h : ψ ∈ fullDomain W) :
    timeMap W (⟨(ψ : W.H), fullDomain_le_timeDomain W h⟩ : timeDomain W)
      ∈ fullDomain W := by
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  have h1 := (mem_fullDomain W ψ).mp h (n + 1)
  have him := timeBase_mem_of_mem_succ W h1
  rw [timeBase_val W (baseMem_of_mem_succ W h1)] at him
  exact him

/-- The spatial momentum field restricted to the four-field smooth domain. -/
noncomputable def fullMomentum (i : Fin 3) : fullDomain W →ₗ[ℂ] W.H :=
  (momMap W i).comp (Submodule.inclusion (fullDomain_le_momDomain W))

/-- The temporal field restricted to the four-field smooth domain. -/
noncomputable def fullHamiltonian : fullDomain W →ₗ[ℂ] W.H :=
  (timeMap W).comp (Submodule.inclusion (fullDomain_le_timeDomain W))

theorem fullMomentum_val (i : Fin 3) (χ : fullDomain W) :
    (fullMomentum W i χ : W.H)
      = momMap W i (⟨(χ : W.H), fullDomain_le_momDomain W χ.2⟩ : momDomain W) := rfl

theorem fullHamiltonian_val (χ : fullDomain W) :
    (fullHamiltonian W χ : W.H)
      = timeMap W (⟨(χ : W.H), fullDomain_le_timeDomain W χ.2⟩ : timeDomain W) := rfl

theorem fullMomentum_range (i : Fin 3) (ψ : fullDomain W) :
    fullMomentum W i ψ ∈ fullDomain W := fullMomentum_mem W ψ.2 i

theorem fullHamiltonian_range (ψ : fullDomain W) :
    fullHamiltonian W ψ ∈ fullDomain W := fullTime_mem W ψ.2

theorem fullMomentum_symm (i : Fin 3) (ψ φ : fullDomain W) :
    ⟪fullMomentum W i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), fullMomentum W i φ⟫_ℂ :=
  momMap_symm W i (⟨(ψ : W.H), fullDomain_le_momDomain W ψ.2⟩ : momDomain W)
    (⟨(φ : W.H), fullDomain_le_momDomain W φ.2⟩ : momDomain W)

theorem fullHamiltonian_symm (ψ φ : fullDomain W) :
    ⟪fullHamiltonian W ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), fullHamiltonian W φ⟫_ℂ :=
  timeMap_symm W (⟨(ψ : W.H), fullDomain_le_timeDomain W ψ.2⟩ : timeDomain W)
    (⟨(φ : W.H), fullDomain_le_timeDomain W φ.2⟩ : timeDomain W)

theorem fullMomentum_generator (i : Fin 3) (ψ : fullDomain W) :
    HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
      (Complex.I • fullMomentum W i ψ) 0 :=
  momMap_generator W i (⟨(ψ : W.H), fullDomain_le_momDomain W ψ.2⟩ : momDomain W)

theorem fullHamiltonian_generator (ψ : fullDomain W) :
    HasDerivAt (fun t : ℝ => W.U (timeTrans t) (ψ : W.H))
      ((-Complex.I) • fullHamiltonian W ψ) 0 :=
  timeMap_generator W (⟨(ψ : W.H), fullDomain_le_timeDomain W ψ.2⟩ : timeDomain W)

theorem fullMomentum_vacuum (i : Fin 3) : fullMomentum W i (fullVacuum W) = 0 :=
  momMap_vacuum W i
    (⟨W.Ω_phys, fullDomain_le_momDomain W (fullVacuum_mem W)⟩ : momDomain W) rfl

theorem fullHamiltonian_vacuum : fullHamiltonian W (fullVacuum W) = 0 :=
  timeMap_vacuum W
    (⟨W.Ω_phys, fullDomain_le_timeDomain W (fullVacuum_mem W)⟩ : timeDomain W) rfl

/-- DeepMind's `momentum_commute` field on the four-field smooth domain. -/
theorem fullMomentum_commute (i j : Fin 3) (ψ : fullDomain W) :
    fullMomentum W i
        (⟨fullMomentum W j ψ, fullMomentum_mem W ψ.2 j⟩ : fullDomain W)
      = fullMomentum W j
        (⟨fullMomentum W i ψ, fullMomentum_mem W ψ.2 i⟩ : fullDomain W) := by
  have h0 : (ψ : W.H) ∈ momDomain W := fullDomain_le_momDomain W ψ.2
  have h1 : ∀ k : Fin 3, momMap W k (⟨(ψ : W.H), h0⟩ : momDomain W) ∈ momDomain W := by
    intro k
    have h1mem := (mem_fullDomain W (ψ : W.H)).mp ψ.2 1
    have hk := momBase_mem_of_mem_succ W h1mem k
    rw [momBase_val W k (baseMem_of_mem_succ W h1mem)] at hk
    rw [fullTower_zero] at hk
    exact (Submodule.mem_inf.mp hk).1
  exact momMap_commute_momMap W h0 h1 i j

/-- DeepMind's `hamiltonian_momentum_commute` field on the four-field smooth
domain. -/
theorem fullHamiltonian_momentum_commute (i : Fin 3) (ψ : fullDomain W) :
    fullHamiltonian W
        (⟨fullMomentum W i ψ, fullMomentum_mem W ψ.2 i⟩ : fullDomain W)
      = fullMomentum W i
        (⟨fullHamiltonian W ψ, fullHamiltonian_range W ψ⟩ : fullDomain W) := by
  have hbm := Submodule.mem_inf.mp (fullDomain_base_mem W ψ.2)
  have h0 : (ψ : W.H) ∈ momDomain W := hbm.1
  have h0t : (ψ : W.H) ∈ timeDomain W := hbm.2
  have h1 : ∀ j : Fin 3, momMap W j (⟨(ψ : W.H), h0⟩ : momDomain W) ∈ timeDomain W := by
    intro j
    have h1mem := (mem_fullDomain W (ψ : W.H)).mp ψ.2 1
    have hj := momBase_mem_of_mem_succ W h1mem j
    rw [momBase_val W j (baseMem_of_mem_succ W h1mem)] at hj
    rw [fullTower_zero] at hj
    exact (Submodule.mem_inf.mp hj).2
  have h1t : timeMap W (⟨(ψ : W.H), h0t⟩ : timeDomain W) ∈ momDomain W := by
    have h1mem := (mem_fullDomain W (ψ : W.H)).mp ψ.2 1
    have ht := timeBase_mem_of_mem_succ W h1mem
    rw [timeBase_val W (baseMem_of_mem_succ W h1mem)] at ht
    rw [fullTower_zero] at ht
    exact (Submodule.mem_inf.mp ht).1
  exact timeMap_commute_momMap W h0 h0t h1 h1t i

theorem fullMomentum_commute_translation (a : Space4) (j : Fin 3) (ψ : fullDomain W) :
    fullMomentum W j
        (⟨W.U ⟨a, 1⟩ (ψ : W.H), fullDomain_invariant W a ψ.2⟩ : fullDomain W)
      = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (fullMomentum W j ψ) :=
  momMap_commute_translation W a j
    (⟨(ψ : W.H), fullDomain_le_momDomain W ψ.2⟩ : momDomain W)

theorem fullHamiltonian_commute_translation (a : Space4) (ψ : fullDomain W) :
    fullHamiltonian W
        (⟨W.U ⟨a, 1⟩ (ψ : W.H), fullDomain_invariant W a ψ.2⟩ : fullDomain W)
      = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (fullHamiltonian W ψ) :=
  timeMap_commute_translation W a
    (⟨(ψ : W.H), fullDomain_le_timeDomain W ψ.2⟩ : timeDomain W)

/-! ### The DeepMind four-generator package -/

/-- **Bridge 10 (DeepMind four-generator package on the common smooth
domain, unconditional).** On `fullDomain W` the reconstructed theory supplies
the Hamiltonian and the three momentum fields with every generator-field
requirement DeepMind states: linearity (by construction), preservation of the
domain (`hamiltonian_domain_invariant`, `momentum_domain_invariant`),
symmetry of all four fields, the Stone generator laws under the Poincare
representation `W.U` (spatial `+i`, temporal `-i`), mutual commutativity
(`momentum_commute`, `hamiltonian_momentum_commute`), vacuum membership and
annihilation, invariance of the domain under every spacetime translation, and
commutation of all four fields with the translations. -/
theorem dmFullFields :
    ∃ H : fullDomain W →ₗ[ℂ] W.H,
      ∃ P : Fin 3 → (fullDomain W →ₗ[ℂ] W.H),
        (∀ ψ : fullDomain W, H ψ ∈ fullDomain W) ∧
        (∀ (i : Fin 3) (ψ : fullDomain W), P i ψ ∈ fullDomain W) ∧
        (∀ ψ φ : fullDomain W,
          ⟪H ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), H φ⟫_ℂ) ∧
        (∀ (i : Fin 3) (ψ φ : fullDomain W),
          ⟪P i ψ, (φ : W.H)⟫_ℂ = ⟪(ψ : W.H), P i φ⟫_ℂ) ∧
        (∀ ψ : fullDomain W,
          HasDerivAt (fun t : ℝ => W.U (timeTrans t) (ψ : W.H))
            ((-Complex.I) • H ψ) 0) ∧
        (∀ (i : Fin 3) (ψ : fullDomain W),
          HasDerivAt (fun s : ℝ => W.U (spatialTrans i s) (ψ : W.H))
            (Complex.I • P i ψ) 0) ∧
        (∀ (hPpres : ∀ (k : Fin 3) (χ : fullDomain W), P k χ ∈ fullDomain W)
            (hHpres : ∀ χ : fullDomain W, H χ ∈ fullDomain W),
          ∀ (i : Fin 3) (ψ : fullDomain W),
            H (⟨P i ψ, hPpres i ψ⟩ : fullDomain W)
              = P i (⟨H ψ, hHpres ψ⟩ : fullDomain W)) ∧
        (∀ (hPpres : ∀ (k : Fin 3) (χ : fullDomain W), P k χ ∈ fullDomain W),
          ∀ (i j : Fin 3) (ψ : fullDomain W),
            P i (⟨P j ψ, hPpres j ψ⟩ : fullDomain W)
              = P j (⟨P i ψ, hPpres i ψ⟩ : fullDomain W)) ∧
        (∀ i : Fin 3, P i (fullVacuum W) = 0) ∧
        (H (fullVacuum W) = 0) ∧
        (∀ (a : Space4) (ψ : fullDomain W),
          W.U ⟨a, 1⟩ (ψ : W.H) ∈ fullDomain W) ∧
        (∀ (a : Space4) (j : Fin 3) (ψ : fullDomain W),
          P j (⟨W.U ⟨a, 1⟩ (ψ : W.H), fullDomain_invariant W a ψ.2⟩ : fullDomain W)
            = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (P j ψ)) ∧
        (∀ (a : Space4) (ψ : fullDomain W),
          H (⟨W.U ⟨a, 1⟩ (ψ : W.H), fullDomain_invariant W a ψ.2⟩ : fullDomain W)
            = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (H ψ)) := by
  refine ⟨fullHamiltonian W, fullMomentum W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact fullHamiltonian_range W
  · exact fun i ψ => fullMomentum_range W i ψ
  · exact fullHamiltonian_symm W
  · exact fullMomentum_symm W
  · exact fullHamiltonian_generator W
  · exact fullMomentum_generator W
  · exact fun _ _ i ψ => fullHamiltonian_momentum_commute W i ψ
  · exact fun _ i j ψ => fullMomentum_commute W i j ψ
  · exact fullMomentum_vacuum W
  · exact fullHamiltonian_vacuum W
  · exact fun a ψ => fullDomain_invariant W a ψ.2
  · exact fullMomentum_commute_translation W
  · exact fullHamiltonian_commute_translation W

end Judge.DeepMindHamiltonian
