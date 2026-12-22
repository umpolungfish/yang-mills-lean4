module

import Mathlib
import Judge.DeepMindPoincare

/-!
# Bridge 8: invariance and closedness of the momentum domain

DeepMind's `WightmanQuantumYangMills` (PR #7636) demands, on the single dense
domain, preservation of the domain by each generator and mutual commutativity
of the four generators. Neither is automatic for the strong-derivative domain
of a unitary representation (`dom A` is invariant under the group, not under
the generator). This file supplies the two tools that any invariance or
commutativity argument must rest on, unconditionally, for the momentum sector
of the reconstructed theory:

* `momDomain_invariant`: the momentum domain is invariant under every
  spacetime translation `(a, 1)` of `Poincare4`, and the momentum fields
  commute with the translations (`momMap_commute_translation`). Pure group
  algebra plus uniqueness of the strong derivative.
* `isMomPair_of_tendsto`: closedness of the momentum generator. If states of
  the momentum domain converge strongly to `x` and their momentum images
  converge strongly to `z`, then `x` itself admits the spatial derivative
  along the axis, with value `i z`. The proof is the classical integral
  identity `U(t) x - x = ∫₀ᵗ U(s) (i z) ds` for the limit state, obtained by
  dominated passage to the limit in the same identity for the sequence, plus
  the fundamental theorem of calculus for the Bochner interval integral.
* `mem_momDomain_of_tendsto`: the momentum domain is closed under
  graph-limit states: a strong limit of momentum-domain states all of whose
  momentum images converge strongly is again in the momentum domain.

What remains open: density of the momentum domain, invariance of the domain
under the generator itself (which needs an analytic core or a second-order
differentiability input), invariance of `hamDomainOf` under the translations
(no compatibility between `T_E` and `U` is part of the reconstruction data),
and the commutativity of the generators.
-/

namespace Judge.DeepMindInvariance

open scoped InnerProductSpace Topology
open Filter YangMills
open Judge.DeepMindPoincare

variable {Δ : ℝ} (W : YangMills.WightmanQFT4DStrict Δ)

/-! ### Translation algebra -/

theorem spaceShift_add (i : Fin 3) (s t : ℝ) :
    spaceShift i (s + t) = spaceShift i s + spaceShift i t := by
  funext j
  by_cases h : j = Fin.succ i
  · simp [spaceShift, h]
  · simp [spaceShift, h]

theorem one_lorentz_mulVec (v : Space4) :
    Matrix.mulVec (1 : LorentzMatrix4).1 v = v := Matrix.one_mulVec v

theorem spatialTrans_mul (i : Fin 3) (s t : ℝ) :
    spatialTrans i (s + t) = spatialTrans i s * spatialTrans i t := by
  have hun : ∀ g h : Poincare4,
      (g * h).trans = g.trans + Matrix.mulVec g.lorentz.1 h.trans := fun _ _ => rfl
  ext : 1
  · rw [hun]
    simp only [spatialTrans]
    rw [one_lorentz_mulVec]
    funext j
    by_cases hj : j = Fin.succ i
    · simp [spaceShift, hj]
    · simp [spaceShift, hj]
  · show (1 : LorentzMatrix4) = (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
    rw [one_mul]

theorem spatialTrans_mul_comm (j : Fin 3) (s : ℝ) (a : Space4) :
    spatialTrans j s * ⟨a, 1⟩ = ⟨a, 1⟩ * spatialTrans j s := by
  have hun : ∀ g h : Poincare4,
      (g * h).trans = g.trans + Matrix.mulVec g.lorentz.1 h.trans := fun _ _ => rfl
  ext : 1
  · rw [hun, hun]
    simp only [spatialTrans]
    rw [one_lorentz_mulVec, one_lorentz_mulVec]
    funext k
    simp [spaceShift]
    ring
  · show (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
        = (1 : LorentzMatrix4) * (1 : LorentzMatrix4)
    rfl

theorem U_trans_add (i : Fin 3) (s t : ℝ) (x : W.H) :
    W.U (spatialTrans i (s + t)) x
      = W.U (spatialTrans i s) (W.U (spatialTrans i t) x) := by
  rw [← ContinuousLinearMap.comp_apply, ← W.U_mul, spatialTrans_mul]

theorem norm_U (g : Poincare4) (x : W.H) : ‖W.U g x‖ = ‖x‖ := by
  have h1 : ⟪W.U g x, W.U g x⟫_ℂ = ⟪x, x⟫_ℂ := W.U_unitary g x x
  have e1 : ⟪W.U g x, W.U g x⟫_ℂ = (‖W.U g x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have e2 : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have h2 : (‖W.U g x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by rw [← e1, ← e2, h1]
  have h3 : (‖W.U g x‖ ^ 2 : ℝ) = (‖x‖ ^ 2 : ℝ) := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, Complex.ofReal_pow]
    exact h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · exact h
  · linarith [norm_nonneg (W.U g x), norm_nonneg x]

/-! ### Invariance of the momentum domain under translations -/

/-- The difference quotient of a translated state is the translate of the
difference quotient. -/
theorem momQ_translation (a : Space4) (j : Fin 3) (x : W.H) (s : ℝ) :
    momQ W j (W.U ⟨a, 1⟩ x) s = W.U ⟨a, 1⟩ (momQ W j x s) := by
  show ((s : ℂ)⁻¹) • (W.U (spatialTrans j s) (W.U ⟨a, 1⟩ x) - W.U ⟨a, 1⟩ x)
      = W.U ⟨a, 1⟩ (((s : ℂ)⁻¹) • (W.U (spatialTrans j s) x - x))
  rw [map_smul, map_sub, ← ContinuousLinearMap.comp_apply, ← W.U_mul,
    spatialTrans_mul_comm, W.U_mul, ContinuousLinearMap.comp_apply]

/-- A translated momentum-domain state is a momentum-pair with translated
derivative. -/
theorem isMomPair_translation (a : Space4) (j : Fin 3) (ψ : momDomain W) :
    IsMomPair W j (W.U ⟨a, 1⟩ (ψ : W.H))
      (W.U ⟨a, 1⟩ (Classical.choose (ψ.2 j))) := by
  have h1 : Filter.Tendsto (momQ W j (ψ : W.H)) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (Classical.choose (ψ.2 j))) := Classical.choose_spec (ψ.2 j)
  have h2 : Filter.Tendsto
      (fun s : ℝ => W.U ⟨a, 1⟩ (momQ W j (ψ : W.H) s))
      (nhdsWithin (0 : ℝ) {0}ᶜ)
      (𝓝 (W.U ⟨a, 1⟩ (Classical.choose (ψ.2 j)))) :=
    ((W.U ⟨a, 1⟩ : W.H →L[ℂ] W.H).continuous.tendsto
      (Classical.choose (ψ.2 j))).comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  exact (momQ_translation W a j (ψ : W.H) s).symm

/-- The momentum domain is invariant under every spacetime translation. -/
theorem momDomain_invariant (a : Space4) (ψ : momDomain W) :
    W.U ⟨a, 1⟩ (ψ : W.H) ∈ momDomain W := by
  intro j
  exact ⟨W.U ⟨a, 1⟩ (Classical.choose (ψ.2 j)), isMomPair_translation W a j ψ⟩

/-- The momentum fields commute with the translations. -/
theorem momMap_commute_translation (a : Space4) (j : Fin 3) (ψ : momDomain W) :
    momMap W j (⟨W.U ⟨a, 1⟩ (ψ : W.H), momDomain_invariant W a ψ⟩ : momDomain W)
      = (W.U ⟨a, 1⟩ : W.H →ₗ[ℂ] W.H) (momMap W j ψ) := by
  have hun : Classical.choose (momDomain_invariant W a ψ j)
      = W.U ⟨a, 1⟩ (Classical.choose (ψ.2 j)) :=
    isMomPair_unique W (Classical.choose_spec (momDomain_invariant W a ψ j))
      (isMomPair_translation W a j ψ)
  show ((-Complex.I) • Classical.choose (momDomain_invariant W a ψ j) : W.H)
      = (W.U ⟨a, 1⟩ : W.H →L[ℂ] W.H)
        ((-Complex.I) • Classical.choose (ψ.2 j))
  rw [hun, ← ContinuousLinearMap.map_smul]

/-! ### Filter transport helper -/

theorem tendsto_sub_const_nhdsWithin (r₀ : ℝ) :
    Filter.Tendsto (fun s : ℝ => s - r₀) (nhdsWithin r₀ {r₀}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
  have hc : Filter.Tendsto (fun s : ℝ => s - r₀) (nhds r₀) (nhds (0:ℝ)) :=
    (Continuous.tendsto (Continuous.sub continuous_id continuous_const) r₀).trans_eq (by simp)
  have hmaps : Set.MapsTo (fun s : ℝ => s - r₀) {r₀}ᶜ {0}ᶜ := by
    intro s hs
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero] using hs
  have h1 : Filter.Tendsto (fun s : ℝ => s - r₀) (nhdsWithin r₀ {r₀}ᶜ) (nhds (0:ℝ)) :=
    hc.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun s : ℝ => s - r₀) (nhdsWithin r₀ {r₀}ᶜ)
      (Filter.principal {0}ᶜ) :=
    (Set.MapsTo.tendsto hmaps).mono_left
      (Filter.le_principal_iff.mpr self_mem_nhdsWithin)
  exact Filter.tendsto_inf.2 ⟨h1, h2⟩

/-! ### Strong continuity and differentiability along a spatial axis -/

/-- Strong continuity of the translated representation along axis `j`. -/
theorem continuous_U_spatialTrans (j : Fin 3) (ψ : W.H) :
    Continuous (fun s : ℝ => W.U (spatialTrans j s) ψ) := by
  have h1 : Continuous (fun s : ℝ => spaceShift j s) := by
    have heq : (fun s : ℝ => spaceShift j s)
        = fun (s : ℝ) (k : Fin 4) => (if k = Fin.succ j then (s : ℝ) else (0 : ℝ)) := rfl
    rw [heq]
    exact continuous_pi fun k => by
      by_cases hk : k = Fin.succ j
      · simp only [hk, if_pos]; exact continuous_id
      · simp only [hk]; exact continuous_const
  exact (W.U_trans_cont ψ).comp h1

/-- The curve `s ↦ U(spatialTrans j s) ψ` is differentiable everywhere, with value
`U(spatialTrans j y) w` at `y` whenever `w` is the strong derivative at `0`. -/
theorem hasDerivAt_U_spatialTrans (j : Fin 3) {ψ w : W.H} (h : IsMomPair W j ψ w) (y : ℝ) :
    HasDerivAt (fun u : ℝ => W.U (spatialTrans j u) ψ) (W.U (spatialTrans j y) w) y := by
  rw [hasDerivAt_iff_tendsto_slope]
  have htransport : Filter.Tendsto
      (fun u : ℝ => (W.U (spatialTrans j y) : W.H →L[ℂ] W.H) (momQ W j ψ (u - y)))
      (nhdsWithin y {y}ᶜ) (𝓝 (W.U (spatialTrans j y) w)) :=
    ((W.U (spatialTrans j y) : W.H →L[ℂ] W.H).continuous.tendsto _) |>.comp
      (h.comp (tendsto_sub_const_nhdsWithin y))
  refine htransport.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [slope_def_module]
  have hty : (W.U (spatialTrans j y) : W.H →L[ℂ] W.H) (W.U (spatialTrans j (u - y)) ψ)
      = W.U (spatialTrans j u) ψ := by
    rw [← ContinuousLinearMap.comp_apply, ← W.U_mul]
    congr 1
    rw [← spatialTrans_mul j y (u - y)]
    congr 1
    ring
  rw [momQ, map_smul, map_sub, hty, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact (RCLike.ofReal_inv (u - y)).symm

/-- Fundamental theorem of calculus along the spatial axis: for a momentum-pair
state, `U(t) ψ - ψ` is the interval integral of the translated derivative. -/
theorem integral_U_spatialTrans (j : Fin 3) {ψ w : W.H} (h : IsMomPair W j ψ w) (t : ℝ) :
    ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) w = W.U (spatialTrans j t) ψ - ψ := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) t,
      HasDerivAt (fun u => W.U (spatialTrans j u) ψ) (W.U (spatialTrans j x) w) x :=
    fun x _ => hasDerivAt_U_spatialTrans W j h x
  have hint : IntervalIntegrable (fun y : ℝ => W.U (spatialTrans j y) w)
      MeasureTheory.volume (0:ℝ) t :=
    (continuous_U_spatialTrans W j w).intervalIntegrable _ _
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : W.U (spatialTrans j 0) ψ = ψ := by
    rw [spatialTrans_zero, W.U_one]
    rfl
  rw [h0] at hid
  exact hid

/-! ### Closedness of the momentum domain under graph limits -/

/-- Closedness of the momentum generator: a strong limit of momentum-domain states
whose momentum images converge strongly again admits the spatial derivative along
axis `j`, with value `i z`. The proof is the classical integral identity
`U(t) x - x = ∫₀ᵗ U(y) (i z) dy` for the limit state, obtained by passing to the
limit in the same identity for the sequence using the norm bound
`2‖x - ψₙ‖ + |t|·‖wₙ - v‖` from `norm_U` and the interval-integral estimate. -/
theorem isMomPair_of_tendsto (j : Fin 3) {x z : W.H} {ψ : ℕ → momDomain W}
    (hx : Filter.Tendsto (fun n => ((ψ n : momDomain W) : W.H)) Filter.atTop (𝓝 x))
    (hz : Filter.Tendsto (fun n => momMap W j (ψ n)) Filter.atTop (𝓝 z)) :
    IsMomPair W j x (Complex.I • z) := by
  set v : W.H := Complex.I • z with hvdef
  have hmap : ∀ n : ℕ, momMap W j (ψ n) = (-Complex.I) • Classical.choose ((ψ n).2 j) :=
    fun _ => rfl
  have hvn : ∀ n : ℕ, Classical.choose ((ψ n).2 j) = Complex.I • momMap W j (ψ n) := by
    intro n
    rw [hmap n, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hconv : Filter.Tendsto (fun n => Classical.choose ((ψ n).2 j)) Filter.atTop (𝓝 v) := by
    have h2 : (fun n => Classical.choose ((ψ n).2 j))
        = fun n => Complex.I • momMap W j (ψ n) := funext hvn
    rw [h2]
    simpa [hvdef] using hz.const_smul Complex.I
  -- the limit identity: U(t) x - x = ∫₀..t U(y) v for every t
  have hident : ∀ t : ℝ, W.U (spatialTrans j t) x - x
      = ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v := by
    intro t
    have hIdn : ∀ n : ℕ, W.U (spatialTrans j t) ((ψ n : momDomain W) : W.H)
        - ((ψ n : momDomain W) : W.H)
        = ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) (Classical.choose ((ψ n).2 j)) :=
      fun n => (integral_U_spatialTrans W j (Classical.choose_spec ((ψ n).2 j)) t).symm
    have hb : ∀ n : ℕ, ‖W.U (spatialTrans j t) x - x
        - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v‖
        ≤ 2 * ‖x - ((ψ n : momDomain W) : W.H)‖
          + |t| * ‖Classical.choose ((ψ n).2 j) - v‖ := by
      intro n
      have hIsub : (∫ y in (0:ℝ)..t, W.U (spatialTrans j y) (Classical.choose ((ψ n).2 j)))
          - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v
          = ∫ y in (0:ℝ)..t, (W.U (spatialTrans j y) (Classical.choose ((ψ n).2 j))
              - W.U (spatialTrans j y) v) :=
        (intervalIntegral.integral_sub
          ((continuous_U_spatialTrans W j (Classical.choose ((ψ n).2 j))).intervalIntegrable 0 t)
          ((continuous_U_spatialTrans W j v).intervalIntegrable 0 t)).symm
      have hvec : W.U (spatialTrans j t) x - x
          - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v
          = W.U (spatialTrans j t) (x - ((ψ n : momDomain W) : W.H))
            + (((ψ n : momDomain W) : W.H) - x)
            + (W.U (spatialTrans j t) ((ψ n : momDomain W) : W.H)
                - ((ψ n : momDomain W) : W.H)
               - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v) := by
        rw [map_sub]; abel
      calc ‖W.U (spatialTrans j t) x - x - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v‖
          = ‖W.U (spatialTrans j t) (x - ((ψ n : momDomain W) : W.H))
              + (((ψ n : momDomain W) : W.H) - x)
              + ((∫ y in (0:ℝ)..t, W.U (spatialTrans j y) (Classical.choose ((ψ n).2 j)))
                 - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v)‖ := by
              rw [hvec, hIdn n]
        _ ≤ ‖W.U (spatialTrans j t) (x - ((ψ n : momDomain W) : W.H))‖
              + ‖((ψ n : momDomain W) : W.H) - x‖
              + ‖∫ y in (0:ℝ)..t, W.U (spatialTrans j y)
                  (Classical.choose ((ψ n).2 j) - v)‖ := by
              refine le_trans (norm_add_le _ _) ?_
              refine add_le_add (norm_add_le _ _) ?_
              simp only [hIsub, ← map_sub]
              exact le_refl _
        _ ≤ 2 * ‖x - ((ψ n : momDomain W) : W.H)‖
              + |t| * ‖Classical.choose ((ψ n).2 j) - v‖ := by
              rw [norm_U W (spatialTrans j t) (x - ((ψ n : momDomain W) : W.H))]
              have hpair : ‖x - ((ψ n : momDomain W) : W.H)‖
                  + ‖((ψ n : momDomain W) : W.H) - x‖
                  = 2 * ‖x - ((ψ n : momDomain W) : W.H)‖ := by
                rw [norm_sub_rev ((ψ n : momDomain W) : W.H) x]; ring
              rw [hpair]
              refine add_le_add (le_refl _) ?_
              have hint := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := 0) (b := t) (C := ‖Classical.choose ((ψ n).2 j) - v‖)
                (f := fun y : ℝ => W.U (spatialTrans j y) (Classical.choose ((ψ n).2 j) - v))
                (fun y _ => by
                  rw [norm_U W (spatialTrans j y)
                    (Classical.choose ((ψ n).2 j) - v)])
              refine le_trans hint ?_
              have hz : (|t - (0:ℝ)| : ℝ) = |t| := by simp
              rw [hz, mul_comm ‖Classical.choose ((ψ n).2 j) - v‖ |t|]
    have hnorm : Filter.Tendsto (fun n : ℕ => 2 * ‖x - ((ψ n : momDomain W) : W.H)‖
        + |t| * ‖Classical.choose ((ψ n).2 j) - v‖) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2:ℝ) * ‖x - ((ψ n : momDomain W) : W.H)‖)
          Filter.atTop (𝓝 0) := by
        have h := (hx.const_sub x).norm
        simpa using h.const_mul 2
      have h2 : Filter.Tendsto (fun n : ℕ => (|t|) * ‖Classical.choose ((ψ n).2 j) - v‖)
          Filter.atTop (𝓝 0) := by
        have h := (hconv.sub_const v).norm
        simpa using h.const_mul |t|
      simpa using h1.add h2
    have hC : ∀ r : ℝ, 0 < r →
        ‖W.U (spatialTrans j t) x - x - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v‖ < r := by
      intro r hr
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hnorm.eventually (Iio_mem_nhds hr))
      exact lt_of_le_of_lt (hb n) (hn n (le_refl _))
    have hC0 : ‖W.U (spatialTrans j t) x - x
        - ∫ y in (0:ℝ)..t, W.U (spatialTrans j y) v‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      exact lt_irrefl _ (hC _ (by linarith))
    exact sub_eq_zero.mp (norm_eq_zero.mp hC0)
  -- decompose the integral: ∫₀..s U(y) v = s • v + ∫₀..s (U(y) v - v)
  have hdec : ∀ s : ℝ, ∫ y in (0:ℝ)..s, W.U (spatialTrans j y) v
      = (s:ℝ) • v + ∫ y in (0:ℝ)..s, (W.U (spatialTrans j y) v - v) := by
    intro s
    have h1 : ∫ y in (0:ℝ)..s, W.U (spatialTrans j y) v
        = (∫ y in (0:ℝ)..s, (v : W.H))
          + ∫ y in (0:ℝ)..s, (W.U (spatialTrans j y) v - v) := by
      have hpt : Set.EqOn (fun y : ℝ => W.U (spatialTrans j y) v)
          (fun y : ℝ => (v : W.H) + (W.U (spatialTrans j y) v - v)) (Set.uIcc (0:ℝ) s) :=
        fun y _ => by abel
      rw [← intervalIntegral.integral_add
        ((continuous_const).intervalIntegrable 0 s)
        (((continuous_U_spatialTrans W j v).sub continuous_const).intervalIntegrable 0 s),
        intervalIntegral.integral_congr hpt]
    rw [h1, intervalIntegral.integral_const, sub_zero]
  -- the error term tends to 0
  have hrest : Filter.Tendsto (fun s : ℝ =>
      ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (spatialTrans j y) v - v))
      (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 (0:W.H)) := by
    set g : ℝ → W.H := fun y => W.U (spatialTrans j y) v - v with hgdef
    have hg0 : g 0 = 0 := by
      have h : W.U (spatialTrans j 0) v = v := by
        rw [spatialTrans_zero, W.U_one]; rfl
      simpa [hgdef, sub_eq_zero] using h
    have hcontg : Continuous g := (continuous_U_spatialTrans W j v).sub continuous_const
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
  -- assemble: momQ x s = v + error(s) for s ≠ 0
  show Filter.Tendsto (momQ W j x) (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 v)
  have hpoint : ∀ s : ℝ, s ≠ 0 → momQ W j x s
      = v + ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (spatialTrans j y) v - v) := by
    intro s hs0
    rw [momQ, hident s, hdec s, smul_add]
    have hv : ((s:ℂ)⁻¹) • ((s:ℝ) • v) = v := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      show ((s:ℂ)⁻¹ * (s:ℂ)) • v = v
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs0), one_smul]
    rw [hv]
  have hfin : Filter.Tendsto (fun s : ℝ =>
      v + ((s:ℂ)⁻¹) • ∫ y in (0:ℝ)..s, (W.U (spatialTrans j y) v - v))
      (nhdsWithin (0:ℝ) {0}ᶜ) (𝓝 v) := by
    simpa using hrest.const_add v
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hpoint s hs).symm

/-- The momentum domain is closed under graph limits: a strong limit of
momentum-domain states all of whose momentum images converge strongly is again
in the momentum domain. -/
theorem mem_momDomain_of_tendsto {x : W.H} {z : Fin 3 → W.H}
    {ψ : ℕ → momDomain W}
    (hx : Filter.Tendsto (fun n => ((ψ n : momDomain W) : W.H)) Filter.atTop (𝓝 x))
    (hz : ∀ j : Fin 3, Filter.Tendsto (fun n => momMap W j (ψ n)) Filter.atTop (𝓝 (z j))) :
    x ∈ momDomain W := by
  intro j
  exact ⟨Complex.I • z j, isMomPair_of_tendsto W j hx (hz j)⟩

end Judge.DeepMindInvariance
