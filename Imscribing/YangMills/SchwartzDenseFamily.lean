module

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Imscribing.YangMills.AsymptoticFreedomAndOSClosure

/-!
# Countable dense sequence in `EuclideanSchwartz n` for the extraction seminorms

Constructs, for each arity `n`, a sequence `D : ℕ → EuclideanSchwartz n` dense for the
extraction seminorm family:

`∑ j ∈ range (8*n+1), C(8n, j) * SchwartzMap.seminorm ℂ j 0 (f - D k) < ε`.

The construction uses no smooth approximation theory. The weighted compactification

`f ↦ (u ↦ j ↦ (‖u‖/(1-‖u‖))^j * f ((1/(1-‖u‖)) • u))` on the open unit ball, `0` on the sphere,

maps `EuclideanSchwartz n` continuously into `C(closedBall 0 1, Fin (8n+1) → ℂ)`, a separable
metric space (Schwartz decay gives the continuous boundary extension), and every order-`0`
seminorm of `f - g` is bounded by the distance of the two transforms. Pulling a countable
dense sequence of the range back along the transform gives the family.
-/

namespace Imscribing.YangMills.SchwartzDenseFamily

open Metric Set TopologicalSpace Filter
open Imscribing.YangMills.ContinuumInterfaces
open scoped Topology SchwartzMap

noncomputable section

/-- The compact parameter ball in `Fin n → Spacetime4`. -/
abbrev DenseBall (n : ℕ) := Metric.closedBall (0 : Fin n → Spacetime4) 1

/-- Radial inverse `(1/(1-‖u‖)) • u` of the radial parametrization, on the open unit ball. -/
def radInv {n : ℕ} (u : Fin n → Spacetime4) : Fin n → Spacetime4 :=
  (1 / (1 - ‖u‖)) • u

lemma norm_radInv {n : ℕ} {u : Fin n → Spacetime4} (hu : ‖u‖ < 1) :
    ‖radInv u‖ = ‖u‖ / (1 - ‖u‖) := by
  unfold radInv
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) (by linarith))]
  ring

lemma radInv_smul_inv {n : ℕ} (x : Fin n → Spacetime4) :
    radInv ((1 / (1 + ‖x‖)) • x) = x := by
  have hx : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hnu : ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ = ‖x‖ / (1 + ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  unfold radInv
  have hsub : (1 : ℝ) - ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ = 1 / (1 + ‖x‖) := by
    rw [hnu]
    calc (1 : ℝ) - ‖x‖ / (1 + ‖x‖)
        = (1 + ‖x‖) / (1 + ‖x‖) - ‖x‖ / (1 + ‖x‖) := by rw [div_self (ne_of_gt hx)]
      _ = ((1 + ‖x‖) - ‖x‖) / (1 + ‖x‖) := by ring
      _ = 1 / (1 + ‖x‖) := by ring
  rw [hsub, smul_smul]
  have hmul : (1 / (1 / (1 + ‖x‖))) * (1 / (1 + ‖x‖)) = 1 := by field_simp
  rw [hmul, one_smul]

/-- The radial ratio `‖u‖ / (1 - ‖u‖)`, kept in `ℝ` so the slice power stays real. -/
def sliceRatio {n : ℕ} (u : DenseBall n) : ℝ :=
  ‖(u : Fin n → Spacetime4)‖ / (1 - ‖(u : Fin n → Spacetime4)‖)

/-- The order-`0` weighted slice transform on the compact unit ball. -/
def weightedSlice {n : ℕ} (j : ℕ) (f : EuclideanSchwartz n) (u : DenseBall n) : ℂ :=
  if ‖(u : Fin n → Spacetime4)‖ < 1 then
    (((sliceRatio u) ^ j : ℝ) : ℂ) * f (radInv (u : Fin n → Spacetime4))
  else 0

lemma continuous_weightedSlice {n : ℕ} (j : ℕ) (f : EuclideanSchwartz n) :
    Continuous (weightedSlice (n := n) j f) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hlt : ‖(u : Fin n → Spacetime4)‖ < 1
  · -- Interior point: the function coincides near `u` with a continuous composition.
    have hV : {v : DenseBall n | ‖(v : Fin n → Spacetime4)‖ < 1} ∈ 𝓝 u :=
      (isOpen_lt (continuous_subtype_val.norm) continuous_const).mem_nhds hlt
    have key : (fun v : DenseBall n =>
          (((sliceRatio v) ^ j : ℝ) : ℂ) * f (radInv (v : Fin n → Spacetime4)))
        =ᶠ[𝓝 u] weightedSlice (n := n) j f := by
      filter_upwards [hV] with v hv
      simp only [weightedSlice, if_pos hv]
    have hn : ContinuousAt (fun v : DenseBall n => ‖(v : Fin n → Spacetime4)‖) u :=
      (continuous_subtype_val.norm).continuousAt
    have hden0 : ((1 : ℝ) - ‖(u : Fin n → Spacetime4)‖) ≠ 0 := by
      have h1 : ((1 : ℝ) - ‖(u : Fin n → Spacetime4)‖) > 0 := by linarith
      exact ne_of_gt h1
    have ht : ContinuousAt (fun v : DenseBall n =>
        (1 : ℝ) / (1 - ‖(v : Fin n → Spacetime4)‖)) u :=
      ContinuousAt.div (f := fun _ : DenseBall n => (1 : ℝ))
        (g := fun v : DenseBall n => (1 : ℝ) - ‖(v : Fin n → Spacetime4)‖)
        continuousAt_const (continuousAt_const.sub hn) hden0
    have hrad : ContinuousAt (fun v : DenseBall n => radInv (v : Fin n → Spacetime4)) u := by
      unfold radInv
      exact ht.smul continuous_subtype_val.continuousAt
    have hfs : ContinuousAt (fun v : DenseBall n =>
        f (radInv (v : Fin n → Spacetime4))) u :=
      (f.continuous.continuousAt).comp hrad
    have hr : ContinuousAt (fun v : DenseBall n => (sliceRatio v : ℝ)) u :=
      ContinuousAt.div (f := fun v : DenseBall n => ‖(v : Fin n → Spacetime4)‖)
        (g := fun v : DenseBall n => (1 : ℝ) - ‖(v : Fin n → Spacetime4)‖)
        hn (continuousAt_const.sub hn) hden0
    have hpow : ContinuousAt (fun v : DenseBall n =>
        (((sliceRatio v) ^ j : ℝ) : ℂ)) u := by
      have h1 : ContinuousAt (fun v : DenseBall n => (sliceRatio v : ℝ) ^ j) u := hr.pow j
      exact Complex.continuous_ofReal.continuousAt.comp h1
    have hcont : ContinuousAt (fun v : DenseBall n =>
        (((sliceRatio v) ^ j : ℝ) : ℂ) * f (radInv (v : Fin n → Spacetime4))) u :=
      hpow.mul hfs
    exact hcont.congr key
  · -- Boundary point: `‖u‖ = 1`, the slice vanishes there and decays like `1 - ‖v‖`.
    have hu1 : ‖(u : Fin n → Spacetime4)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hlt)
    obtain ⟨C, hCpos, hC⟩ := f.decay (j + 1) 0
    have hslice_u : weightedSlice (n := n) j f u = 0 := if_neg hlt
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hδpos : (0 : ℝ) < min (1 / 2 : ℝ) (ε / (2 * C + 1)) := by positivity
    refine Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos)) ?_
    intro v hv
    have hvu : dist (v : DenseBall n) u = dist (v : Fin n → Spacetime4) (u : Fin n → Spacetime4) :=
      rfl
    have hdist_le : 1 - ‖(v : Fin n → Spacetime4)‖ ≤
        dist (v : Fin n → Spacetime4) (u : Fin n → Spacetime4) := by
      have h1 := abs_norm_sub_norm_le (u : Fin n → Spacetime4) (v : Fin n → Spacetime4)
      calc 1 - ‖(v : Fin n → Spacetime4)‖ ≤ |1 - ‖(v : Fin n → Spacetime4)‖| := le_abs_self _
        _ = |‖(u : Fin n → Spacetime4)‖ - ‖(v : Fin n → Spacetime4)‖| := by rw [hu1]
        _ ≤ ‖(u : Fin n → Spacetime4) - (v : Fin n → Spacetime4)‖ := h1
        _ = dist (v : Fin n → Spacetime4) (u : Fin n → Spacetime4) := by
              rw [dist_eq_norm, norm_sub_rev]
    have hhalf : (1 : ℝ) / 2 ≤ ‖(v : Fin n → Spacetime4)‖ := by
      have hδ12 : dist (v : Fin n → Spacetime4) (u : Fin n → Spacetime4) < 1 / 2 := by
        rw [← hvu]
        exact lt_of_lt_of_le hv (min_le_left _ _)
      have hlt12 : 1 - ‖(v : Fin n → Spacetime4)‖ < 1 / 2 :=
        lt_of_le_of_lt hdist_le hδ12
      linarith
    by_cases hvlt : ‖(v : Fin n → Spacetime4)‖ < 1
    · have hvn : (0 : ℝ) < 1 - ‖(v : Fin n → Spacetime4)‖ := by linarith
      have hkey : ‖weightedSlice (n := n) j f v‖ ≤
          2 * C * (1 - ‖(v : Fin n → Spacetime4)‖) := by
        simp only [weightedSlice, if_pos hvlt]
        set X := radInv ((v : Fin n → Spacetime4)) with hX
        have hxnorm : ‖X‖ = sliceRatio v := norm_radInv hvlt
        have hxpos : (0 : ℝ) < ‖X‖ := by
          rw [hxnorm]
          exact div_pos (by linarith) hvn
        have hdec : ‖X‖ ^ (j + 1) * ‖f X‖ ≤ C := by
          have h3 := hC X
          rw [norm_iteratedFDeriv_zero] at h3
          exact h3
        have hstep : ‖X‖ ^ j * ‖f X‖ ≤ C / ‖X‖ := by
          have h2 : ‖X‖ ^ j * ‖f X‖ * ‖X‖ ≤ C := by
            calc ‖X‖ ^ j * ‖f X‖ * ‖X‖ = ‖X‖ ^ (j + 1) * ‖f X‖ := by ring
              _ ≤ C := hdec
          exact (le_div_iff₀ hxpos).mpr h2
        have hsr_nn : (0 : ℝ) ≤ sliceRatio v := by
          unfold sliceRatio
          exact div_nonneg (norm_nonneg _) hvn.le
        calc ‖(((sliceRatio v) ^ j : ℝ) : ℂ) * f X‖
            = (sliceRatio v) ^ j * ‖f X‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hsr_nn j)]
          _ = ‖X‖ ^ j * ‖f X‖ := by rw [← hxnorm]
          _ ≤ C / ‖X‖ := hstep
          _ = C * (1 - ‖(v : Fin n → Spacetime4)‖) / ‖(v : Fin n → Spacetime4)‖ := by
              rw [hxnorm]
              simp only [sliceRatio]
              field_simp
          _ ≤ 2 * C * (1 - ‖(v : Fin n → Spacetime4)‖) := by
              have hvpos : (0 : ℝ) < ‖(v : Fin n → Spacetime4)‖ := by linarith
              have h1 : (1 : ℝ) / ‖(v : Fin n → Spacetime4)‖ ≤ 2 :=
                (div_le_iff₀ hvpos).mpr (by linarith)
              calc C * (1 - ‖(v : Fin n → Spacetime4)‖) / ‖(v : Fin n → Spacetime4)‖
                  = C * (1 - ‖(v : Fin n → Spacetime4)‖) *
                      (1 / ‖(v : Fin n → Spacetime4)‖) := by field_simp
                _ ≤ C * (1 - ‖(v : Fin n → Spacetime4)‖) * 2 :=
                      mul_le_mul_of_nonneg_left h1
                        (mul_nonneg (by positivity) hvn.le)
                _ = 2 * C * (1 - ‖(v : Fin n → Spacetime4)‖) := by ring
      calc dist (weightedSlice (n := n) j f v) (weightedSlice (n := n) j f u)
          = ‖weightedSlice (n := n) j f v - weightedSlice (n := n) j f u‖ := dist_eq_norm _ _
        _ = ‖weightedSlice (n := n) j f v‖ := by rw [hslice_u, sub_zero]
        _ ≤ 2 * C * (1 - ‖(v : Fin n → Spacetime4)‖) := hkey
        _ ≤ 2 * C * dist (v : Fin n → Spacetime4) (u : Fin n → Spacetime4) :=
              mul_le_mul_of_nonneg_left hdist_le (by positivity)
        _ = 2 * C * dist (v : DenseBall n) u := by rw [hvu]
        _ < 2 * C * min (1 / 2 : ℝ) (ε / (2 * C + 1)) :=
              mul_lt_mul_of_pos_left hv (by positivity)
        _ ≤ ε := by
              calc 2 * C * min (1 / 2 : ℝ) (ε / (2 * C + 1))
                  ≤ 2 * C * (ε / (2 * C + 1)) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
                _ ≤ ε := by
                      rw [mul_div_assoc']
                      refine (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C + 1)).mpr ?_
                      have hεpos : (0 : ℝ) < ε := hε
                      nlinarith
    · have hv0 : weightedSlice (n := n) j f v = 0 := if_neg hvlt
      rw [hv0, hslice_u, dist_self]
      exact hε

/-- The weighted compactification transform into `C(DenseBall n, Fin (8n+1) → ℂ)`. -/
def weightedTransform {n : ℕ} (f : EuclideanSchwartz n) :
    C(DenseBall n, Fin (8 * n + 1) → ℂ) where
  toFun u j := weightedSlice (j : ℕ) f u
  continuous_toFun := continuous_pi fun j => continuous_weightedSlice (j : ℕ) f

/-- On a compact domain the uniform distance dominates every pointwise distance. -/
lemma cmap_dist_ge_pointwise {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [PseudoMetricSpace Y] (F G : C(K, Y)) (u : K) : dist (F u) (G u) ≤ dist F G :=
  (ContinuousMap.dist_le (by positivity)).mp le_rfl u

/-- On a finite product the uniform distance dominates every component distance. -/
lemma pi_dist_ge_component {m : ℕ} (x y : Fin m → ℂ) (j : Fin m) :
    dist (x j) (y j) ≤ dist x y := by
  by_contra hne
  push_neg at hne
  have h0 : (0 : ℝ) < dist (x j) (y j) := lt_of_le_of_lt dist_nonneg hne
  exact absurd ((dist_pi_lt_iff h0).mp hne j) (lt_irrefl _)

/-- Every order-`0` Schwartz seminorm of `f - g` is dominated by the distance of the
    weighted compactification transforms. -/
lemma seminorm_le_dist_transform {n : ℕ} (f g : EuclideanSchwartz n) (j : ℕ)
    (hj : j < 8 * n + 1) :
    SchwartzMap.seminorm ℂ j 0 (f - g) ≤
      dist (weightedTransform f) (weightedTransform g) := by
  refine SchwartzMap.seminorm_le_bound ℂ j 0 (f - g) dist_nonneg fun x => ?_
  rw [norm_iteratedFDeriv_zero]
  have hxpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hu_mem : (1 / (1 + ‖x‖)) • x ∈ Metric.closedBall (0 : Fin n → Spacetime4) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 1 / (1 + ‖x‖) by positivity), mul_comm,
      mul_div_assoc' ‖x‖ 1 (1 + ‖x‖), mul_one]
    exact (div_le_one hxpos).mpr (by have := norm_nonneg (x : Fin n → Spacetime4); linarith)
  have hbody_norm : ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ = ‖x‖ / (1 + ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hbody_lt : ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ < 1 := by
    rw [hbody_norm]
    exact (div_lt_one hxpos).mpr (by have := norm_nonneg (x : Fin n → Spacetime4); linarith)
  have hrat : ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ /
      (1 - ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖) = ‖x‖ := by
    rw [hbody_norm]
    field_simp
    ring
  have hrad : radInv ((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4) = x :=
    radInv_smul_inv x
  have hval : ∀ F : EuclideanSchwartz n,
      weightedTransform F ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩ ⟨j, hj⟩
        = (((‖x‖ ^ j : ℝ) : ℂ)) * F x := by
    intro F
    have hrfl : weightedTransform F ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩ ⟨j, hj⟩
        = weightedSlice j F ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩ := rfl
    rw [hrfl]
    show (if ‖((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4)‖ < 1 then
        (((sliceRatio ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩) ^ j : ℝ) : ℂ) *
          F (radInv ((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4))
      else 0) = (((‖x‖ ^ j : ℝ) : ℂ)) * F x
    rw [if_pos hbody_lt]
    simp only [sliceRatio]
    rw [hrat, hrad]
  calc ‖x‖ ^ j * ‖(f - g) x‖
      = dist ((weightedTransform f ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩) ⟨j, hj⟩)
          ((weightedTransform g ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩) ⟨j, hj⟩) := by
        rw [hval f, hval g, SchwartzMap.sub_apply, dist_eq_norm]
        have hexpn : ((‖x‖ ^ j : ℝ) * f x - (‖x‖ ^ j : ℝ) * g x)
            = (((‖x‖ ^ j : ℝ) : ℂ)) • (f x - g x) := by
          rw [smul_eq_mul, mul_sub]
        rw [hexpn, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) j)]
    _ ≤ dist (weightedTransform f ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩)
          (weightedTransform g ⟨((1 / (1 + ‖x‖)) • x : Fin n → Spacetime4), hu_mem⟩) :=
        pi_dist_ge_component _ _ ⟨j, hj⟩
    _ ≤ dist (weightedTransform f) (weightedTransform g) :=
        cmap_dist_ge_pointwise _ _ _

/-- **Countable dense sequence in `EuclideanSchwartz n`** for the extraction seminorms:
    for every `f` and `ε > 0` some element `D k` of the sequence satisfies
    `∑ j ∈ range (8*n+1), C(8n, j) * SchwartzMap.seminorm ℂ j 0 (f - D k) < ε`. -/
theorem exists_schwartz_dense_seq (n : ℕ) :
    ∃ D : ℕ → EuclideanSchwartz n, ∀ (f : EuclideanSchwartz n) (ε : ℝ), 0 < ε →
      ∃ k : ℕ, ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) *
          SchwartzMap.seminorm ℂ j 0 (f - D k) < ε := by
  classical
  set T : EuclideanSchwartz n → C(DenseBall n, Fin (8 * n + 1) → ℂ) := weightedTransform with hT
  haveI : Nonempty ↥(Set.range T) := ⟨⟨T 0, Set.mem_range_self 0⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (↥(Set.range T))
  refine ⟨fun k => Classical.choose (u k).2, fun f ε hε => ?_⟩
  have hCsum : (0 : ℝ) < ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) := by
    have h1 : ((8 * n).choose 0 : ℝ) ≤
        ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (by omega))
    rw [Nat.choose_zero_right, Nat.cast_one] at h1
    linarith
  obtain ⟨k, hk⟩ := (Metric.denseRange_iff).mp hu ⟨T f, Set.mem_range_self f⟩
    (ε / ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ)) (by positivity)
  have hD : T (Classical.choose (u k).2) = (u k : C(DenseBall n, Fin (8 * n + 1) → ℂ)) :=
    Classical.choose_spec (u k).2
  have hdist_lt : dist (T f) (T (Classical.choose (u k).2)) <
      ε / ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) := by
    have h2 : dist (⟨T f, Set.mem_range_self f⟩ : ↥(Set.range T)) (u k)
        = dist (T f) ((u k : C(DenseBall n, Fin (8 * n + 1) → ℂ))) := rfl
    rw [hD, ← h2]
    exact hk
  refine ⟨k, ?_⟩
  calc ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) *
        SchwartzMap.seminorm ℂ j 0 (f - Classical.choose (u k).2)
      ≤ ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) *
          dist (T f) (T (Classical.choose (u k).2)) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left
            (seminorm_le_dist_transform f _ j (Finset.mem_range.mp hj)) (by positivity)
    _ = (∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ)) *
          dist (T f) (T (Classical.choose (u k).2)) := (Finset.sum_mul _ _ _).symm
    _ < (∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ)) *
          (ε / ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ)) :=
          mul_lt_mul_of_pos_left hdist_lt hCsum
    _ = ε := by field_simp

end

end Imscribing.YangMills.SchwartzDenseFamily

#print axioms Imscribing.YangMills.SchwartzDenseFamily.norm_radInv
#print axioms Imscribing.YangMills.SchwartzDenseFamily.radInv_smul_inv
#print axioms Imscribing.YangMills.SchwartzDenseFamily.continuous_weightedSlice
#print axioms Imscribing.YangMills.SchwartzDenseFamily.cmap_dist_ge_pointwise
#print axioms Imscribing.YangMills.SchwartzDenseFamily.pi_dist_ge_component
#print axioms Imscribing.YangMills.SchwartzDenseFamily.seminorm_le_dist_transform
#print axioms Imscribing.YangMills.SchwartzDenseFamily.exists_schwartz_dense_seq
