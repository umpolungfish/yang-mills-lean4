module

import Mathlib
import Judge.DeepMindWightmanKernel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped Real ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory SchwartzMap Set Filter Topology Matrix

namespace DMYangMills

/-! ## The untruncated spacelike two-point kernel

The record's AF clause pins, for fixed spacelike `x ≠ 0` and `P ≠ 0` with
`4 ≤ classicalDim P`, the ray limit

  `λ^(2d) * Re[W2 (conj P, P) (λ • x) - lff-product] → c_P / (-η(x,x))^d`.

The kernel `dmkR d c z` realizes this with **exact** homogeneity: it equals
`c * (-minkowskiInner z z)^(-(d:ℤ))` on the open spacelike cone
`{z | minkowskiInner z z < 0}` and vanishes elsewhere.  Two structural facts
drive the design:

* the spacelike cone is stable under positive scaling, so no cutoff
  bookkeeping is needed on rays: the kernel is *exactly* homogeneous of
  degree `-2d` along every spacelike ray, and the AF limit is the constant
  `c * (-η(x,x))^(-(d:ℤ))`;
* the homogeneity `dmkR d c (t • z) = t^(-(2*d:ℤ)) * dmkR d c z` holds by pure
  algebra from bilinearity of `minkowskiInner`. -/

/-- The real-valued untruncated spacelike kernel: `c * (-η(z,z))^(-d)` where
`η(z,z) < 0`, `0` elsewhere. -/
noncomputable def dmkR (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : ℝ :=
  if minkowskiInner z z < 0 then c * (-minkowskiInner z z) ^ (-(d : ℤ)) else 0

/-- The complex-valued kernel (real-valued, embedded). -/
noncomputable def dmk (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : ℂ := (dmkR d c z : ℂ)

theorem dmkR_apply (d : ℕ) (c : ℝ) (z : MinkowskiSpace) :
    dmkR d c z =
      if minkowskiInner z z < 0 then c * (-minkowskiInner z z) ^ (-(d : ℤ)) else 0 := rfl

theorem dmk_apply (d : ℕ) (c : ℝ) (z : MinkowskiSpace) :
    dmk d c z =
      (if minkowskiInner z z < 0 then c * (-minkowskiInner z z) ^ (-(d : ℤ)) else 0 : ℝ) := rfl

theorem dmk_coe (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : dmk d c z = (dmkR d c z : ℂ) := rfl

theorem dmk_re (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : (dmk d c z).re = dmkR d c z := by
  simp [dmk]

theorem dmkR_nonneg (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (z : MinkowskiSpace) : 0 ≤ dmkR d c z := by
  rw [dmkR_apply]
  split
  · next h =>
      apply mul_nonneg hc _
      apply zpow_nonneg (le_of_lt (by linarith : (0:ℝ) < -minkowskiInner z z))
  · exact le_refl 0

/-! ### Homogeneity of the kernel -/

/-- Exact homogeneity: scaling the argument by `t > 0` multiplies the kernel by
`t^(-(2*d:ℤ))`. -/
theorem dmkR_smul (d : ℕ) (c : ℝ) (t : ℝ) (ht : 0 < t) (z : MinkowskiSpace) :
    dmkR d c (t • z) = t ^ (-(2 * (d : ℤ))) * dmkR d c z := by
  have hquad : -minkowskiInner (t • z) (t • z) = t * t * -minkowskiInner z z := by
    rw [minkowskiInner_smul_smul z z t t]
    ring
  have h2 : (0:ℝ) < t * t := by nlinarith
  by_cases hsp : minkowskiInner z z < 0
  · have hA : 0 < -minkowskiInner z z := by linarith
    have hposlt : minkowskiInner (t • z) (t • z) < 0 := by
      have hprod : (0:ℝ) < t * t * (-minkowskiInner z z) := by nlinarith
      have hneg : (0:ℝ) < -minkowskiInner (t • z) (t • z) := by rw [hquad]; linarith
      linarith
    have hne : (t : ℝ) ≠ 0 := ne_of_gt ht
    have key : ((t * t : ℝ) ^ (-(d : ℤ))) = t ^ (-(2 * (d : ℤ))) := by
      rw [mul_zpow, ← zpow_add₀ hne]
      push_cast
      ring
    rw [dmkR_apply, dmkR_apply, if_pos hsp, if_pos hposlt, hquad, mul_zpow, key]
    ring
  · have hnot : ¬ (minkowskiInner (t • z) (t • z) < 0) := by
      intro hA
      have h2w : (0:ℝ) ≤ t * t := by nlinarith
      have hge' : -minkowskiInner z z ≤ 0 := by
        have hb := not_lt.mp hsp
        linarith
      have hprod : t * t * (-minkowskiInner z z) ≤ 0 := by nlinarith
      have hle : -minkowskiInner (t • z) (t • z) ≤ 0 := by rw [hquad]; linarith
      linarith
    rw [dmkR_apply, dmkR_apply, if_neg hsp, if_neg hnot, mul_zero]

/-! ### The AF ray limit -/

/-- The AF ray limit for the untruncated kernel: along a spacelike ray the
scaled quantity `λ^(2d) * dmkR d c (λ • x)` is *constant* equal to
`c * (-η(x,x))^(-(d:ℤ))`, so the limit is that constant. -/
theorem dmkR_ray_limit (d : ℕ) (c : ℝ) (x : MinkowskiSpace)
    (hsp : minkowskiInner x x < 0) :
    Filter.Tendsto (fun t : ℝ => (t ^ (2 * (d : ℕ)) : ℝ) * dmkR d c (t • x))
      (𝓝[>] (0:ℝ)) (𝓝 (c * (-minkowskiInner x x) ^ (-(d : ℤ)))) := by
  have hA : 0 < -minkowskiInner x x := by linarith
  have hconst : ∀ t ∈ Set.Ioi (0:ℝ),
      (t ^ (2 * (d : ℕ)) : ℝ) * dmkR d c (t • x) = c * (-minkowskiInner x x) ^ (-(d : ℤ)) := by
    intro t ht
    have htpos : 0 < t := ht
    rw [dmkR_smul d c t htpos x, dmkR_apply, if_pos hsp]
    have hz : ((t ^ (2 * (d : ℕ)) : ℝ) * t ^ (-(2 * (d : ℤ))) : ℝ) = 1 := by
      have hne : (t : ℝ) ≠ 0 := ne_of_gt htpos
      rw [← zpow_natCast, ← zpow_add₀ hne]
      push_cast
      have s0 : ((2 * ((d : ℕ) : ℤ) + -(2 * ((d : ℕ) : ℤ))) : ℤ) = 0 := by push_cast; ring
      rw [s0, zpow_zero]
    rw [← mul_assoc, hz, one_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hconst t ht).symm

/-! ### The record-level AF instance

With the designed two-point kernel `dmW2` and the vanishing vacuum-vacuum
slice of the local field form, the record's `short_distance_asymptotic_freedom`
clause holds for every `P` with vanishing anomalous exponent (which the
general-G Curv record pins globally). -/

section AFInstance

variable {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
  (Curv : CurvaturePolynomialAlgebra G)

/-- The designed Wightman two-point kernel: `W2 (P, Q) (z) = dmk (dim P) (c_Q) z`.
For the AF pair `(conj P, P)` this is `dmk (dim P) (c_P) z` by `dim_conj`. -/
noncomputable def dmW2 (P Q : Curv.Poly) (z : {z : MinkowskiSpace // z ≠ 0}) : ℂ :=
  dmk (Curv.classicalDim P) (Curv.uv_two_point_coeff Q) z

theorem dmW2_apply (P Q : Curv.Poly) (z : {z : MinkowskiSpace // z ≠ 0}) :
    dmW2 Curv P Q z = dmk (Curv.classicalDim P) (Curv.uv_two_point_coeff Q) z := rfl

theorem dmW2_conjP_P (P : Curv.Poly) (z : {z : MinkowskiSpace // z ≠ 0}) :
    dmW2 Curv (Curv.conj P) P z = dmk (Curv.classicalDim P) (Curv.uv_two_point_coeff P) z := by
  rw [dmW2_apply, Curv.dim_conj]

/-- Spacelike separation from the origin is the negativity of the self-form. -/
theorem spacelike_zero_iff (x : MinkowskiSpace) :
    SpacelikeSeparated x 0 ↔ minkowskiInner x x < 0 := by
  have hfun : (fun μ : Fin 4 => toCoords x μ - toCoords 0 μ) = toCoords x := by
    funext μ
    simp [toCoords]
  have hr : ofCoords (toCoords x) = x := by simp [ofCoords, toCoords]
  unfold SpacelikeSeparated
  simp only [hfun]
  rw [hr]

/-- The record-level AF instance: with the vacuum-vacuum slice of the local
field form vanishing on the ray, the AF clause holds for every `P` with
`anomalous_exponent P = 0`, `4 ≤ dim P`. -/
theorem dm_af_instance (P : Curv.Poly) (x : MinkowskiSpace) (hx : x ≠ 0)
    (hsp : SpacelikeSeparated x 0) (hP : P ≠ 0) (hd : 4 ≤ Curv.classicalDim P)
    (hγ : Curv.anomalous_exponent P = 0)
    (l1 : MinkowskiSpace → ℂ) (l2 : ℂ)
    (hzero : ∀ s : ℝ, 0 < s → l1 (s • x) * l2 = 0) :
    Filter.Tendsto
      (fun (scale : ℝ) =>
        if h_scale : scale ≠ 0 then
          have h_scaled : scale • x ≠ 0 := smul_ne_zero h_scale hx
          (scale ^ (2 * Curv.classicalDim P)) * ((-Real.log scale) ^ (Curv.anomalous_exponent P)) *
          (dmW2 Curv (Curv.conj P) P ⟨scale • x, h_scaled⟩ -
            l1 (scale • x) * l2).re
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Curv.uv_two_point_coeff P / ((-minkowskiInner x x) ^ Curv.classicalDim P))) := by
  have hsp' : minkowskiInner x x < 0 := (spacelike_zero_iff x).mp hsp
  -- On the punctured right ray the integrand is the constant-times-ray-kernel.
  have heq : ∀ s ∈ Set.Ioi (0:ℝ),
      (if h_scale : (s:ℝ) ≠ 0 then
        (s ^ (2 * Curv.classicalDim P)) * ((-Real.log s) ^ (Curv.anomalous_exponent P)) *
        (dmW2 Curv (Curv.conj P) P ⟨s • x, smul_ne_zero h_scale hx⟩ -
          l1 (s • x) * l2).re
      else 0)
      = (s ^ (2 * Curv.classicalDim P)) * dmkR (Curv.classicalDim P)
          (Curv.uv_two_point_coeff P) (s • x) := by
    intro s hs
    have hspos : 0 < s := hs
    have hne : s ≠ 0 := ne_of_gt hspos
    rw [dif_pos hne]
    have hγ0 : (-Real.log s) ^ (Curv.anomalous_exponent P) = 1 := by
      rw [hγ, Real.rpow_zero]
    have hzero' : l1 (s • x) * l2 = 0 := hzero s hspos
    rw [hγ0, hzero', sub_zero, mul_one, dmW2_conjP_P, dmk_re]
  -- c_P * a^(-d) = c_P / a^d
  have hval_eq : Curv.uv_two_point_coeff P * (-minkowskiInner x x) ^ (-(Curv.classicalDim P : ℤ))
      = Curv.uv_two_point_coeff P / ((-minkowskiInner x x) ^ Curv.classicalDim P) := by
    rw [_root_.zpow_neg, zpow_natCast, div_eq_inv_mul, mul_comm]
  -- The constant limit from exact homogeneity.
  have hlim : Filter.Tendsto
      (fun s : ℝ => (s ^ (2 * Curv.classicalDim P)) *
        dmkR (Curv.classicalDim P) (Curv.uv_two_point_coeff P) (s • x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Curv.uv_two_point_coeff P / ((-minkowskiInner x x) ^ Curv.classicalDim P))) := by
    rw [show (Curv.uv_two_point_coeff P / ((-minkowskiInner x x) ^ Curv.classicalDim P))
        = Curv.uv_two_point_coeff P * (-minkowskiInner x x) ^ (-(Curv.classicalDim P : ℤ)) from
      hval_eq.symm]
    exact dmkR_ray_limit (Curv.classicalDim P) (Curv.uv_two_point_coeff P) x hsp'
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heq s hs).symm

end AFInstance

end DMYangMills
