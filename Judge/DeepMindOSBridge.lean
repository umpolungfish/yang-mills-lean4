module

import Mathlib
import Judge.DeepMindConeKernel
import Judge.DeepMindKernelGram

/-!
# The OS bridge: Euclidean Schwinger layer of the Fock model

`Judge.DeepMindOSBridge` assembles the Euclidean-side Schwinger data that
`OsterwalderSchraderYangMills` consumes, from the landed kernel layers.

This first block lands the **two-point Euclidean kernel** and the record's
short-distance asymptotic-freedom clause at kernel level, together with the
2-point symmetry and Hermiticity clauses.

Design.  The Lorentzian kernels of `Judge.DeepMindConeKernel` realize the
Wightman two-point function as `dmkR d c z = c * (-η(z,z))^{-d}` on the
spacelike cone.  Under Wick rotation the Euclidean two-point function of the
same spectral formula is the function of the Euclidean norm obtained by the
substitution `-η(z,z) = ‖x‖²`; it carries the identical homogeneity
`t^{-2d}` along rays and therefore the identical AF power law
`S₂(λx, 0) → c_P / ‖x‖^{2d}`.  We land that Euclidean kernel `eucK` directly
in real-exponent form, mirror the ConeKernel homogeneity and ray-limit
lemmas, and derive the record-shaped clauses for the 2-point block.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped Real ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory SchwartzMap Set Filter Topology Matrix

namespace DMYangMills

/-! ## Scalar exponent identities -/

/-- `t^{2d} * t^{-2d} = 1` for `t > 0`, with the exponents in their record
shapes (`ℕ`-coerced real exponent for the scaled factor, negative real
exponent for the kernel homogeneity). -/
private theorem scale_cancel (d : ℕ) (t : ℝ) (ht : 0 < t) :
    (t ^ ((2 * d : ℕ) : ℝ)) * t ^ (-(2 * (d : ℝ))) = 1 := by
  have hconv : ((2 * d : ℕ) : ℝ) = (2 * (d : ℝ)) := by push_cast; ring
  rw [hconv, Real.rpow_neg (le_of_lt ht) (2 * (d : ℝ)),
    mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht (2 * (d : ℝ))))]

/-! ## The Euclidean two-point kernel -/

/-- The Euclidean counterpart of the untruncated kernel: `c * (‖x‖²)^{-d}`
away from the origin, `0` at the origin.  This is the Wick rotation of
`dmkR d c`: on spacelike vectors the spectral formula depends only on
`-η(z,z)`, which Wick-rotates to the squared Euclidean norm. -/
noncomputable def eucK (d : ℕ) (c : ℝ) (x : EuclideanSpace4) : ℝ :=
  if x = 0 then 0 else c * (‖x‖ ^ 2) ^ (-(d : ℝ))

theorem eucK_apply (d : ℕ) (c : ℝ) (x : EuclideanSpace4) :
    eucK d c x = if x = 0 then 0 else c * (‖x‖ ^ 2) ^ (-(d : ℝ)) := rfl

theorem eucK_zero (d : ℕ) (c : ℝ) : eucK d c 0 = 0 := by
  rw [eucK_apply, if_pos rfl]

theorem eucK_nonneg (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanSpace4) :
    0 ≤ eucK d c x := by
  rw [eucK_apply]
  split
  · exact le_refl 0
  · apply mul_nonneg hc _
    apply Real.rpow_nonneg (le_of_lt (by positivity : (0 : ℝ) < ‖(x : EuclideanSpace4)‖ ^ 2))

/-- Negation invariance: the kernel is radial. -/
theorem eucK_neg (d : ℕ) (c : ℝ) (x : EuclideanSpace4) :
    eucK d c (-x) = eucK d c x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · have hneg : (-x : EuclideanSpace4) ≠ 0 := fun h => hx (by rw [neg_eq_zero] at h; exact h)
    rw [eucK_apply, eucK_apply, if_neg hneg, if_neg hx, norm_neg]

/-- Exact homogeneity: scaling the argument by `t > 0` multiplies the kernel
by `t^{-2d}`, mirroring `dmkR_smul`. -/
theorem eucK_smul (d : ℕ) (c : ℝ) (t : ℝ) (ht : 0 < t) (x : EuclideanSpace4) :
    eucK d c (t • x) = t ^ (-(2 * (d : ℝ))) * eucK d c x := by
  by_cases hx : x = 0
  · subst hx
    rw [smul_zero, eucK_zero, mul_zero]
  · have hnorm : ‖(t • x : EuclideanSpace4)‖ = t * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have htnz : t • x ≠ 0 := by
      intro h
      refine hx ?_
      have h0 : (t : ℝ) * ‖(x : EuclideanSpace4)‖ = 0 := by
        rw [← hnorm, h, norm_zero]
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact absurd h1 (ne_of_gt ht)
      · exact norm_eq_zero.mp h2
    have h2 : (t ^ 2 : ℝ) ^ (-(d : ℝ)) = t ^ (-(2 * (d : ℝ))) := by
      rw [pow_two, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add ht,
        show (-(d : ℝ)) + -(d : ℝ) = -(2 * (d : ℝ)) from by ring]
    have hscal : (‖(t • x : EuclideanSpace4)‖ ^ 2) ^ (-(d : ℝ))
        = t ^ (-(2 * (d : ℝ))) * (‖(x : EuclideanSpace4)‖ ^ 2) ^ (-(d : ℝ)) := by
      rw [hnorm, mul_pow, Real.mul_rpow (by positivity) (by positivity), h2]
    rw [eucK_apply, if_neg htnz, eucK_apply, if_neg hx, hscal]
    ring

/-- The AF ray limit for the Euclidean kernel: along a ray the scaled quantity
`λ^{2d} * eucK d c (λ • x)` is constant equal to `c * (‖x‖²)^{-d}`. -/
theorem eucK_ray_limit (d : ℕ) (c : ℝ) (x : EuclideanSpace4) (hx : x ≠ 0) :
    Filter.Tendsto (fun t : ℝ => (t ^ ((2 * d : ℕ) : ℝ)) * eucK d c (t • x))
      (𝓝[>] (0 : ℝ)) (𝓝 (c * (‖(x : EuclideanSpace4)‖ ^ 2) ^ (-(d : ℝ)))) := by
  have hconst : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t ^ ((2 * d : ℕ) : ℝ)) * eucK d c (t • x)
        = c * (‖(x : EuclideanSpace4)‖ ^ 2) ^ (-(d : ℝ)) := by
    intro t ht
    have htpos : 0 < t := ht
    rw [eucK_smul d c t htpos x, eucK_apply, if_neg hx, ← mul_assoc,
      scale_cancel d t htpos, one_mul]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hconst t ht).symm

/-! ## The two-point Schwinger function of the model -/

section TwoPoint

variable {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
  (Curv : CurvaturePolynomialAlgebra G)

/-- The Euclidean two-point Schwinger function of the Fock model for the
canonical conjugate label pair: `S₂(conj P, P)(x, y) = eucK (dim P) (c_P) (x - y)`,
the Wick rotation of `dmW2 Curv (Curv.conj P) P` per `dmW2_conjP_P`. -/
noncomputable def schwinger2 (P : Curv.Poly) (x y : EuclideanSpace4) : ℂ :=
  ((eucK (Curv.classicalDim P) (Curv.uv_two_point_coeff P) (x - y) : ℝ) : ℂ)

theorem schwinger2_apply (P : Curv.Poly) (x y : EuclideanSpace4) :
    schwinger2 Curv P x y
      = ((eucK (Curv.classicalDim P) (Curv.uv_two_point_coeff P) (x - y) : ℝ) : ℂ) := rfl

/-- Reality: the two-point function is real-valued. -/
theorem schwinger2_re (P : Curv.Poly) (x y : EuclideanSpace4) :
    (schwinger2 Curv P x y).re
      = eucK (Curv.classicalDim P) (Curv.uv_two_point_coeff P) (x - y) := by
  rw [schwinger2_apply]; simp

/-- Hermiticity of the two-point block: swapping the arguments conjugates the
value, and the value is real, so the block is symmetric. -/
theorem schwinger2_hermitian (P : Curv.Poly) (x y : EuclideanSpace4) :
    schwinger2 Curv P y x = starRingEnd ℂ (schwinger2 Curv P x y) := by
  have hsub : (y - x : EuclideanSpace4) = -(x - y) := (neg_sub x y).symm
  rw [schwinger2_apply, hsub, eucK_neg, schwinger2_apply]
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

/-- Permutation symmetry of the two-point block (the `n = 2` case of OS3:
transposing both label tuple and configuration tuple preserves the value). -/
theorem schwinger2_symm (P : Curv.Poly) (x y : EuclideanSpace4) :
    schwinger2 Curv P y x = schwinger2 Curv P x y := by
  rw [schwinger2_hermitian]
  rw [schwinger2_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

/-- Off the diagonal the two-point function is the explicit power law. -/
theorem schwinger2_offDiagonal (P : Curv.Poly) (x y : EuclideanSpace4) (hxy : x ≠ y) :
    schwinger2 Curv P x y
      = ((Curv.uv_two_point_coeff P) *
          (‖(x - y : EuclideanSpace4)‖ ^ 2) ^ (-(Curv.classicalDim P : ℝ)) : ℝ) := by
  have hsub : (x - y : EuclideanSpace4) ≠ 0 := sub_ne_zero.mpr hxy
  rw [schwinger2_apply, eucK_apply, if_neg hsub]

/-! ### The record-shaped AF clause at the two-point block

For `x ≠ 0` and `d = classicalDim P`, the scaled two-point function along the
ray `λ • x` converges to `c_P / ‖x‖^{2d}`.  This is the 2-point instance of
the record's `os_short_distance_asymptotic_freedom`; the full clause adds the
anomalous exponent `γ` (pinned to zero by the general-G Curv record) and the
vanishing 1-point subtraction, both landing with the field layer. -/

theorem af_two_point (P : Curv.Poly) (x : EuclideanSpace4) (hx : x ≠ 0) :
    Filter.Tendsto
      (fun (scale : ℝ) =>
        (scale ^ ((2 * Curv.classicalDim P : ℕ) : ℝ)) *
          (schwinger2 Curv P (scale • x) 0).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((Curv.uv_two_point_coeff P) / (‖x‖ ^ (2 * Curv.classicalDim P)))) := by
  have hdiv : (Curv.uv_two_point_coeff P) * (‖(x : EuclideanSpace4)‖ ^ 2) ^ (-(Curv.classicalDim P : ℝ))
      = (Curv.uv_two_point_coeff P) / (‖x‖ ^ (2 * Curv.classicalDim P)) := by
    have hneg : (‖(x : EuclideanSpace4)‖ ^ 2 : ℝ) ^ (-(Curv.classicalDim P : ℝ))
        = ((‖(x : EuclideanSpace4)‖ ^ 2) ^ ((Curv.classicalDim P : ℝ)))⁻¹ :=
      Real.rpow_neg (by positivity) (Curv.classicalDim P : ℝ)
    have hnat : (‖(x : EuclideanSpace4)‖ ^ 2 : ℝ) ^ ((Curv.classicalDim P : ℝ))
        = ‖(x : EuclideanSpace4)‖ ^ (2 * Curv.classicalDim P) := by
      rw [pow_two, Real.mul_rpow (le_of_lt (norm_pos_iff.mpr hx)) (by positivity),
        ← Real.rpow_add (norm_pos_iff.mpr hx),
        show ((Curv.classicalDim P : ℝ)) + ((Curv.classicalDim P : ℝ))
            = ((2 * Curv.classicalDim P : ℕ) : ℝ) from by push_cast; ring,
        Real.rpow_natCast]
    rw [hneg, hnat]
    ring
  have hzero : ∀ scale ∈ Set.Ioi (0 : ℝ),
      (scale ^ ((2 * Curv.classicalDim P : ℕ) : ℝ)) * (schwinger2 Curv P (scale • x) 0).re
        = (Curv.uv_two_point_coeff P) / (‖x‖ ^ (2 * Curv.classicalDim P)) := by
    intro scale hscale
    have hspos : 0 < scale := hscale
    have hsub0 : ((scale • x) - 0 : EuclideanSpace4) = scale • x := sub_zero _
    rw [schwinger2_re, hsub0, eucK_smul (Curv.classicalDim P) (Curv.uv_two_point_coeff P)
      scale hspos x, eucK_apply, if_neg hx, ← mul_assoc,
      scale_cancel (Curv.classicalDim P) scale hspos, one_mul, hdiv]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with scale hscale
  exact (hzero scale hscale).symm

end TwoPoint

/-! ### The reflected Gram positivity core (OS2 kernel layer)

For configurations in the strict positive half-space the reflected Gram matrix
of the Euclidean kernel is positive semidefinite.  The reflected difference
`timeReflect x - y` has time coordinate `-(t_x + t_y) < 0`, so the kernel is
never evaluated at the origin, and its squared norm splits as the sum of the
time part and the spatial part.  `Judge.DeepMindKernelGram.kernel_gram_nonneg`
then identifies the reflected Gram form with the momentum-side total square of
the coherent amplitude, which is nonnegative.  This is the kernel-level core of
the record's `os2_reflection_positivity` for single-field blocks. -/

section ReflectedGram

open Real

/-- Spatial part of a Euclidean 4-vector, as a 3-vector. -/
noncomputable def sp3 (x : EuclideanSpace4) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun k : Fin 3 => toCoords x (Fin.succ k))

theorem sp3_apply (x : EuclideanSpace4) (k : Fin 3) :
    (sp3 x : EuclideanSpace ℝ (Fin 3)) k = toCoords x (Fin.succ k) := rfl

theorem toCoords_sub_apply (x y : EuclideanSpace4) (k : Fin 4) :
    toCoords (x - y) k = toCoords x k - toCoords y k := by
  simp [toCoords]

theorem norm_sq_eq_coord_sum (x : EuclideanSpace4) :
    ‖x‖ ^ 2 = ∑ i : Fin 4, (toCoords x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs, sq_abs]; rfl

theorem norm_sq3 (r : EuclideanSpace ℝ (Fin 3)) :
    ‖r‖ ^ 2 = ∑ k : Fin 3, (r k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Real.norm_eq_abs, sq_abs]

theorem reflect_sub_time_coord (x y : EuclideanSpace4) :
    toCoords (timeReflect x - y) 0 = -(toCoords x 0 + toCoords y 0) := by
  rw [toCoords_sub_apply, timeReflect_coords]
  simp
  ring

theorem reflect_sub_nonzero (x y : EuclideanSpace4)
    (hx : 0 < toCoords x 0) (hy : 0 < toCoords y 0) :
    (timeReflect x - y : EuclideanSpace4) ≠ 0 := by
  intro h
  have h0 : toCoords (timeReflect x - y : EuclideanSpace4) 0 = 0 := by
    rw [h]; simp [toCoords]
  rw [reflect_sub_time_coord] at h0
  linarith

theorem norm_reflect_sub (x y : EuclideanSpace4) :
    ‖(timeReflect x - y : EuclideanSpace4)‖ ^ 2
      = (toCoords x 0 + toCoords y 0) ^ 2
        + ‖(sp3 x - sp3 y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
  rw [norm_sq_eq_coord_sum, norm_sq3]
  have ht : toCoords (timeReflect x - y : EuclideanSpace4) 0
      = -(toCoords x 0 + toCoords y 0) := reflect_sub_time_coord x y
  have hsucc : ∀ k : Fin 3, toCoords (timeReflect x - y : EuclideanSpace4) (Fin.succ k)
      = toCoords x (Fin.succ k) - toCoords y (Fin.succ k) := by
    intro k
    rw [toCoords_sub_apply, timeReflect_coords]
    simp
  have hsp : ∀ k : Fin 3, (sp3 x - sp3 y : EuclideanSpace ℝ (Fin 3)) k
      = toCoords x (Fin.succ k) - toCoords y (Fin.succ k) := by
    intro k
    have hsub : ((sp3 x - sp3 y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3)) k
        = (sp3 x : EuclideanSpace ℝ (Fin 3)) k - (sp3 y : EuclideanSpace ℝ (Fin 3)) k := by simp
    rw [hsub, sp3_apply, sp3_apply]
  have hsum1 : ∑ k : Fin 3, toCoords (timeReflect x - y : EuclideanSpace4) (Fin.succ k) ^ 2
      = ∑ k : Fin 3, (toCoords x (Fin.succ k) - toCoords y (Fin.succ k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [hsucc k]
  have hsum2 : ∑ k : Fin 3, (sp3 x - sp3 y : EuclideanSpace ℝ (Fin 3)) k ^ 2
      = ∑ k : Fin 3, (toCoords x (Fin.succ k) - toCoords y (Fin.succ k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [hsp k]
  have hsplit : ∑ i : Fin 4, (toCoords (timeReflect x - y : EuclideanSpace4)) i ^ 2
      = (toCoords (timeReflect x - y : EuclideanSpace4)) 0 ^ 2
        + ∑ k : Fin 3, (toCoords (timeReflect x - y : EuclideanSpace4)) (Fin.succ k) ^ 2 := by
    rw [Fin.sum_univ_succ]
  rw [hsplit, ht, hsum1, hsum2, neg_pow]
  norm_num

/-- The kernel-level OS2 Gram core: for strictly positive-time configurations,
the reflected Gram form of the Euclidean kernel equals the momentum-side total
square of the coherent amplitude, scaled by the coefficient. -/
theorem eucK_reflected_gram (d : ℕ) (hd : 2 ≤ d) (c : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace4) (hx : ∀ k, 0 < toCoords (x k) 0) (f : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
        * (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ)))
      = ((c * (4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
          * ∫ μ in Ioi (0:ℝ), ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
            * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
              * ‖(grF (fun k => toCoords (x k) 0) (fun k => sp3 (x k)) f μ p : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
  have hstep : ∀ i j : Fin n, (starRingEnd ℂ) (f i) * f j
      * (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ))
      = (↑c : ℂ) * ((starRingEnd ℂ) (f i) * f j
        * (((((toCoords (x i) 0 + toCoords (x j) 0) ^ 2
            + ‖(sp3 (x i) - sp3 (x j) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(d : ℝ)) : ℝ) : ℂ))) := by
    intro i j
    have hK : (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ))
        = (↑c : ℂ) * (((((toCoords (x i) 0 + toCoords (x j) 0) ^ 2
            + ‖(sp3 (x i) - sp3 (x j) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(d : ℝ)) : ℝ) : ℂ)) := by
      rw [eucK_apply, if_neg (reflect_sub_nonzero _ _ (hx i) (hx j)), norm_reflect_sub,
        ← Complex.ofReal_mul]
    rw [hK]
    ring
  have hpull : ∀ i : Fin n, (∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
      * (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ)))
      = (↑c : ℂ) * (∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
        * (((((toCoords (x i) 0 + toCoords (x j) 0) ^ 2
            + ‖(sp3 (x i) - sp3 (x j) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(d : ℝ)) : ℝ) : ℂ))) := by
    intro i
    rw [Finset.sum_congr rfl fun j _ => hstep i j,
      ← Finset.mul_sum (Finset.univ : Finset (Fin n)) (fun j => (starRingEnd ℂ) (f i) * f j
        * (((((toCoords (x i) 0 + toCoords (x j) 0) ^ 2
            + ‖(sp3 (x i) - sp3 (x j) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(d : ℝ)) : ℝ) : ℂ)))]
  rw [Finset.sum_congr rfl fun i _ => hpull i,
    ← Finset.mul_sum (Finset.univ : Finset (Fin n)) (fun i => ∑ j : Fin n,
      (starRingEnd ℂ) (f i) * f j
        * (((((toCoords (x i) 0 + toCoords (x j) 0) ^ 2
            + ‖(sp3 (x i) - sp3 (x j) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(d : ℝ)) : ℝ) : ℂ))),
    kernel_gram d hd (fun k => toCoords (x k) 0) (fun k => sp3 (x k)) hx f]

/-- Reflected Gram positivity: the kernel-level OS2 form is real nonnegative for
`c ≥ 0`. -/
theorem eucK_reflected_gram_nonneg (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 ≤ c) {n : ℕ}
    (x : Fin n → EuclideanSpace4) (hx : ∀ k, 0 < toCoords (x k) 0) (f : Fin n → ℂ) :
    (0:ℝ) ≤ (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
        * (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ))).re := by
  have hre : (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (f i) * f j
      * (((eucK d c (timeReflect (x i) - x j) : ℝ) : ℂ))).re
      = (c * (4 / (π * ((d - 2).factorial : ℝ) * 4 ^ d * ((d - 1).factorial : ℝ))
          * ∫ μ in Ioi (0:ℝ), ((μ : ℝ) ^ ((2 * d - 3 : ℕ) : ℝ))
            * ∫ p : EuclideanSpace ℝ (Fin 3), (1 / (2 * sqrt (‖p‖ ^ 2 + μ ^ 2)))
              * ‖(grF (fun k => toCoords (x k) 0) (fun k => sp3 (x k)) f μ p : ℂ)‖ ^ 2) : ℝ) := by
    rw [eucK_reflected_gram d hd c x hx f, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  exact mul_nonneg hc (kernel_gram_nonneg d hd (fun k => toCoords (x k) 0)
    (fun k => sp3 (x k)) hx f)


end ReflectedGram

end DMYangMills
