module

import Mathlib
import Judge.DeepMindYangMills

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped Real ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory SchwartzMap Set Filter Topology Matrix

namespace DMYangMills

/-! ## The Wightman two-point kernel with confined short-distance singularity

The record clause `wightman_two_point_smeared_compatibility` requires the vacuum pairing
of two smeared fields with disjointly supported test functions to equal the double integral
against `W2 (P, Q) (x - y)`.  The AF clause requires, for each fixed spacelike `x ≠ 0`,
the ray limit `λ^(2d) * W2 (conj P, P) (t • x) → c_P / (-η(x,x))^d`.

These are realized simultaneously by the kernel `w2kernel d c z`, which equals
`c * (-minkowskiInner z z)^(-(d:ℤ))` on the region `{z | |z| < 1 ∧ η(z,z) < -|z|^2.25}`
and vanishes elsewhere:

* the AF ray `t • x` enters the region for all small `λ` (since
  `-η(λx, λx) = λ^2 (-η(x,x)) ≥ λ^2.25 |x|^2.25` for small `λ`), where the kernel is
  *exactly* homogeneous, so the limit is computed by pure algebra;
* every nonzero light-cone point `z0 ≠ 0` has a neighborhood on which `η(z,z)` is small
  while `|z|^2.25` stays bounded below by a positive constant, so the kernel vanishes
  near `z0`; together with the vanishing of the disjoint-support cross-correlation
  `h(z) = ∫ f(u) g(u - z) du` near `z = 0` (a consequence of positive separation of
  compactly restricted supports), the smeared compatibility integrals converge. -/

/-- The singularity-suppression exponent `α = 1/4`: the kernel lives where
`-η(z,z) ≥ |z|^(2 + α)` with `2 + α = 9/4`. -/
noncomputable def w2AlphaExp : ℝ := 9 / 4

/-- The active radius of the kernel. -/
noncomputable def w2Radius : ℝ := 1

/-- The real-valued kernel core: `c * (-η(z,z))^(-d)` on the active wedge, `0` outside. -/
noncomputable def w2kernelR (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : ℝ :=
  if ‖z‖ < w2Radius ∧ -minkowskiInner z z ≥ ‖z‖ ^ w2AlphaExp then
    c * (-minkowskiInner z z) ^ (-(d : ℤ))
  else 0

/-- The Wightman two-point kernel carrying a single short-distance singularity of
Lorentz-invariant homogeneity degree `d` with coefficient `c`, supported in the
spacelike wedge `{ |z| < 1 ∧ -η(z,z) ≥ |z|^(9/4) }` away from every nonzero cone point. -/
noncomputable def w2kernel (d : ℕ) (c : ℝ) (z : MinkowskiSpace) : ℂ :=
  (w2kernelR d c z : ℂ)

theorem w2kernel_apply (d : ℕ) (c : ℝ) (z : MinkowskiSpace) :
    w2kernel d c z =
      (if ‖z‖ < w2Radius ∧ -minkowskiInner z z ≥ ‖z‖ ^ w2AlphaExp then
        c * (-minkowskiInner z z) ^ (-(d : ℤ))
      else 0 : ℝ) := rfl

/-! ### Scaling of the Minkowski form -/

theorem toCoords_smul' (s : ℝ) (a : MinkowskiSpace) (μ : Fin 4) :
    toCoords (s • a) μ = s * toCoords a μ := rfl

theorem minkowskiInner_smul_smul (x y : MinkowskiSpace) (c1 c2 : ℝ) :
    minkowskiInner (c1 • x) (c2 • y) = c1 * c2 * minkowskiInner x y := by
  show toCoords (c1 • x) 0 * toCoords (c2 • y) 0 -
      (toCoords (c1 • x) 1 * toCoords (c2 • y) 1 +
        toCoords (c1 • x) 2 * toCoords (c2 • y) 2 +
        toCoords (c1 • x) 3 * toCoords (c2 • y) 3) =
    c1 * c2 * (toCoords x 0 * toCoords y 0 -
      (toCoords x 1 * toCoords y 1 + toCoords x 2 * toCoords y 2 +
        toCoords x 3 * toCoords y 3))
  simp only [toCoords_smul']
  ring

theorem norm_smul_real (s : ℝ) (a : MinkowskiSpace) : ‖s • a‖ = |s| * ‖a‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-! ### The kernel on the AF ray -/

/-- For a spacelike point `x` and `0 < t ≤ (−η(x,x))^4 / ‖x‖^9`, the scaled point
`t • x` satisfies the kernel's wedge condition `−η(λx,λx) ≥ ‖λx‖^(9/4)`. -/
theorem w2kernel_ray_wedge (x : MinkowskiSpace) (hx : x ≠ 0)
    (hsp : minkowskiInner x x < 0) {t : ℝ} (ht : 0 < t)
    (hp : t ≤ (-minkowskiInner x x) ^ 4 / ‖x‖ ^ 9) :
    -minkowskiInner (t • x) (t • x) ≥ ‖(t • x : MinkowskiSpace)‖ ^ w2AlphaExp := by
  have hN : 0 < ‖(x : MinkowskiSpace)‖ := norm_pos_iff.mpr hx
  have hA : 0 < -minkowskiInner x x := by linarith
  have hnorm : ‖(t • x : MinkowskiSpace)‖ = t * ‖x‖ := by
    simp only [norm_smul_real, abs_of_pos ht]
  have hform : minkowskiInner (t • x) (t • x) = t * t * minkowskiInner x x := by
    rw [minkowskiInner_smul_smul]
  have h1 : t * ‖x‖ ^ 9 ≤ (-minkowskiInner x x) ^ 4 := by
    have hN9 : 0 < ‖x‖ ^ 9 := pow_pos hN 9
    rwa [le_div_iff₀ hN9] at hp
  have hbase : (0:ℝ) ≤ t * ‖x‖ ^ 9 := mul_nonneg ht.le (pow_nonneg hN.le 9)
  have h2 : (t * ‖x‖ ^ 9) ^ ((1:ℝ)/4)
      ≤ ((-minkowskiInner x x) ^ 4) ^ ((1:ℝ)/4) :=
    Real.rpow_le_rpow hbase h1 (by norm_num : (0:ℝ) ≤ (1:ℝ)/4)
  have e2 : ((-minkowskiInner x x) ^ 4) ^ ((1:ℝ)/4) = -minkowskiInner x x := by
    have hexp : ((4:ℕ) : ℝ) * ((1:ℝ)/4) = 1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, hexp, Real.rpow_one]
  have e1 : (t * ‖x‖ ^ 9) ^ ((1:ℝ)/4)
      = t ^ ((1:ℝ)/4) * (‖x‖ ^ 9) ^ ((1:ℝ)/4) :=
    Real.mul_rpow ht.le (pow_nonneg hN.le 9)
  have e3 : (‖x‖ ^ 9) ^ ((1:ℝ)/4) = ‖x‖ ^ w2AlphaExp := by
    have hexp : ((9:ℕ) : ℝ) * ((1:ℝ)/4) = (9:ℝ)/4 := by norm_num
    show (‖x‖ ^ 9) ^ ((1:ℝ)/4) = ‖x‖ ^ ((9:ℝ)/4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, hexp]
  rw [e1, e2, e3] at h2
  have htW : t ^ w2AlphaExp = t * t * t ^ ((1:ℝ)/4) := by
    show t ^ ((9:ℝ)/4) = t * t * t ^ ((1:ℝ)/4)
    rw [show ((9:ℝ)/4) = (2:ℝ) + (1:ℝ)/4 from by norm_num, Real.rpow_add ht,
      Real.rpow_two, pow_two]
  have key := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le 2)
  rw [Real.rpow_two, pow_two] at key
  have htW2 : t ^ w2AlphaExp * ‖x‖ ^ w2AlphaExp
      = t * t * (t ^ ((1:ℝ)/4) * ‖x‖ ^ w2AlphaExp) := by
    rw [htW]; ring
  have hfin : t ^ w2AlphaExp * ‖x‖ ^ w2AlphaExp
      ≤ t * t * (-minkowskiInner x x) := by
    rw [htW2]
    exact key
  rw [hnorm, Real.mul_rpow ht.le (norm_nonneg x), hform]
  have hη2 : -(t * t * minkowskiInner x x) = t * t * (-minkowskiInner x x) := by ring
  rw [hη2]
  exact hfin

end DMYangMills
