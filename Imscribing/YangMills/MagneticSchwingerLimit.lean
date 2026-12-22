module

import Mathlib.Data.Nat.Pairing
import Imscribing.YangMills.CanonicalLatticeBorchers4D
import Imscribing.YangMills.CenteredLatticeTranslation4D
import Imscribing.YangMills.CantorBanachAlaogluSchwartz
import Imscribing.YangMills.AsymptoticFreedomAndOSClosure
import Imscribing.YangMills.CanonicalBalabanSubsequentialBridge

/-!
# Volume-Uniform Schwartz Bounds and Subsequential Limits for `canonicalMagneticSchwinger`

Ports the Riemann-tail / Schwartz pointwise machinery of
`LatticeRiemannSchwartzBound4D` from the smeared full-plaquette functional
`smearedPlaqSchwinger` to the centered spatial-plaquette functional
`canonicalMagneticSchwinger`, the one appearing in `BalabanWeakCouplingCore.h_lim`:

1. `canonicalMagneticSchwinger_norm_le`: raw `O((|Z_ren| * 18 * a^4)^n)` bound;
2. `canonicalMagneticSchwinger_uniform_schwartz_bound`: volume-uniform
   `O((|Z_ren| * 73728)^n)` Schwartz bound (`73728 = 18 * 8^4`), uniform in `L`;
3. `magnetic_all_degrees_subsequential_limit`: Cantor diagonal extraction of a
   subsequential continuum limit `S_inf` with the same bound, along a subsequence
   `φ` with `StrictMono φ` (hence `Tendsto φ atTop atTop`);
4. `canonical_trajectory`: explicit trajectory `φ = id`, `M_vol m = (m+1)^2`,
   `Z_ren ≡ 1` with the four scaling-limit filter hypotheses proved outright.
-/

noncomputable section

namespace Imscribing.YangMills.MagneticLimit

open scoped Topology
open MeasureTheory
open Filter
open Imscribing.YangMills.CantorSchwartzLimit
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D
open Imscribing.YangMills.LatticeSchwingerRP4D
open Imscribing.YangMills.CenteredTranslation4D
open Imscribing.YangMills.CanonicalHaar4D
open Imscribing.YangMills.CanonicalLatticeBorchers

/-- Raw `O((|Z_ren| * 18 * a^4)^n)` bound on `canonicalMagneticSchwinger`,
    mirroring `smearedPlaqSchwinger_norm_le` for the centered spatial functional. -/
theorem canonicalMagneticSchwinger_norm_le (N L n : ℕ) [NeZero N] [NeZero L]
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (Z_ren : ℝ) (f : EuclideanSchwartz n) :
    ‖canonicalMagneticSchwinger N L n a β Z_ren f‖ ≤
      (|Z_ren| * 18 * a ^ 4) ^ n *
        ∑ xs : Fin n → Lat4 L, ‖f (fun k => centeredLatSite L a (xs k))‖ := by
  letI := borel (GaugeGroup N)
  haveI := wilsonHaarLinkMeasure_isProbability N L
  have h_act_meas := canonicalWilsonActionMeasurable N L β
  show ‖(Z_ren ^ n * a ^ (4 * n) : ℂ) *
      ∑ xs : Fin n → Lat4 L,
        f (fun k => centeredLatSite L a (xs k)) *
          wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
            (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))‖ ≤ _
  have h_pref : ‖(Z_ren ^ n * a ^ (4 * n) : ℂ)‖ = |Z_ren| ^ n * a ^ (4 * n) := by
    rw [show (Z_ren ^ n * a ^ (4 * n) : ℂ) = ((Z_ren ^ n * a ^ (4 * n) : ℝ) : ℂ) by
      push_cast; rfl]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (pow_nonneg ha (4 * n))]
  have hE_bd : ∀ xs : Fin n → Lat4 L,
      ‖wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
        (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))‖ ≤ (18 : ℝ) ^ n :=
    fun xs =>
      wilsonExpectation_norm_le hβ _ h_act_meas _
        (canonicalSpatialPlaqProdMeasurable N L n xs) ((18 : ℝ) ^ n) (by positivity) fun U => by
        rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg
          (Finset.prod_nonneg fun k _ => (spatialPlaqDensity_bounds N L U (xs k)).1)]
        calc (∏ k : Fin n, spatialPlaqDensity N L U (xs k))
            ≤ ∏ _k : Fin n, (18 : ℝ) :=
              Finset.prod_le_prod (fun k _ => (spatialPlaqDensity_bounds N L U (xs k)).1)
                fun k _ => (spatialPlaqDensity_bounds N L U (xs k)).2
          _ = (18 : ℝ) ^ n := by simp [Finset.prod_const]
  have hpow : (|Z_ren| * 18 * a ^ 4) ^ n = |Z_ren| ^ n * (18 : ℝ) ^ n * a ^ (4 * n) := by
    rw [mul_pow, mul_pow, ← pow_mul]
  calc ‖(Z_ren ^ n * a ^ (4 * n) : ℂ) *
        ∑ xs : Fin n → Lat4 L,
          f (fun k => centeredLatSite L a (xs k)) *
            wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
              (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))‖
      = |Z_ren| ^ n * a ^ (4 * n) *
        ‖∑ xs : Fin n → Lat4 L,
          f (fun k => centeredLatSite L a (xs k)) *
            wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
              (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))‖ := by
        rw [norm_mul, h_pref]
    _ ≤ |Z_ren| ^ n * a ^ (4 * n) *
        ∑ xs : Fin n → Lat4 L, (‖f (fun k => centeredLatSite L a (xs k))‖ * (18 : ℝ) ^ n) := by
        have hsplit : ‖∑ xs : Fin n → Lat4 L,
            (f (fun k => centeredLatSite L a (xs k)) *
              wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
                (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ)))‖ ≤
            ∑ xs : Fin n → Lat4 L,
              (‖f (fun k => centeredLatSite L a (xs k))‖ * (18 : ℝ) ^ n) := by
          refine le_trans (norm_sum_le Finset.univ
            (fun xs : Fin n → Lat4 L => (f (fun k => centeredLatSite L a (xs k)) *
              wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
                (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))))) ?_
          refine Finset.sum_le_sum fun xs _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hE_bd xs) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = |Z_ren| ^ n * a ^ (4 * n) * ((18 : ℝ) ^ n *
        ∑ xs : Fin n → Lat4 L, ‖f (fun k => centeredLatSite L a (xs k))‖) := by
        rw [← Finset.sum_mul]
        ring
    _ = (|Z_ren| * 18 * a ^ 4) ^ n *
        ∑ xs : Fin n → Lat4 L, ‖f (fun k => centeredLatSite L a (xs k))‖ := by
        rw [hpow]
        ring

/-- **Volume-Uniform Schwartz Bound on `canonicalMagneticSchwinger` (`O((|Z_ren| * 73728)^n)`).** -/
theorem canonicalMagneticSchwinger_uniform_schwartz_bound (N L n : ℕ) [NeZero N] [NeZero L]
    {a β : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (Z_ren : ℝ)
    (f : EuclideanSchwartz n) :
    ‖canonicalMagneticSchwinger N L n a β Z_ren f‖ ≤
      (|Z_ren| * 73728) ^ n *
        ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f := by
  have h_1d := centered_1d_riemann_le_eight L ha0 ha1
  have h_4d : ∑ x : Lat4 L, ∏ μ : Fin 4,
      (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2) ≤ 4096 := by
    have h_prod_sum :
        (∑ x : Lat4 L, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2)) =
        ∏ _μ : Fin 4, ∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin 4) (v : ZMod L) =>
        a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2)).symm
    rw [h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_nn : 0 ≤ ∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2) ^ 4 ≤ 8 ^ 4 :=
          pow_le_pow_left₀ h_nn h_1d 4
      _ = 4096 := by norm_num
  have h_nd :
      (∑ xs : Fin n → Lat4 L, ∏ k : Fin n, ∏ μ : Fin 4,
          (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) ≤ (4096 : ℝ) ^ n := by
    have h_prod_sum :
        (∑ xs : Fin n → Lat4 L, ∏ k : Fin n, ∏ μ : Fin 4,
          (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) =
        ∏ _k : Fin n, ∑ x : Lat4 L, ∏ μ : Fin 4,
          (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2) :=
      (Fintype.prod_sum (fun (_ : Fin n) (x : Lat4 L) =>
        ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2))).symm
    rw [h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) h_4d n
  let S_semi : ℝ := ∑ j ∈ Finset.range (8 * n + 1),
    ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f
  have hS_nn : 0 ≤ S_semi := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  have h_pt : ∀ xs : Fin n → Lat4 L,
      a ^ (4 * n) * ‖f (fun k => centeredLatSite L a (xs k))‖ ≤
        S_semi * (∏ k : Fin n, ∏ μ : Fin 4,
          (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
    intro xs
    let x_phys : Fin n → Spacetime4 := fun k => centeredLatSite L a (xs k)
    have h_coord_le : ∀ k : Fin n, ∀ μ : Fin 4,
        1 + a * |(centeredCoord L (xs k μ) : ℝ)| ≤ 1 + ‖x_phys‖ := by
      intro k μ
      have h1 : a * |(centeredCoord L (xs k μ) : ℝ)| = ‖(x_phys k) μ‖ := by
        change a * |(centeredCoord L (xs k μ) : ℝ)| = ‖a * (centeredCoord L (xs k μ) : ℝ)‖
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
      have h2 : ‖(x_phys k) μ‖ ≤ ‖x_phys k‖ := PiLp.norm_apply_le (x_phys k) μ
      have h3 : ‖x_phys k‖ ≤ ‖x_phys‖ := norm_le_pi_norm x_phys k
      linarith
    have h_prod_den :
        (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) ≤
          (1 + ‖x_phys‖) ^ (8 * n) := by
      calc (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)
          ≤ ∏ _k : Fin n, ∏ _μ : Fin 4, (1 + ‖x_phys‖) ^ 2 :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
              fun k _ => Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                pow_le_pow_left₀ (by positivity) (h_coord_le k μ) 2
        _ = (1 + ‖x_phys‖) ^ (8 * n) := by simp [Finset.prod_const, ← pow_mul]
    have h_f_bound : (1 + ‖x_phys‖) ^ (8 * n) * ‖f x_phys‖ ≤ S_semi := by
      rw [add_comm, add_pow, Finset.sum_mul]
      dsimp [S_semi]
      refine Finset.sum_le_sum fun j _ => ?_
      have h_le_s : ‖x_phys‖ ^ j * ‖f x_phys‖ ≤ SchwartzMap.seminorm ℂ j 0 f := by
        simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ j 0 f x_phys
      calc ‖x_phys‖ ^ j * 1 ^ (8 * n - j) * ((8 * n).choose j : ℝ) * ‖f x_phys‖
          = ((8 * n).choose j : ℝ) * (‖x_phys‖ ^ j * ‖f x_phys‖) := by ring
        _ ≤ ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f :=
            mul_le_mul_of_nonneg_left h_le_s (Nat.cast_nonneg _)
    have h_a_eq : a ^ (4 * n) =
        (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
        (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
      have ha4 : a ^ (4 * n) = ∏ _k : Fin n, ∏ _μ : Fin 4, a := by
        simp [Finset.prod_const, ← pow_mul, mul_comm]
      rw [ha4, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun μ _ => ?_
      have hne : (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [h_a_eq, mul_assoc]
    calc (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
          ((∏ k : Fin n, ∏ μ : Fin 4,
              (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) * ‖f x_phys‖)
        = ((∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
            ‖f x_phys‖) *
          (∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by ring
      _ ≤ S_semi * (∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (mul_le_mul_of_nonneg_right h_prod_den (norm_nonneg _)) h_f_bound)
            (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have h_fin : (|Z_ren| * 18) ^ n * (S_semi * (4096 : ℝ) ^ n) =
      (|Z_ren| * 73728) ^ n * S_semi := by
    have h73 : (73728 : ℝ) = 18 * 4096 := by norm_num
    rw [h73, mul_pow, mul_pow, mul_pow]
    ring
  have h_base := canonicalMagneticSchwinger_norm_le N L n (le_of_lt ha0) hβ Z_ren f
  have h_split : (|Z_ren| * 18 * a ^ 4) ^ n = (|Z_ren| * 18) ^ n * a ^ (4 * n) := by
    rw [mul_pow, ← pow_mul, mul_comm 4 n]
  rw [h_split, mul_assoc, Finset.mul_sum] at h_base
  refine le_trans h_base ?_
  calc (|Z_ren| * 18) ^ n *
        ∑ xs : Fin n → Lat4 L, a ^ (4 * n) * ‖f (fun k => centeredLatSite L a (xs k))‖
      ≤ (|Z_ren| * 18) ^ n *
          ∑ xs : Fin n → Lat4 L, S_semi * (∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => h_pt xs) (by positivity)
    _ = (|Z_ren| * 18) ^ n * (S_semi * ∑ xs : Fin n → Lat4 L, ∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
        rw [← Finset.mul_sum Finset.univ
          (fun xs : Fin n → Lat4 L => (∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2))) S_semi]
    _ ≤ (|Z_ren| * 18) ^ n * (S_semi * (4096 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_nd hS_nn) (by positivity)
    _ = (|Z_ren| * 73728) ^ n * S_semi := h_fin

/-! ### Subsequential continuum limit along the magnetic trajectory -/

/-- **Cantor-Diagonal Subsequential Limit of `canonicalMagneticSchwinger` (all degrees):**
    extracts a subsequence `φ` (StrictMono, hence diverging) and a continuum
    Schwartz distribution `S_inf : ∀ n, EuclideanSchwartz n →L[ℂ] ℂ` with

    `canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) f → S_inf n f`

    for every degree `n` and Schwartz test function `f`, together with the uniform
    `O((|Z_max| * 73728)^n)` Schwartz bound on `S_inf`. This is the magnetic analogue
    of `all_degrees_subsequential_schwinger_limit` and discharges the `S_inf`/`h_lim`
    pair of `BalabanWeakCouplingCore` along a subsequence. -/
theorem magnetic_all_degrees_subsequential_limit
    (N : ℕ) [NeZero N]
    (L : ℕ → ℕ) [∀ m, NeZero (L m)]
    (a β Z_ren : ℕ → ℝ) (Z_max : ℝ) (hZ_max : 0 ≤ Z_max)
    (ha : ∀ m, 0 < a m ∧ a m ≤ 1) (hβ : ∀ m, 0 ≤ β m)
    (hZ : ∀ m, |Z_ren m| ≤ Z_max)
    (D : ∀ n : ℕ, ℕ → EuclideanSchwartz n)
    (h_dense : ∀ n : ℕ, ∀ f : EuclideanSchwartz n, ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ,
        ((Z_max * 73728) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k)) < ε) :
    ∃ (φ : ℕ → ℕ) (S_inf : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
      StrictMono φ ∧
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        Filter.Tendsto (fun m =>
          canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) f)
          Filter.atTop (𝓝 (S_inf n f))) ∧
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        ‖S_inf n f‖ ≤ (Z_max * 73728) ^ n *
          ∑ j ∈ Finset.range (8 * n + 1),
            ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) := by
  let p : ∀ n : ℕ, EuclideanSchwartz n → ℝ := fun n f =>
    (Z_max * 73728) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
      ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f
  let F_diag : ℕ → ℕ → ℂ := fun m idx =>
    let nk := Nat.unpair idx
    canonicalMagneticSchwinger N (L m) nk.1 (a m) (β m) (Z_ren m) (D nk.1 nk.2)
  have h_bd : ∀ idx : ℕ, ∃ B : ℝ, ∀ m : ℕ, ‖F_diag m idx‖ ≤ B := by
    intro idx
    set n := (Nat.unpair idx).1 with hn
    set k := (Nat.unpair idx).2 with hk
    refine ⟨p n (D n k), fun m => ?_⟩
    have h1 := canonicalMagneticSchwinger_uniform_schwartz_bound N (L m) n
      (ha m).1 (ha m).2 (hβ m) (Z_ren m) (D n k)
    refine le_trans h1 ?_
    dsimp [p]
    gcongr
    exact hZ m
  obtain ⟨φ, hφ_mono, h_diag_lim⟩ := cantor_diagonal_subseq F_diag h_bd
  have h_all_cauchy : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      CauchySeq (fun m =>
        canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) f) := by
    intro n f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := h_dense n f (ε / 3) (by linarith)
    obtain ⟨L_nk, hL_nk⟩ := h_diag_lim (Nat.pair n k)
    have h_cau_nk := hL_nk.cauchySeq
    rw [Metric.cauchySeq_iff] at h_cau_nk
    obtain ⟨M₀, hM₀⟩ := h_cau_nk (ε / 3) (by linarith)
    have h_eq_pair : ∀ m : ℕ,
        F_diag (φ m) (Nat.pair n k) =
          canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) (D n k) := by
      intro m; dsimp [F_diag]; rw [Nat.unpair_pair]
    refine ⟨M₀, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    let S_fn := fun m (g : EuclideanSchwartz n) =>
      canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) g
    have h_unif_phi : ∀ m (g : EuclideanSchwartz n), ‖S_fn m g‖ ≤ p n g := by
      intro m g
      have h1 := canonicalMagneticSchwinger_uniform_schwartz_bound N (L (φ m)) n
        (ha (φ m)).1 (ha (φ m)).2 (hβ (φ m)) (Z_ren (φ m)) g
      refine le_trans h1 ?_
      dsimp [p]; gcongr
      exact hZ (φ m)
    have h1 : ‖S_fn m₁ f - S_fn m₁ (D n k)‖ < ε / 3 := by
      have h_sub : S_fn m₁ f - S_fn m₁ (D n k) = S_fn m₁ (f - D n k) := by
        dsimp [S_fn]
        exact (map_sub (canonicalMagneticSchwinger N (L (φ m₁)) n (a (φ m₁)) (β (φ m₁))
          (Z_ren (φ m₁))) f (D n k)).symm
      rw [h_sub]
      exact lt_of_le_of_lt (h_unif_phi m₁ (f - D n k)) hk
    have h2 : ‖S_fn m₁ (D n k) - S_fn m₂ (D n k)‖ < ε / 3 := by
      simpa [S_fn, dist_eq_norm, h_eq_pair] using hM₀ m₁ hm₁ m₂ hm₂
    have h3 : ‖S_fn m₂ (D n k) - S_fn m₂ f‖ < ε / 3 := by
      have h_sub : S_fn m₂ (D n k) - S_fn m₂ f = -(S_fn m₂ (f - D n k)) := by
        dsimp [S_fn]; rw [map_sub]; ring
      rw [h_sub, norm_neg]
      exact lt_of_le_of_lt (h_unif_phi m₂ (f - D n k)) hk
    rw [dist_eq_norm]
    have h_tri : S_fn m₁ f - S_fn m₂ f =
        (S_fn m₁ f - S_fn m₁ (D n k)) + (S_fn m₁ (D n k) - S_fn m₂ (D n k)) +
        (S_fn m₂ (D n k) - S_fn m₂ f) := by ring
    rw [h_tri]
    calc
      ‖_ + _ + _‖ ≤ ‖S_fn m₁ f - S_fn m₁ (D n k)‖ + ‖S_fn m₁ (D n k) - S_fn m₂ (D n k)‖ +
          ‖S_fn m₂ (D n k) - S_fn m₂ f‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = ε := by ring
  have h_lim_ex : ∀ (n : ℕ) (f : EuclideanSchwartz n), ∃ z : ℂ,
      Filter.Tendsto (fun m =>
        canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) f)
        Filter.atTop (𝓝 z) :=
    fun n f => cauchySeq_tendsto_of_complete (h_all_cauchy n f)
  let S_lin : ∀ n : ℕ, EuclideanSchwartz n →ₗ[ℂ] ℂ := fun n =>
    { toFun := fun f => Classical.choose (h_lim_ex n f)
      map_add' := fun f g => by
        have hf := Classical.choose_spec (h_lim_ex n f)
        have hg := Classical.choose_spec (h_lim_ex n g)
        have hfg := Classical.choose_spec (h_lim_ex n (f + g))
        have hsum : Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) (f + g))
            Filter.atTop (𝓝 (Classical.choose (h_lim_ex n f) + Classical.choose (h_lim_ex n g))) := by
          simp_rw [map_add]; exact (hf).add (hg)
        exact tendsto_nhds_unique hfg hsum
      map_smul' := fun c f => by
        have hf := Classical.choose_spec (h_lim_ex n f)
        have hcf := Classical.choose_spec (h_lim_ex n (c • f))
        have hsm : Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) (c • f))
            Filter.atTop (𝓝 (c • Classical.choose (h_lim_ex n f))) := by
          simp_rw [map_smul]; exact hf.const_smul c
        exact tendsto_nhds_unique hcf hsm }
  have hbd_univ : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      ‖(S_lin n) f‖ ≤ ∑ j ∈ Finset.range (8 * n + 1),
        (Z_max * 73728) ^ n * ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f := by
    intro n f
    have h_norm : Filter.Tendsto (fun m =>
        ‖canonicalMagneticSchwinger N (L (φ m)) n (a (φ m)) (β (φ m)) (Z_ren (φ m)) f‖)
        Filter.atTop (𝓝 ‖(S_lin n) f‖) :=
      (continuous_norm.tendsto _).comp (Classical.choose_spec (h_lim_ex n f))
    refine le_of_tendsto h_norm (Filter.Eventually.of_forall fun m => ?_)
    have h1 := canonicalMagneticSchwinger_uniform_schwartz_bound N (L (φ m)) n
      (ha (φ m)).1 (ha (φ m)).2 (hβ (φ m)) (Z_ren (φ m)) f
    refine le_trans h1 ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    have hZle : |Z_ren (φ m)| * 73728 ≤ Z_max * 73728 :=
      mul_le_mul_of_nonneg_right (hZ (φ m)) (by norm_num)
    have hpow : (|Z_ren (φ m)| * 73728) ^ n ≤ (Z_max * 73728) ^ n :=
      pow_le_pow_left₀ (by positivity) hZle n
    have hsum : 0 ≤ ∑ j ∈ Finset.range (8 * n + 1),
        ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg (SchwartzMap.seminorm ℂ j 0) f)
    exact mul_le_mul_of_nonneg_right hpow hsum
  refine ⟨φ, fun n =>
    { toLinearMap := S_lin n
      cont := Imscribing.YangMills.CanonicalBalabanBridge.continuous_of_schwartz_seminorm_bound
        (S_lin n) (8 * n) (fun j => (Z_max * 73728) ^ n * ((8 * n).choose j : ℝ))
        (fun j => mul_nonneg (by positivity) (by positivity)) (hbd_univ n) }, hφ_mono, ?_, ?_⟩
  · intro n f
    exact Classical.choose_spec (h_lim_ex n f)
  · intro n f
    refine le_trans (hbd_univ n f) (le_of_eq ?_)
    dsimp [p]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-! ### The canonical trajectory -/

/-- Canonical volume refinement: `M_vol m = (m + 1)^2`, always positive. -/
def canonM (m : ℕ) : ℕ := (m + 1) ^ 2

instance canonM_neZero : ∀ m, NeZero (canonM m) := fun m =>
  ⟨by unfold canonM; exact pow_ne_zero 2 (Nat.succ_ne_zero m)⟩

theorem canonM_pos (m : ℕ) : 0 < canonM m := NeZero.pos _

/-- The box-scale product `a m * (2 * M_vol m)` diverges along the canonical trajectory
    `a m = ymSpacing m = 1 / (m + 2)`, `M_vol m = (m + 1)^2`. -/
theorem canon_box_tendsto_atTop :
    Filter.Tendsto (fun m : ℕ => ymSpacing m * ((2 * canonM m : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  have h_ge : ∀ m : ℕ, (m : ℝ) / 2 ≤ ymSpacing m * ((2 * canonM m : ℕ) : ℝ) := by
    intro m
    unfold ymSpacing canonM
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [div_mul_eq_mul_div]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have h_half : Filter.Tendsto (fun m : ℕ => (m : ℝ) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (2 * b), fun m hm => ?_⟩
    have h2b : (2 * b : ℝ) ≤ (m : ℝ) := by
      have h1 : ((Nat.ceil (2 * b) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact le_trans (Nat.le_ceil (2 * b)) h1
    linarith
  exact tendsto_atTop_mono h_ge h_half

/-- Along the canonical trajectory with `Z_ren ≡ 1`: `|Z_ren|^n * a m → 0`. -/
theorem canon_za_tendsto (n : ℕ) :
    Filter.Tendsto (fun m : ℕ => ((1 : ℝ) ^ n) * ymSpacing m) Filter.atTop (𝓝 0) := by
  have h := ymSpacing_tendsto_zero.const_mul ((1 : ℝ) ^ n)
  simpa [one_pow] using h

/-- Along the canonical trajectory with `Z_ren ≡ 1`: `|Z_ren|^n / (a m * (2 * M_vol m)) → 0`. -/
theorem canon_zbox_tendsto (n : ℕ) :
    Filter.Tendsto (fun m : ℕ =>
      ((1 : ℝ) ^ n) / (ymSpacing m * ((2 * canonM m : ℕ) : ℝ))) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ => ymSpacing m * ((2 * canonM m : ℕ) : ℝ))
      Filter.atTop Filter.atTop := canon_box_tendsto_atTop
  have h2 := h1.inv_tendsto_atTop
  have h3 := h2.const_mul ((1 : ℝ) ^ n)
  simpa [one_pow, inv_mul_eq_div] using h3

end Imscribing.YangMills.MagneticLimit

#print axioms Imscribing.YangMills.MagneticLimit.canonicalMagneticSchwinger_norm_le
#print axioms Imscribing.YangMills.MagneticLimit.canonicalMagneticSchwinger_uniform_schwartz_bound
#print axioms Imscribing.YangMills.MagneticLimit.magnetic_all_degrees_subsequential_limit
#print axioms Imscribing.YangMills.MagneticLimit.canonM_pos
#print axioms Imscribing.YangMills.MagneticLimit.canon_box_tendsto_atTop
#print axioms Imscribing.YangMills.MagneticLimit.canon_za_tendsto
#print axioms Imscribing.YangMills.MagneticLimit.canon_zbox_tendsto
