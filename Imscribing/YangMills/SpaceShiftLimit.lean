module

import Imscribing.YangMills.LatticeShiftInvariance4D
import Imscribing.YangMills.LatticeExteriorCutoff4D
import Imscribing.YangMills.SpaceShiftBridge
import Imscribing.YangMills.BalabanRGToClayMaster

/-!
# Space-Shift Limit: `h_S_space` for Continuum Schwinger Limits of the Lattice

Proves 3D spatial translation invariance of `S_inf` for any continuum limit
sequence `canonicalMagneticSchwinger N (L_vol m) n (a m) (β m) (Z_ren m)` with
`a m → 0`, `a m * L_vol m → ∞`, `|Z_ren m|^n * a m → 0`, and
`|Z_ren m|^n / (a m * L_vol m) → 0`, from the exact lattice shift invariance
`LatticeShift4D.canonicalMagneticSchwinger_lat_shift` together with the
quantitative interior (mean-value) and exterior (tail) bounds.
-/

noncomputable section

namespace Imscribing.YangMills.SpaceShiftLimit

set_option maxHeartbeats 4000000

open scoped Topology
open MeasureTheory
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D
open Imscribing.YangMills.LatticeSchwingerRP4D
open Imscribing.YangMills.CenteredTranslation4D
open Imscribing.YangMills.CanonicalHaar4D
open Imscribing.YangMills.CanonicalLatticeBorchers
open Imscribing.YangMills.LatticeShift4D
open Imscribing.YangMills.LatticeExteriorCutoff4D
open Imscribing.YangMills.SpatialISO3Unitaries
open Imscribing.YangMills.SpaceShiftBridge
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.BalabanRGMaster
open Imscribing.YangMills.ConcreteMinimalReduction

private lemma centeredCoord_intCast {L : ℕ} [NeZero L] (k : ℤ)
    (hk : |k| < (L : ℤ) / 4) :
    centeredCoord L (k : ZMod L) = k := by
  have hL : (0 : ℤ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h_mod : ((centeredCoord L (k : ZMod L) : ℤ) : ZMod L) = (k : ZMod L) := by
    simp only [Imscribing.YangMills.CenteredLattice4D.centeredCoord]
    split_ifs <;> simp [ZMod.natCast_zmod_val]
  have h_dvd : (L : ℤ) ∣ centeredCoord L (k : ZMod L) - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h_mod, sub_self]
  have h_abs : |centeredCoord L (k : ZMod L)| ≤ (L : ℤ) / 2 := Imscribing.YangMills.CenteredLattice4D.centeredCoord_abs_le _
  rcases h_dvd with ⟨q, hq⟩
  have h1 := abs_le.mp h_abs
  have h2 := abs_lt.mp hk
  have hdiv : 2 * ((L : ℤ) / 4) + (L : ℤ) / 2 ≤ L := by omega
  have hL4nn : 0 ≤ (L : ℤ) / 4 := by omega
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      nlinarith [hq, h1, h2, hdiv, hL4nn, hL]
    · have : 1 ≤ q := by omega
      nlinarith [hq, h1, h2, hdiv, hL4nn, hL]
  rw [hq0, mul_zero] at hq
  linarith

/-- `2 * (L / 8) ≤ L / 4` for the centered integer representatives. -/
private lemma two_zdiv_eight_le_zdiv_four (L : ℕ) :
    2 * ((L : ℤ) / 8) ≤ (L : ℤ) / 4 := by
  have h8b : (L : ℤ) / 8 * 8 ≤ (L : ℤ) :=
    Int.ediv_mul_le (L : ℤ) (H := show (8 : ℤ) ≠ 0 by norm_num)
  have hgoal : 2 * ((L : ℤ) / 8) * 4 ≤ (L : ℤ) := by
    rw [show 2 * ((L : ℤ) / 8) * 4 = 8 * ((L : ℤ) / 8) by ring]
    linarith [mul_comm ((L : ℤ) / 8) (8 : ℤ), h8b]
  exact (Int.le_ediv_iff_mul_le (b := (L : ℤ)) (c := (4 : ℤ))
    (by norm_num : (0 : ℤ) < 4)).mpr hgoal

private lemma centeredCoord_add_exact {L : ℕ} [NeZero L] (i j : ZMod L)
    (hi : |centeredCoord L i| < (L : ℤ) / 4)
    (hj : |centeredCoord L j| < (L : ℤ) / 4) :
    centeredCoord L (i + j) = centeredCoord L i + centeredCoord L j := by
  have hL : (0 : ℤ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : ∀ k : ZMod L, (centeredCoord L k : ZMod L) = k := by
    intro k
    simp only [Imscribing.YangMills.CenteredLattice4D.centeredCoord]
    split_ifs <;> simp [ZMod.natCast_zmod_val]
  have h_mod : ((centeredCoord L (i + j) : ℤ) : ZMod L) =
      (((centeredCoord L i + centeredCoord L j : ℤ)) : ZMod L) := by
    push_cast [hc]; rfl
  have h_dvd : (L : ℤ) ∣ centeredCoord L (i + j) - (centeredCoord L i + centeredCoord L j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h_mod]; simp
  have h_abs_ij : |centeredCoord L (i + j)| ≤ (L : ℤ) / 2 := Imscribing.YangMills.CenteredLattice4D.centeredCoord_abs_le (i + j)
  rcases h_dvd with ⟨q, hq⟩
  have h1 := abs_le.mp h_abs_ij
  have h2 := abs_lt.mp hi
  have h3 := abs_lt.mp hj
  have hdiv : 2 * ((L : ℤ) / 4) + (L : ℤ) / 2 ≤ L := by omega
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq; linarith

/-- Half-quarter-torus interior predicate (`< L / 8`) for shifted exterior tail control. -/
def InHalfInteriorBox (L n : ℕ) [NeZero L] (xs : Fin n → Lat4 L) : Prop :=
  ∀ k : Fin n, ∀ μ : Fin 4, |centeredCoord L (xs k μ)| < (L : ℤ) / 8

private lemma not_inHalfInteriorBox_sub {L n : ℕ} [NeZero L] (hL : 16 ≤ L)
    (xs : Fin n → Lat4 L) (h_out : ¬ InInteriorBox L n xs)
    (δ : Lat4 L) (hδ : ∀ μ : Fin 4, |centeredCoord L (δ μ)| < (L : ℤ) / 8) :
    ¬ InHalfInteriorBox L n (fun k => xs k - δ) := by
  intro h_in
  apply h_out
  intro k μ
  have h1 : |centeredCoord L (xs k μ - δ μ)| < (L : ℤ) / 8 := h_in k μ
  have h84 : (L : ℤ) / 8 ≤ (L : ℤ) / 4 := by
    have h8nn : 0 ≤ (L : ℤ) / 8 := by omega
    linarith [two_zdiv_eight_le_zdiv_four L]
  have h1' : |centeredCoord L (xs k μ - δ μ)| < (L : ℤ) / 4 := lt_of_lt_of_le h1 h84
  have hδ' : |centeredCoord L (δ μ)| < (L : ℤ) / 4 := lt_of_lt_of_le (hδ μ) h84
  have hadd := centeredCoord_add_exact (xs k μ - δ μ) (δ μ) h1' hδ'
  have heq : (xs k μ - δ μ) + δ μ = xs k μ := sub_add_cancel _ _
  rw [heq] at hadd
  have htri : |centeredCoord L (xs k μ)| ≤
      |centeredCoord L (xs k μ - δ μ)| + |centeredCoord L (δ μ)| := by
    rw [hadd]
    exact abs_add_le _ _
  have hL8 : 2 * ((L : ℤ) / 8) ≤ (L : ℤ) / 4 := two_zdiv_eight_le_zdiv_four L
  linarith [h1, hδ μ]

/-- `O((a L)⁻¹)` exterior tail bound on `(InHalfInteriorBox L n)ᶜ`. -/
theorem centered_half_exterior_tail_bound (L n : ℕ) [NeZero L] (hL : 8 ≤ L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (f : EuclideanSchwartz n) :
    letI : ∀ xs, Decidable (InHalfInteriorBox L n xs) :=
      fun xs => Classical.propDecidable (InHalfInteriorBox L n xs)
    a ^ (4 * n) * ∑ xs : Fin n → Lat4 L,
      (if InHalfInteriorBox L n xs then 0 else ‖f (fun k => centeredLatSite L a (xs k))‖) ≤
      (16 / (a * (L : ℝ))) * (4096 : ℝ) ^ n *
        ∑ j ∈ Finset.range (8 * n + 2),
          ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f := by
  letI : ∀ xs, Decidable (InHalfInteriorBox L n xs) :=
    fun xs => Classical.propDecidable (InHalfInteriorBox L n xs)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h_1d := centered_1d_riemann_le_eight L ha0 ha1
  have h_4d : ∑ x : Lat4 L, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2) ≤ 4096 := by
    have h_prod_sum :
        (∑ x : Lat4 L, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2)) =
        ∏ _μ : Fin 4, ∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin 4) (v : ZMod L) =>
        a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2)).symm
    rw [h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_nn : 0 ≤ ∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      (∑ v : ZMod L, a / (1 + a * |(centeredCoord L v : ℝ)|) ^ 2) ^ 4 ≤ 8 ^ 4 :=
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
    have h_nn : 0 ≤ ∑ x : Lat4 L, ∏ μ : Fin 4,
        (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    exact pow_le_pow_left₀ h_nn h_4d n
  let S_semi : ℝ := ∑ j ∈ Finset.range (8 * n + 2),
    ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f
  have h_pointwise : ∀ xs : Fin n → Lat4 L,
      (∏ _k : Fin n, ∏ _μ : Fin 4, a) *
          (if InHalfInteriorBox L n xs then 0 else ‖f (fun k => centeredLatSite L a (xs k))‖) ≤
        ((16 / (a * (L : ℝ))) * S_semi) *
          (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
    intro xs
    by_cases hin : InHalfInteriorBox L n xs
    · simp only [hin, ↓reduceIte, mul_zero]
      have hS_nn : 0 ≤ S_semi := Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      exact mul_nonneg (mul_nonneg (by positivity) hS_nn)
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    · simp only [hin, ↓reduceIte]
      have h_out : ∃ k : Fin n, ∃ μ : Fin 4, (L : ℤ) / 8 ≤ |centeredCoord L (xs k μ)| := by
        unfold InHalfInteriorBox at hin
        push_neg at hin
        exact hin
      obtain ⟨k₀, μ₀, hk₀⟩ := h_out
      let x_phys : Fin n → Spacetime4 := fun k => centeredLatSite L a (xs k)
      have h_L16 : (L : ℝ) ≤ 16 * |(centeredCoord L (xs k₀ μ₀) : ℝ)| := by
        have h_int : (L : ℤ) ≤ 16 * |centeredCoord L (xs k₀ μ₀)| := by
          have hL8 : (8 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
          have h_div := Int.mul_ediv_add_emod (L : ℤ) 8
          have h_rem : (L : ℤ) % 8 < 8 := Int.emod_lt_of_pos (L : ℤ) (by norm_num)
          have h_ge1 : (1 : ℤ) ≤ (L : ℤ) / 8 := by omega
          nlinarith
        have h_r : ((L : ℤ) : ℝ) ≤ ((16 * |centeredCoord L (xs k₀ μ₀)| : ℤ) : ℝ) := by
          exact_mod_cast h_int
        simpa using h_r
      have h_norm_ge : a * (L : ℝ) / 16 ≤ ‖x_phys‖ := by
        have h1 : a * |(centeredCoord L (xs k₀ μ₀) : ℝ)| = ‖(x_phys k₀) μ₀‖ := by
          change a * |(centeredCoord L (xs k₀ μ₀) : ℝ)| = ‖a * (centeredCoord L (xs k₀ μ₀) : ℝ)‖
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
        have h2 : ‖(x_phys k₀) μ₀‖ ≤ ‖x_phys k₀‖ := PiLp.norm_apply_le (x_phys k₀) μ₀
        have h3 : ‖x_phys k₀‖ ≤ ‖x_phys‖ := norm_le_pi_norm x_phys k₀
        have ha_L := mul_le_mul_of_nonneg_left h_L16 ha0.le
        linarith
      have h_one_le : 1 ≤ (16 / (a * (L : ℝ))) * ‖x_phys‖ := by
        have haL_pos : 0 < a * (L : ℝ) := mul_pos ha0 hL_pos
        calc
          1 = (16 / (a * (L : ℝ))) * (a * (L : ℝ) / 16) := by field_simp [haL_pos.ne']
          _ ≤ (16 / (a * (L : ℝ))) * ‖x_phys‖ :=
              mul_le_mul_of_nonneg_left h_norm_ge (by positivity)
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
        calc
          (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)
              ≤ ∏ _k : Fin n, ∏ _μ : Fin 4, (1 + ‖x_phys‖) ^ 2 := by
                  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                    fun k _ => Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                      pow_le_pow_left₀ (by positivity) (h_coord_le k μ) 2
          _ = (1 + ‖x_phys‖) ^ (8 * n) := by
                simp [Finset.prod_const, ← pow_mul]
      have h_f_bound : (1 + ‖x_phys‖) ^ (8 * n + 1) * ‖f x_phys‖ ≤ S_semi := by
        rw [add_comm, add_pow, Finset.sum_mul]
        dsimp [S_semi]
        have h82 : 8 * n + 1 + 1 = 8 * n + 2 := by ring
        rw [h82]
        refine Finset.sum_le_sum fun j _ => ?_
        have h_le_s : ‖x_phys‖ ^ j * ‖f x_phys‖ ≤ SchwartzMap.seminorm ℂ j 0 f := by
          simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ j 0 f x_phys
        calc
          ‖x_phys‖ ^ j * 1 ^ (8 * n + 1 - j) * ((8 * n + 1).choose j : ℝ) * ‖f x_phys‖
              = ((8 * n + 1).choose j : ℝ) * (‖x_phys‖ ^ j * ‖f x_phys‖) := by ring
          _ ≤ ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f :=
              mul_le_mul_of_nonneg_left h_le_s (Nat.cast_nonneg _)
      have h_a_eq : (∏ _k : Fin n, ∏ _μ : Fin 4, a) =
          (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
          (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun μ _ => ?_
        have hne : (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      have h_step_norm :
          (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) * ‖f x_phys‖ ≤
            (16 / (a * (L : ℝ))) * S_semi := by
        have h1 : (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
            ‖f x_phys‖ ≤ (1 + ‖x_phys‖) ^ (8 * n) * ‖f x_phys‖ :=
          mul_le_mul_of_nonneg_right h_prod_den (norm_nonneg _)
        have h2 : (1 + ‖x_phys‖) ^ (8 * n) * ‖f x_phys‖ ≤
            (16 / (a * (L : ℝ))) * ((1 + ‖x_phys‖) ^ (8 * n + 1) * ‖f x_phys‖) := by
          have h_mul1 : (1 + ‖x_phys‖) ^ (8 * n) ≤
              (16 / (a * (L : ℝ))) * (1 + ‖x_phys‖) ^ (8 * n + 1) := by
            calc
              (1 + ‖x_phys‖) ^ (8 * n) = (1 + ‖x_phys‖) ^ (8 * n) * 1 := by simp [mul_one]
              _ ≤ (1 + ‖x_phys‖) ^ (8 * n) * ((16 / (a * (L : ℝ))) * ‖x_phys‖) := by gcongr
              _ ≤ (1 + ‖x_phys‖) ^ (8 * n) * ((16 / (a * (L : ℝ))) * (1 + ‖x_phys‖)) := by
                  gcongr; linarith
              _ = (16 / (a * (L : ℝ))) * (1 + ‖x_phys‖) ^ (8 * n + 1) := by ring
          calc
            (1 + ‖x_phys‖) ^ (8 * n) * ‖f x_phys‖
                ≤ ((16 / (a * (L : ℝ))) * (1 + ‖x_phys‖) ^ (8 * n + 1)) * ‖f x_phys‖ := by gcongr
            _ = (16 / (a * (L : ℝ))) * ((1 + ‖x_phys‖) ^ (8 * n + 1) * ‖f x_phys‖) := by ring
        have h3 : (16 / (a * (L : ℝ))) * ((1 + ‖x_phys‖) ^ (8 * n + 1) * ‖f x_phys‖) ≤
            (16 / (a * (L : ℝ))) * S_semi :=
          mul_le_mul_of_nonneg_left h_f_bound (by positivity)
        exact le_trans h1 (le_trans h2 h3)
      rw [h_a_eq, mul_assoc]
      calc
        (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
            ((∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) * ‖f x_phys‖)
            = ((∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
                ‖f x_phys‖) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by ring
        _ ≤ ((16 / (a * (L : ℝ))) * S_semi) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) :=
              mul_le_mul_of_nonneg_right h_step_norm
                (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have h_a4n : a ^ (4 * n) = ∏ _k : Fin n, ∏ _μ : Fin 4, a := by
    simp [Finset.prod_const, ← pow_mul, mul_comm]
  rw [h_a4n, Finset.mul_sum]
  calc
    ∑ xs : Fin n → Lat4 L,
        (∏ _k : Fin n, ∏ _μ : Fin 4, a) *
          (if InHalfInteriorBox L n xs then 0 else ‖f (fun k => centeredLatSite L a (xs k))‖)
        ≤ ∑ xs : Fin n → Lat4 L,
            ((16 / (a * (L : ℝ))) * S_semi) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) :=
          Finset.sum_le_sum fun xs _ => h_pointwise xs
    _ = ((16 / (a * (L : ℝ))) * S_semi) * ∑ xs : Fin n → Lat4 L,
          ∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ((16 / (a * (L : ℝ))) * S_semi) * (4096 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left h_nd (mul_nonneg (by positivity) ?_)
          exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
    _ = (16 / (a * (L : ℝ))) * (4096 : ℝ) ^ n * S_semi := by ring

/-- Lattice spatial shift approximating `(0, v) ∈ ℝ⁴`. -/
def approxSpaceLat (L : ℕ) (a : ℝ) (v : Fin 3 → ℝ) : Lat4 L :=
  ![0, ((Int.floor (v 0 / a) : ℤ) : ZMod L),
       ((Int.floor (v 1 / a) : ℤ) : ZMod L),
       ((Int.floor (v 2 / a) : ℤ) : ZMod L)]

private lemma approxSpaceLat_centered_lt {L : ℕ} [NeZero L]
    {a : ℝ} (ha0 : 0 < a) (v : Fin 3 → ℝ)
    (h_box : ∀ i : Fin 3, |v i| / a + 2 ≤ (L : ℝ) / 8) :
    ∀ μ : Fin 4, |centeredCoord L (approxSpaceLat L a v μ)| < (L : ℤ) / 8 := by
  intro μ
  have h_bound : ∀ i : Fin 3, |(Int.floor (v i / a) : ℤ)| < (L : ℤ) / 8 := by
    intro i
    have hfl1 : v i / a - 1 < (Int.floor (v i / a) : ℝ) := Int.sub_one_lt_floor _
    have hfl2 : (Int.floor (v i / a) : ℝ) ≤ v i / a := Int.floor_le _
    have hvi : -(|v i| / a) ≤ v i / a ∧ v i / a ≤ |v i| / a := by
      have h2 : |v i / a| = |v i| / a := by rw [abs_div, abs_of_pos ha0]
      rw [← h2]
      exact ⟨neg_abs_le _, (abs_le.mp le_rfl).2⟩
    have h_abs_le : |(Int.floor (v i / a) : ℝ)| ≤ |v i| / a + 1 := by
      rw [abs_le]
      constructor <;> linarith [hvi.1, hvi.2]
    have h_lt_div : |(Int.floor (v i / a) : ℤ)| < (L : ℤ) / 8 := by
      have h_rem : (((L : ℤ) / 8 : ℤ) : ℝ) > (L : ℝ) / 8 - 1 := by
        have h1 : (L : ℤ) / 8 * 8 ≤ (L : ℤ) :=
          Int.ediv_mul_le (L : ℤ) (H := show (8 : ℤ) ≠ 0 by norm_num)
        have h1r : (((L : ℤ) / 8 : ℤ) : ℝ) * 8 ≤ (L : ℝ) := by exact_mod_cast h1
        have hu : (L : ℤ) ≤ (L : ℤ) / 8 * 8 + 7 := by omega
        have h2 : (L : ℝ) ≤ (((L : ℤ) / 8 : ℤ) : ℝ) * 8 + 7 := by exact_mod_cast hu
        have h3 : (L : ℝ) / 8 < (((L : ℤ) / 8 : ℤ) : ℝ) + 1 := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)]
          linarith
        linarith
      have hR : ((|(Int.floor (v i / a) : ℤ)| : ℤ) : ℝ) < (((L : ℤ) / 8 : ℤ) : ℝ) := by
        have h1 : ((|(Int.floor (v i / a) : ℤ)| : ℤ) : ℝ) ≤ |v i| / a + 1 := by
          rw [Int.cast_abs]
          exact h_abs_le
        linarith [h1, h_rem, h_box i]
      exact_mod_cast hR
    exact h_lt_div
  have hL16 : (16 : ℤ) ≤ L := by
    have h1 : (2 : ℝ) ≤ (L : ℝ) / 8 := by
      linarith [h_box 0, abs_nonneg (v 0), div_nonneg (abs_nonneg (v 0)) ha0.le]
    have h2 : (16 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast h2
  have hL8_pos : (0 : ℤ) < (L : ℤ) / 8 := by
    have h_rem_lt : (L : ℤ) % 8 < 8 := Int.emod_lt_of_pos (L : ℤ) (by norm_num)
    have hdiv := Int.mul_ediv_add_emod (L : ℤ) 8
    omega
  have h84 : (L : ℤ) / 8 ≤ (L : ℤ) / 4 :=
    le_trans (by
      have h8nn : 0 ≤ (L : ℤ) / 8 := by omega
      linarith [two_zdiv_eight_le_zdiv_four L])
      (by linarith [two_zdiv_eight_le_zdiv_four L])
  have h_quarter : ∀ k : ℤ, |k| < (L : ℤ) / 8 → |k| < (L : ℤ) / 4 :=
    fun k hk => lt_of_lt_of_le hk h84
  fin_cases μ
  · simp only [approxSpaceLat]
    have h0 : centeredCoord L (0 : ZMod L) = 0 := by
      simp only [Imscribing.YangMills.CenteredLattice4D.centeredCoord]
      simp only [ZMod.val_zero, Int.cast_zero, zero_mul]
      split_ifs with h
      · rfl
      · omega
    simpa [h0] using hL8_pos
  · show |centeredCoord L ((Int.floor (v 0 / a) : ℤ) : ZMod L)| < (L : ℤ) / 8
    rw [centeredCoord_intCast _ (h_quarter _ (h_bound 0))]
    exact h_bound 0
  · show |centeredCoord L ((Int.floor (v 1 / a) : ℤ) : ZMod L)| < (L : ℤ) / 8
    rw [centeredCoord_intCast _ (h_quarter _ (h_bound 1))]
    exact h_bound 1
  · show |centeredCoord L ((Int.floor (v 2 / a) : ℤ) : ZMod L)| < (L : ℤ) / 8
    rw [centeredCoord_intCast _ (h_quarter _ (h_bound 2))]
    exact h_bound 2

private lemma approxSpaceLat_diff_norm {L : ℕ} [NeZero L]
    {a : ℝ} (ha0 : 0 < a) (v : Fin 3 → ℝ)
    (h_box : ∀ i : Fin 3, |v i| / a + 2 ≤ (L : ℝ) / 8) (n : ℕ) :
    ‖(fun _ : Fin n => centeredLatSite L a (approxSpaceLat L a v)) - spaceShiftVec n v‖ ≤ 2 * a := by
  have h_pt : ∀ i : Fin 3,
      |a * (centeredCoord L (approxSpaceLat L a v i.succ) : ℝ) - v i| ≤ a := by
    intro i
    have hfl1 : v i / a - 1 < (Int.floor (v i / a) : ℝ) := Int.sub_one_lt_floor _
    have hfl2 : (Int.floor (v i / a) : ℝ) ≤ v i / a := Int.floor_le _
    have hvi : -(|v i| / a) ≤ v i / a ∧ v i / a ≤ |v i| / a := by
      have h2 : |v i / a| = |v i| / a := by rw [abs_div, abs_of_pos ha0]
      rw [← h2]
      exact ⟨neg_abs_le _, (abs_le.mp le_rfl).2⟩
    have h_abs_le : |(Int.floor (v i / a) : ℝ)| ≤ |v i| / a + 1 := by
      rw [abs_le]
      constructor <;> linarith [hvi.1, hvi.2]
    have h_lt4 : |Int.floor (v i / a)| < (L : ℤ) / 4 := by
      have hq4 : (L : ℤ) / 4 * 4 ≤ (L : ℤ) :=
        Int.ediv_mul_le (L : ℤ) (H := show (4 : ℤ) ≠ 0 by norm_num)
      have hq4r : (((L : ℤ) / 4 : ℤ) : ℝ) * 4 ≤ (L : ℝ) := by exact_mod_cast hq4
      have hu4 : (L : ℤ) ≤ (L : ℤ) / 4 * 4 + 3 := by omega
      have h2r : (L : ℝ) ≤ (((L : ℤ) / 4 : ℤ) : ℝ) * 4 + 3 := by exact_mod_cast hu4
      have h_rem : ((L : ℝ) / 4 : ℝ) < (((L : ℤ) / 4 : ℤ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hR : ((|Int.floor (v i / a)| : ℤ) : ℝ) < (((L : ℤ) / 4 : ℤ) : ℝ) := by
        have h1 : ((|Int.floor (v i / a)| : ℤ) : ℝ) ≤ |v i| / a + 1 := by
          rw [Int.cast_abs]
          exact h_abs_le
        linarith [h1, h_rem, h_box i]
      exact_mod_cast hR
    have hv : approxSpaceLat L a v i.succ = ((Int.floor (v i / a) : ℤ) : ZMod L) := by
      fin_cases i <;>
        simp [approxSpaceLat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three]
    have hc_eq : centeredCoord L (approxSpaceLat L a v i.succ) = Int.floor (v i / a) := by
      rw [hv]
      exact centeredCoord_intCast _ h_lt4
    rw [hc_eq]
    have hfl1 : v i / a - 1 < (Int.floor (v i / a) : ℝ) := Int.sub_one_lt_floor _
    have hfl2 : (Int.floor (v i / a) : ℝ) ≤ v i / a := Int.floor_le _
    rw [abs_le]
    have hmul1 : v i - a < a * (Int.floor (v i / a) : ℝ) := by
      have := mul_lt_mul_of_pos_left hfl1 ha0
      have h_id : a * (v i / a - 1) = v i - a := by field_simp [ha0.ne']
      linarith
    have hmul2 : a * (Int.floor (v i / a) : ℝ) ≤ v i := by
      have := mul_le_mul_of_nonneg_left hfl2 ha0.le
      have h_id : a * (v i / a) = v i := by field_simp [ha0.ne']
      linarith
    constructor <;> linarith
  have h_vec : ‖centeredLatSite L a (approxSpaceLat L a v) -
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, v 0, v 1, v 2]‖ ≤ 2 * a := by
    have hsq : ‖centeredLatSite L a (approxSpaceLat L a v) -
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, v 0, v 1, v 2]‖ ^ 2 ≤ (2 * a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        WithLp.equiv_symm_apply]
      have h0 : centeredLatSite L a (approxSpaceLat L a v) 0 = 0 := by
        have hL16 : (16 : ℤ) ≤ L := by
          have h1 : (2 : ℝ) ≤ (L : ℝ) / 8 := by
            linarith [h_box 0, abs_nonneg (v 0), div_nonneg (abs_nonneg (v 0)) ha0.le]
          have h2 : (16 : ℝ) ≤ (L : ℝ) := by
            have := (le_div_iff₀ (show (0 : ℝ) < 8 by norm_num)).mp h1
            linarith
          exact_mod_cast h2
        have hcoord : centeredCoord L (approxSpaceLat L a v 0) = 0 := by
          simp only [approxSpaceLat, Matrix.cons_val_zero,
            Imscribing.YangMills.CenteredLattice4D.centeredCoord]
          simp only [ZMod.val_zero, Int.cast_zero, zero_mul]
          split_ifs with h
          · rfl
          · omega
        simp only [centeredLatSite, WithLp.equiv_symm_apply]
        simp [hcoord]
      have h_0_term : (centeredLatSite L a (approxSpaceLat L a v) 0 -
          (![0, v 0, v 1, v 2] : Fin 4 → ℝ) 0) ^ 2 = 0 := by
        rw [h0]; simp
      have hneg : ∀ x : ℝ, -(a : ℝ) ≤ |x| := fun x => by
        linarith [abs_nonneg x, ha0.le]
      have h1 : (centeredLatSite L a (approxSpaceLat L a v) 1 - v 0) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs (centeredLatSite L a (approxSpaceLat L a v) 1 - v 0)]
        exact sq_le_sq' (hneg _) (h_pt 0)
      have h2 : (centeredLatSite L a (approxSpaceLat L a v) 2 - v 1) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs (centeredLatSite L a (approxSpaceLat L a v) 2 - v 1)]
        exact sq_le_sq' (hneg _) (h_pt 1)
      have h3 : (centeredLatSite L a (approxSpaceLat L a v) 3 - v 2) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs (centeredLatSite L a (approxSpaceLat L a v) 3 - v 2)]
        exact sq_le_sq' (hneg _) (h_pt 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h_0_term ⊢
      linarith [h_0_term, h1, h2, h3, sq_nonneg a, show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    nlinarith [norm_nonneg (centeredLatSite L a (approxSpaceLat L a v) -
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, v 0, v 1, v 2])]
  have h_pt_bound : ∀ i : Fin n,
      ‖((fun _ : Fin n => centeredLatSite L a (approxSpaceLat L a v)) - spaceShiftVec n v) i‖
        ≤ 2 * a := fun _ => h_vec
  rw [Pi.norm_def]
  have hR : (0 : ℝ) ≤ 2 * a := by nlinarith [ha0.le]
  have hsup : Finset.univ.sup
      (fun i : Fin n => ‖((fun _ : Fin n => centeredLatSite L a (approxSpaceLat L a v)) -
        spaceShiftVec n v) i‖₊) ≤ ⟨2 * a, hR⟩ := by
    refine Finset.sup_le fun i _ => ?_
    exact_mod_cast h_pt_bound i
  exact NNReal.coe_le_coe.mpr hsup

/-- **Quantitative Finite-Volume Spatial Shift Bound on `canonicalMagneticSchwinger`.** -/
theorem canonicalMagneticSchwinger_space_shift_diff_le
    (N L n : ℕ) [NeZero N] [NeZero L] (hL : 16 ≤ L)
    {a β : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (Z_ren : ℝ)
    (v : Fin 3 → ℝ) (h_box : ∀ i : Fin 3, |v i| / a + 2 ≤ (L : ℝ) / 8)
    (f : EuclideanSchwartz n) :
    ‖canonicalMagneticSchwinger N L n a β Z_ren (shiftSpaceSchwartz n v f) -
      canonicalMagneticSchwinger N L n a β Z_ren f‖ ≤
      (|Z_ren| * 73728) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) *
        (∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 1 f) +
      (|Z_ren| * 73728) ^ n * (8 / (a * (L : ℝ))) *
        (∑ j ∈ Finset.range (8 * n + 2),
          ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (shiftSpaceSchwartz n v f)) +
      (|Z_ren| * 73728) ^ n * (16 / (a * (L : ℝ))) *
        (∑ j ∈ Finset.range (8 * n + 2),
          ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) := by
  classical
  letI := borel (GaugeGroup N)
  haveI := wilsonHaarLinkMeasure_isProbability N L
  have h_act_meas := canonicalWilsonActionMeasurable N L β
  let δ := approxSpaceLat L a v
  have hδ_lt : ∀ μ : Fin 4, |centeredCoord L (δ μ)| < (L : ℤ) / 8 :=
    approxSpaceLat_centered_lt ha0 v h_box
  have hδ_q : ∀ μ : Fin 4, |centeredCoord L (δ μ)| < (L : ℤ) / 4 := fun μ => by
    have := hδ_lt μ; omega
  let E_xs : (Fin n → Lat4 L) → ℂ := fun xs =>
    wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
      (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ))
  have hE_bd : ∀ xs, ‖E_xs xs‖ ≤ (18 : ℝ) ^ n := fun xs =>
    wilsonExpectation_norm_le hβ _ h_act_meas _
      (canonicalSpatialPlaqProdMeasurable N L n xs) ((18 : ℝ) ^ n) (by positivity) fun U => by
      rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun k _ =>
        (spatialPlaqDensity_bounds N L U (xs k)).1)]
      calc (∏ k : Fin n, spatialPlaqDensity N L U (xs k))
          ≤ ∏ _k : Fin n, (18 : ℝ) :=
            Finset.prod_le_prod (fun k _ => (spatialPlaqDensity_bounds N L U (xs k)).1)
              fun k _ => (spatialPlaqDensity_bounds N L U (xs k)).2
        _ = (18 : ℝ) ^ n := by simp [Finset.prod_const]
  have h_rhs_reindex :
      canonicalMagneticSchwinger N L n a β Z_ren f =
        (Z_ren ^ n * a ^ (4 * n) : ℂ) *
          ∑ xs : Fin n → Lat4 L,
            f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs := by
    simp only [canonicalMagneticSchwinger]
    refine congrArg (fun S : ℂ => (Z_ren ^ n * a ^ (4 * n) : ℂ) * S) ?_
    let e : (Fin n → Lat4 L) ≃ (Fin n → Lat4 L) :=
      { toFun := fun ys k => ys k + δ
        invFun := fun zs k => zs k - δ
        left_inv := fun ys => by funext k; exact add_sub_cancel_right (ys k) δ
        right_inv := fun zs => by funext k; exact sub_add_cancel (zs k) δ }
    refine Fintype.sum_equiv e _ _ fun ys => ?_
    have hE : E_xs (e ys) = E_xs ys := by
      show wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
          (fun U : LinkConfig N L =>
            (∏ k : Fin n, spatialPlaqDensity N L U ((e ys) k) : ℂ)) =
        wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
          (fun U : LinkConfig N L =>
            (∏ k : Fin n, spatialPlaqDensity N L U (ys k) : ℂ))
      have hfe : (fun U : LinkConfig N L =>
          (∏ k : Fin n, spatialPlaqDensity N L U ((e ys) k) : ℂ)) =
          (fun U : LinkConfig N L =>
            (fun V : LinkConfig N L =>
              (∏ k : Fin n, spatialPlaqDensity N L V (ys k) : ℂ)) (shiftConfig δ U)) := by
        funext U
        show (∏ k : Fin n, spatialPlaqDensity N L U ((e ys) k) : ℂ) =
          (∏ k : Fin n, spatialPlaqDensity N L (shiftConfig δ U) (ys k) : ℂ)
        refine Finset.prod_congr rfl fun k _ => ?_
        have hshiftk : (e ys) k = ys k + δ := rfl
        rw [hshiftk]
        exact congrArg Complex.ofReal (spatialPlaqDensity_shiftConfig N L δ U (ys k)).symm
      rw [hfe]
      exact wilsonExpectation_shiftInvariant N L β δ
        (fun V : LinkConfig N L => (∏ k : Fin n, spatialPlaqDensity N L V (ys k) : ℂ))
        (canonicalSpatialPlaqProdMeasurable N L n ys)
    have hshift : (fun k => centeredLatSite L a ((e ys) k - δ)) =
        (fun k => centeredLatSite L a (ys k)) := by
      funext k
      have hshiftk : (e ys) k - δ = ys k := by
        have hcoe : (e ys) k = ys k + δ := rfl
        rw [hcoe, add_sub_cancel_right]
      rw [hshiftk]
    rw [hE, hshift]
  rw [h_rhs_reindex]
  have hCMS_lhs : canonicalMagneticSchwinger N L n a β Z_ren (shiftSpaceSchwartz n v f) =
      (Z_ren ^ n * a ^ (4 * n) : ℂ) * ∑ xs : Fin n → Lat4 L,
        (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs := by
    simp only [canonicalMagneticSchwinger]
    rfl
  rw [hCMS_lhs, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0]
  have h_split :
      (∑ xs : Fin n → Lat4 L,
        ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
          f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs)) =
      (∑ xs : Fin n → Lat4 L,
        if InInteriorBox L n xs then
          ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) -
            f (fun k => centeredLatSite L a (xs k - δ))) * E_xs xs
        else 0) +
      (∑ xs : Fin n → Lat4 L,
        if InInteriorBox L n xs then 0
        else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
          f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xs _ => ?_
    split_ifs <;> ring
  have h_in_bound :
      |Z_ren| ^ n * a ^ (4 * n) *
          ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then
              ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) -
                f (fun k => centeredLatSite L a (xs k - δ))) * E_xs xs
            else 0‖ ≤
        (|Z_ren| * 73728) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) *
          (∑ j ∈ Finset.range (8 * n + 1),
            ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 1 f) := by
    have h_1d := centered_1d_riemann_le_eight L ha0 ha1
    have h_4d : ∑ x : Lat4 L, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2) ≤ 4096 := by
      have h_prod_sum := (Fintype.prod_sum (fun (_ : Fin 4) (u : ZMod L) =>
        a / (1 + a * |(centeredCoord L u : ℝ)|) ^ 2)).symm
      rw [h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h_1d 4).trans
        (by norm_num)
    have h_nd :
        (∑ xs : Fin n → Lat4 L, ∏ k : Fin n, ∏ μ : Fin 4,
            (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) ≤ (4096 : ℝ) ^ n := by
      have h_prod_sum := (Fintype.prod_sum (fun (_ : Fin n) (x : Lat4 L) =>
        ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (x μ) : ℝ)|) ^ 2))).symm
      rw [h_prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        h_4d n
    let S_d := ∑ j ∈ Finset.range (8 * n + 1),
      ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 1 f
    have hSd_nn : 0 ≤ S_d := Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
    let R : ℝ := ‖spaceShiftVec n v‖ + 2
    have hR_nn : 0 ≤ R := by positivity
    have h_term : ∀ xs : Fin n → Lat4 L,
        a ^ (4 * n) * ‖if InInteriorBox L n xs then
            ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) -
              f (fun k => centeredLatSite L a (xs k - δ))) * E_xs xs
          else 0‖ ≤
          ((18 : ℝ) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d) *
            (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
      intro xs
      by_cases hin : InInteriorBox L n xs
      · simp only [hin, ↓reduceIte, norm_mul]
        let x_phys : Fin n → Spacetime4 := fun k => centeredLatSite L a (xs k)
        let w₁ : Fin n → Spacetime4 := spaceShiftVec n v
        let w₂ : Fin n → Spacetime4 := fun _ => centeredLatSite L a δ
        have h_sub_eq : (fun k => centeredLatSite L a (xs k - δ)) = x_phys - w₂ := by
          funext k
          exact interior_box_shift_exact L n (by omega) a xs hin δ hδ_q k
        have h_diff_w : ‖w₂ - w₁‖ ≤ 2 * a := approxSpaceLat_diff_norm ha0 v h_box n
        have h_ball₁ : x_phys - w₁ ∈ Metric.closedBall x_phys R := by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith
        have h_ball₂ : x_phys - w₂ ∈ Metric.closedBall x_phys R := by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          calc ‖w₂‖ = ‖w₁ + (w₂ - w₁)‖ := by simp
            _ ≤ ‖w₁‖ + ‖w₂ - w₁‖ := norm_add_le _ _
            _ ≤ ‖w₁‖ + 2 * a := by linarith
            _ ≤ ‖w₁‖ + 2 := by nlinarith
        have h_mvt :
            ‖f (x_phys - w₁) - f (x_phys - w₂)‖ ≤
              ((3 + ‖w₁‖) ^ (8 * n) * S_d / (1 + ‖x_phys‖) ^ (8 * n)) * (2 * a) := by
          have h_bd_ball : ∀ z ∈ Metric.closedBall x_phys R,
              ‖fderiv ℝ (⇑f) z‖ ≤ (3 + ‖w₁‖) ^ (8 * n) * S_d / (1 + ‖x_phys‖) ^ (8 * n) := by
            intro z hz
            rw [Metric.mem_closedBall, dist_eq_norm] at hz
            have hz_le : ‖x_phys‖ ≤ ‖z‖ + R := by
              calc ‖x_phys‖ = ‖z + (x_phys - z)‖ := by simp
                _ ≤ ‖z‖ + ‖x_phys - z‖ := norm_add_le _ _
                _ ≤ ‖z‖ + R := by linarith [norm_sub_rev z x_phys]
            have h1_le : 1 + ‖x_phys‖ ≤ (3 + ‖w₁‖) * (1 + ‖z‖) := by
              have hznn : 0 ≤ ‖z‖ := norm_nonneg z
              have hwnn : 0 ≤ ‖w₁‖ := norm_nonneg w₁
              dsimp [R] at hz_le
              nlinarith
            have hpow_le : (1 + ‖x_phys‖) ^ (8 * n) ≤ (3 + ‖w₁‖) ^ (8 * n) * (1 + ‖z‖) ^ (8 * n) := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) h1_le _
            have hf_z : (1 + ‖z‖) ^ (8 * n) * ‖fderiv ℝ (⇑f) z‖ ≤ S_d := by
              rw [add_comm, add_pow, Finset.sum_mul]
              dsimp [S_d]
              refine Finset.sum_le_sum fun j _ => ?_
              have h_le_s : ‖z‖ ^ j * ‖fderiv ℝ (⇑f) z‖ ≤ SchwartzMap.seminorm ℂ j 1 f := by
                simpa [norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℂ j 1 f z
              calc ‖z‖ ^ j * 1 ^ (8 * n - j) * ((8 * n).choose j : ℝ) * ‖fderiv ℝ (⇑f) z‖
                  = ((8 * n).choose j : ℝ) * (‖z‖ ^ j * ‖fderiv ℝ (⇑f) z‖) := by ring
                _ ≤ ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 1 f :=
                    mul_le_mul_of_nonneg_left h_le_s (Nat.cast_nonneg _)
            rw [le_div_iff₀ (by positivity)]
            calc ‖fderiv ℝ (⇑f) z‖ * (1 + ‖x_phys‖) ^ (8 * n)
                ≤ ‖fderiv ℝ (⇑f) z‖ * ((3 + ‖w₁‖) ^ (8 * n) * (1 + ‖z‖) ^ (8 * n)) :=
                    mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
              _ = (3 + ‖w₁‖) ^ (8 * n) * ((1 + ‖z‖) ^ (8 * n) * ‖fderiv ℝ (⇑f) z‖) := by ring
              _ ≤ (3 + ‖w₁‖) ^ (8 * n) * S_d := mul_le_mul_of_nonneg_left hf_z (by positivity)
          have hdiff : ∀ z ∈ Metric.closedBall x_phys R, DifferentiableAt ℝ (⇑f) z := fun z _ =>
            (f.smooth 1).differentiable (by simp) z
          have hm := (convex_closedBall x_phys R).norm_image_sub_le_of_norm_fderiv_le
            hdiff h_bd_ball h_ball₂ h_ball₁
          have hnorm_diff : ‖(x_phys - w₁) - (x_phys - w₂)‖ = ‖w₂ - w₁‖ := by
            rw [show (x_phys - w₁) - (x_phys - w₂) = w₂ - w₁ by abel]
          rw [hnorm_diff] at hm
          exact le_trans hm (mul_le_mul_of_nonneg_left h_diff_w (by positivity))
        have h_coord_le : ∀ k : Fin n, ∀ μ : Fin 4,
            1 + a * |(centeredCoord L (xs k μ) : ℝ)| ≤ 1 + ‖x_phys‖ := by
          intro k μ
          have h1 : a * |(centeredCoord L (xs k μ) : ℝ)| = ‖(x_phys k) μ‖ := by
            change a * |(centeredCoord L (xs k μ) : ℝ)| = ‖a * (centeredCoord L (xs k μ) : ℝ)‖
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
          linarith [PiLp.norm_apply_le (x_phys k) μ, norm_le_pi_norm x_phys k]
        have h_prod_den :
            (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) ≤
              (1 + ‖x_phys‖) ^ (8 * n) := by
          calc (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)
              ≤ ∏ _k : Fin n, ∏ _μ : Fin 4, (1 + ‖x_phys‖) ^ 2 :=
                  Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                    fun k _ => Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                      pow_le_pow_left₀ (by positivity) (h_coord_le k μ) 2
            _ = (1 + ‖x_phys‖) ^ (8 * n) := by simp [Finset.prod_const, ← pow_mul]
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
        have h_prod_f :
            (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
                ‖(shiftSpaceSchwartz n v f) x_phys - f (fun k => centeredLatSite L a (xs k - δ))‖ ≤
              (2 * a) * (3 + ‖w₁‖) ^ (8 * n) * S_d := by
          rw [shiftSpaceSchwartz_apply, h_sub_eq]
          calc (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
                ‖f (x_phys - w₁) - f (x_phys - w₂)‖
              ≤ (1 + ‖x_phys‖) ^ (8 * n) *
                  (((3 + ‖w₁‖) ^ (8 * n) * S_d / (1 + ‖x_phys‖) ^ (8 * n)) * (2 * a)) :=
                  mul_le_mul h_prod_den h_mvt (norm_nonneg _) (by positivity)
            _ = (2 * a) * (3 + ‖w₁‖) ^ (8 * n) * S_d := by
                  have hne : (1 + ‖x_phys‖) ^ (8 * n) ≠ 0 := by positivity
                  field_simp [hne]
        rw [h_a_eq]
        have hKpos : (0 : ℝ) ≤ (2 * a) * (3 + ‖w₁‖) ^ (8 * n) * S_d := by
          have hpow : (0 : ℝ) ≤ (3 + ‖w₁‖) ^ (8 * n) :=
            pow_nonneg (by linarith [norm_nonneg w₁]) _
          exact mul_nonneg (mul_nonneg (by linarith [ha0]) hpow) hSd_nn
        have hstep : ∀ P Q d E K : ℝ, 0 ≤ Q → P * d ≤ K → E ≤ (18 : ℝ) ^ n →
            0 ≤ E → 0 ≤ K → P * Q * (d * E) ≤ K * (18 : ℝ) ^ n * Q := by
          intro P Q d E K hQ hpd hEM hEn hK
          have h1 : P * d * E ≤ K * (18 : ℝ) ^ n :=
            le_trans (mul_le_mul_of_nonneg_right hpd hEn) (mul_le_mul_of_nonneg_left hEM hK)
          calc P * Q * (d * E) = (P * d * E) * Q := by ring
            _ ≤ K * (18 : ℝ) ^ n * Q := mul_le_mul_of_nonneg_right h1 hQ
        calc (∏ k : Fin n, ∏ μ : Fin 4, (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) *
              (‖(shiftSpaceSchwartz n v f) x_phys - f (fun k => centeredLatSite L a (xs k - δ))‖ * ‖E_xs xs‖)
            ≤ ((2 * a) * (3 + ‖w₁‖) ^ (8 * n) * S_d) * (18 : ℝ) ^ n *
                (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
              refine hstep _ _ _ _ _ ?_ h_prod_f (hE_bd xs) (norm_nonneg _) hKpos
              exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
                div_nonneg ha0.le (sq_nonneg _)
        _ = ((18 : ℝ) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) := by
            ring
      · simp only [hin, ↓reduceIte, norm_zero, mul_zero]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hZnn : (0:ℝ) ≤ |Z_ren| ^ n := pow_nonneg (abs_nonneg Z_ren) n
    calc |Z_ren| ^ n * a ^ (4 * n) *
          ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then
              ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) -
                f (fun k => centeredLatSite L a (xs k - δ))) * E_xs xs
            else 0‖
        ≤ |Z_ren| ^ n * ∑ xs : Fin n → Lat4 L,
            a ^ (4 * n) * ‖if InInteriorBox L n xs then
              ((shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) -
                f (fun k => centeredLatSite L a (xs k - δ))) * E_xs xs
            else 0‖ := by
          have hAnn : (0:ℝ) ≤ a ^ (4 * n) := pow_nonneg ha0.le _
          have hkey : ∀ (c d : ℝ) (s : (Fin n → Lat4 L) → ℂ), 0 ≤ c → 0 ≤ d →
              c * d * ‖∑ xs : Fin n → Lat4 L, s xs‖ ≤
                c * ∑ xs : Fin n → Lat4 L, d * ‖s xs‖ := by
            intro c d s hc hd
            calc c * d * ‖∑ xs, s xs‖
                ≤ c * d * ∑ xs, ‖s xs‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hc hd)
              _ = ∑ xs, c * d * ‖s xs‖ := by rw [Finset.mul_sum]
              _ = ∑ xs, c * (d * ‖s xs‖) :=
                  Finset.sum_congr rfl fun _ _ => mul_assoc c d _
              _ = c * ∑ xs, d * ‖s xs‖ := by rw [← Finset.mul_sum]
          exact hkey _ _ _ hZnn hAnn
      _ ≤ |Z_ren| ^ n * ∑ xs : Fin n → Lat4 L,
            ((18 : ℝ) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d) *
              (∏ k : Fin n, ∏ μ : Fin 4, (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => h_term xs) hZnn
      _ = |Z_ren| ^ n * ((18 : ℝ) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d) *
            ∑ xs : Fin n → Lat4 L, ∏ k : Fin n, ∏ μ : Fin 4,
              (a / (1 + a * |(centeredCoord L (xs k μ) : ℝ)|) ^ 2) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ |Z_ren| ^ n * ((18 : ℝ) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d) *
            (4096 : ℝ) ^ n := by
          have hAnn : (0:ℝ) ≤ a ^ (4 * n) := pow_nonneg ha0.le _
          have hKnn : (0:ℝ) ≤ (18 : ℝ) ^ n * (2 * a) *
              (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d :=
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) n)
              (by linarith [ha0.le]))
              (pow_nonneg (by linarith [norm_nonneg (spaceShiftVec n v)]) _)) hSd_nn
          exact mul_le_mul_of_nonneg_left h_nd (mul_nonneg hZnn hKnn)
      _ = (|Z_ren| * 73728) ^ n * (2 * a) * (3 + ‖spaceShiftVec n v‖) ^ (8 * n) * S_d := by
          have h73 : (73728 : ℝ) = 18 * 4096 := by norm_num
          rw [h73, mul_pow, mul_pow]
          ring
  have h_out_bound :
      |Z_ren| ^ n * a ^ (4 * n) *
          ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then 0
            else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
              f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖ ≤
        (|Z_ren| * 73728) ^ n * (8 / (a * (L : ℝ))) *
          (∑ j ∈ Finset.range (8 * n + 2),
            ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (shiftSpaceSchwartz n v f)) +
        (|Z_ren| * 73728) ^ n * (16 / (a * (L : ℝ))) *
          (∑ j ∈ Finset.range (8 * n + 2),
            ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) := by
    have h_sum_split :
        ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then 0
            else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
              f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖ ≤
        (18 : ℝ) ^ n * (∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then 0
            else ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖) +
        (18 : ℝ) ^ n * (∑ xs : Fin n → Lat4 L,
            if InHalfInteriorBox L n (fun k => xs k - δ) then 0
            else ‖f (fun k => centeredLatSite L a (xs k - δ))‖) := by
      calc ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then 0
            else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
              f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖
          ≤ ∑ xs : Fin n → Lat4 L,
              ‖if InInteriorBox L n xs then 0
               else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
                 f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖ := norm_sum_le _ _
        _ ≤ ∑ xs : Fin n → Lat4 L,
              ((18 : ℝ) ^ n * (if InInteriorBox L n xs then 0
                else ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖) +
               (18 : ℝ) ^ n * (if InHalfInteriorBox L n (fun k => xs k - δ) then 0
                else ‖f (fun k => centeredLatSite L a (xs k - δ))‖)) := by
            refine Finset.sum_le_sum fun xs _ => ?_
            by_cases hin : InInteriorBox L n xs
            · simp only [hin, ↓reduceIte, norm_zero, mul_zero, zero_add]
              split_ifs <;> positivity
            · have h_not_half := not_inHalfInteriorBox_sub hL xs hin δ hδ_lt
              simp only [hin, h_not_half, ↓reduceIte]
              calc ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
                      f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖
                  ≤ ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs‖ +
                    ‖f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖ := norm_sub_le _ _
                _ ≤ ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖ * ‖E_xs xs‖ +
                    ‖f (fun k => centeredLatSite L a (xs k - δ))‖ * ‖E_xs xs‖ := by
                      refine add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
                _ ≤ ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖ * (18 : ℝ) ^ n +
                    ‖f (fun k => centeredLatSite L a (xs k - δ))‖ * (18 : ℝ) ^ n := by
                      gcongr <;> exact hE_bd xs
                _ = (18 : ℝ) ^ n * ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖ +
                    (18 : ℝ) ^ n * ‖f (fun k => centeredLatSite L a (xs k - δ))‖ := by ring
        _ = (18 : ℝ) ^ n * (∑ xs : Fin n → Lat4 L,
              if InInteriorBox L n xs then 0
              else ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖) +
            (18 : ℝ) ^ n * (∑ xs : Fin n → Lat4 L,
              if InHalfInteriorBox L n (fun k => xs k - δ) then 0
              else ‖f (fun k => centeredLatSite L a (xs k - δ))‖) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h_ext1 := centered_exterior_tail_bound L n (by omega) ha0 ha1 (shiftSpaceSchwartz n v f)
    have h_ext2_eq :
        (∑ xs : Fin n → Lat4 L,
          if InHalfInteriorBox L n (fun k => xs k - δ) then 0
          else ‖f (fun k => centeredLatSite L a (xs k - δ))‖) =
        ∑ xs : Fin n → Lat4 L,
          if InHalfInteriorBox L n xs then 0
          else ‖f (fun k => centeredLatSite L a (xs k))‖ := by
      let e : (Fin n → Lat4 L) ≃ (Fin n → Lat4 L) :=
        { toFun := fun xs k => xs k - δ
          invFun := fun xs k => xs k + δ
          left_inv := fun xs => by funext k; exact sub_add_cancel (xs k) δ
          right_inv := fun xs => by funext k; exact add_sub_cancel_right (xs k) δ }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have h_ext2 := centered_half_exterior_tail_bound L n (by omega) ha0 ha1 f
    rw [← h_ext2_eq] at h_ext2
    have h73 : (73728 : ℝ) = 18 * 4096 := by norm_num
    calc |Z_ren| ^ n * a ^ (4 * n) *
          ‖∑ xs : Fin n → Lat4 L,
            if InInteriorBox L n xs then 0
            else (shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k)) * E_xs xs -
              f (fun k => centeredLatSite L a (xs k - δ)) * E_xs xs‖
        ≤ |Z_ren| ^ n * (18 : ℝ) ^ n * (a ^ (4 * n) *
            ∑ xs : Fin n → Lat4 L, if InInteriorBox L n xs then 0
              else ‖(shiftSpaceSchwartz n v f) (fun k => centeredLatSite L a (xs k))‖) +
          |Z_ren| ^ n * (18 : ℝ) ^ n * (a ^ (4 * n) *
            ∑ xs : Fin n → Lat4 L, if InHalfInteriorBox L n (fun k => xs k - δ) then 0
              else ‖f (fun k => centeredLatSite L a (xs k - δ))‖) := by
          have := mul_le_mul_of_nonneg_left h_sum_split (by positivity : 0 ≤ |Z_ren| ^ n * a ^ (4 * n))
          linarith
      _ ≤ |Z_ren| ^ n * (18 : ℝ) ^ n * ((8 / (a * (L : ℝ))) * (4096 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 2),
              ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (shiftSpaceSchwartz n v f)) +
          |Z_ren| ^ n * (18 : ℝ) ^ n * ((16 / (a * (L : ℝ))) * (4096 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 2),
              ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) := by
          gcongr
      _ = (|Z_ren| * 73728) ^ n * (8 / (a * (L : ℝ))) *
            (∑ j ∈ Finset.range (8 * n + 2),
              ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (shiftSpaceSchwartz n v f)) +
          (|Z_ren| * 73728) ^ n * (16 / (a * (L : ℝ))) *
            (∑ j ∈ Finset.range (8 * n + 2),
              ((8 * n + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) := by
          rw [h73, mul_pow, mul_pow]; ring
  rw [h_split]
  have h_key : ∀ (S₁ S₂ : ℂ),
      |Z_ren| ^ n * a ^ (4 * n) * ‖S₁ + S₂‖ ≤
        |Z_ren| ^ n * a ^ (4 * n) * ‖S₁‖ + |Z_ren| ^ n * a ^ (4 * n) * ‖S₂‖ := by
    intro S₁ S₂
    have hZnn : (0 : ℝ) ≤ |Z_ren| ^ n := pow_nonneg (abs_nonneg Z_ren) n
    have hAnn : (0 : ℝ) ≤ a ^ (4 * n) := pow_nonneg ha0.le _
    calc |Z_ren| ^ n * a ^ (4 * n) * ‖S₁ + S₂‖
        ≤ |Z_ren| ^ n * a ^ (4 * n) * (‖S₁‖ + ‖S₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le S₁ S₂) (mul_nonneg hZnn hAnn)
      _ = |Z_ren| ^ n * a ^ (4 * n) * ‖S₁‖ + |Z_ren| ^ n * a ^ (4 * n) * ‖S₂‖ :=
          mul_add _ _ _
  refine le_trans (h_key _ _) ?_
  linarith [h_in_bound, h_out_bound]

/-- **3D Spatial Translation Invariance of `S_inf` (`h_S_space`)** and resulting
    `OSAnalyticCore.h_space_inv` for any continuum limit sequence with `a_m → 0`,
    `a_m * L_m → ∞`, `|Z_m|^n * a_m → 0`, and `|Z_m|^n / (a_m * L_m) → 0`. -/
theorem canonicalMagneticSchwinger_space_shift_tendsto
    (N : ℕ) [NeZero N]
    (L_vol : ℕ → ℕ) [∀ m, NeZero (L_vol m)]
    (a β Z_ren : ℕ → ℝ)
    (ha0 : ∀ m, 0 < a m) (ha1 : ∀ m, a m ≤ 1)
    (ha_lim : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hβ : ∀ m, 0 ≤ β m)
    (h_box_lim : Filter.Tendsto (fun m => a m * (L_vol m : ℝ)) Filter.atTop Filter.atTop)
    (hZa_lim : ∀ n : ℕ, Filter.Tendsto (fun m => |Z_ren m| ^ n * a m) Filter.atTop (𝓝 0))
    (hZbox_lim : ∀ n : ℕ,
      Filter.Tendsto (fun m => |Z_ren m| ^ n / (a m * (L_vol m : ℝ))) Filter.atTop (𝓝 0))
    (S_inf : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ)
    (h_lim : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      Filter.Tendsto (fun m =>
        canonicalMagneticSchwinger N (L_vol m) n (a m) (β m) (Z_ren m) f)
        Filter.atTop (𝓝 (S_inf n f))) :
    ∀ (k : ℕ) (v : Fin 3 → ℝ) (f : EuclideanSchwartz k),
      S_inf k (shiftSpaceSchwartz k v f) = S_inf k f := by
  intro k v f
  have h_diff_tend : Filter.Tendsto (fun m =>
      ‖canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m)
          (shiftSpaceSchwartz k v f) -
        canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m) f‖)
      Filter.atTop (𝓝 0) := by
    let C₁ : ℝ := (73728 : ℝ) ^ k * 2 * (3 + ‖spaceShiftVec k v‖) ^ (8 * k) *
      ∑ j ∈ Finset.range (8 * k + 1), ((8 * k).choose j : ℝ) * SchwartzMap.seminorm ℂ j 1 f
    let C₂ : ℝ := (73728 : ℝ) ^ k * 8 *
      ∑ j ∈ Finset.range (8 * k + 2),
        ((8 * k + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (shiftSpaceSchwartz k v f)
    let C₃ : ℝ := (73728 : ℝ) ^ k * 16 *
      ∑ j ∈ Finset.range (8 * k + 2),
        ((8 * k + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f
    have h_ev_box : ∀ᶠ m in Filter.atTop,
        16 ≤ L_vol m ∧ ∀ i : Fin 3, |v i| / a m + 2 ≤ (L_vol m : ℝ) / 8 := by
      let V : ℝ := max (|v 0|) (max (|v 1|) (|v 2|))
      have h_ev_al : ∀ᶠ m in Filter.atTop, 8 * (V + 2) ≤ a m * (L_vol m : ℝ) :=
        (Filter.tendsto_atTop.mp h_box_lim) (8 * (V + 2))
      filter_upwards [h_ev_al] with m hm
      have hL16_r : (16 : ℝ) ≤ (L_vol m : ℝ) := by
        have h1 : 16 * a m ≤ a m * (L_vol m : ℝ) := by
          have : 16 ≤ 8 * (V + 2) := by
            have hV : 0 ≤ V := le_trans (abs_nonneg (v 0)) (le_max_left _ _)
            linarith
          have h_a16 : 16 * a m ≤ 16 := by nlinarith [ha1 m, ha0 m]
          linarith
        have h2 : 16 * a m ≤ (L_vol m : ℝ) * a m := by linarith
        exact le_of_mul_le_mul_right h2 (ha0 m)
      refine ⟨by exact_mod_cast hL16_r, fun i => ?_⟩
      have hvi : |v i| ≤ V := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have h_mul : |v i| + 2 * a m ≤ a m * (L_vol m : ℝ) / 8 := by
        have h2a : 2 * a m ≤ 2 := by nlinarith [ha1 m]
        linarith
      have ha_ne : a m ≠ 0 := ne_of_gt (ha0 m)
      have h1 : |v i| / a m + 2 = (|v i| + 2 * a m) / a m := by field_simp
      have h2 : (|v i| + 2 * a m) / a m ≤ (L_vol m : ℝ) / 8 := by
        rw [div_le_iff₀ (ha0 m), mul_comm ((L_vol m : ℝ) / 8) (a m), ← mul_div_assoc]
        exact h_mul
      rw [h1]
      exact h2
    have h_ev_bd : ∀ᶠ m in Filter.atTop,
        ‖canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m)
            (shiftSpaceSchwartz k v f) -
          canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m) f‖ ≤
        (|Z_ren m| ^ k * a m) * C₁ + (|Z_ren m| ^ k / (a m * (L_vol m : ℝ))) * (C₂ + C₃) := by
      filter_upwards [h_ev_box] with m ⟨hL16, hbox⟩
      have hbd := canonicalMagneticSchwinger_space_shift_diff_le N (L_vol m) k hL16
        (ha0 m) (ha1 m) (hβ m) (Z_ren m) v hbox f
      refine hbd.trans_eq ?_
      dsimp [C₁, C₂, C₃]
      rw [mul_pow]
      ring
    have h_rhs_tend : Filter.Tendsto (fun m =>
        (|Z_ren m| ^ k * a m) * C₁ + (|Z_ren m| ^ k / (a m * (L_vol m : ℝ))) * (C₂ + C₃))
        Filter.atTop (𝓝 0) := by
      simpa using ((hZa_lim k).mul_const C₁).add ((hZbox_lim k).mul_const (C₂ + C₃))
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) h_ev_bd h_rhs_tend
  have h_sub_tend : Filter.Tendsto (fun m =>
      canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m)
          (shiftSpaceSchwartz k v f) -
        canonicalMagneticSchwinger N (L_vol m) k (a m) (β m) (Z_ren m) f)
      Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa using h_diff_tend
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h_lim k _).sub (h_lim k f)) h_sub_tend)

/-- **Closes `OSAnalyticCore.h_space_inv`** unconditionally from `canonicalMagneticSchwinger_space_shift_tendsto`. -/
theorem os_h_space_inv_from_lattice
    {N : ℕ} {hN : 2 ≤ N}
    (B : BalabanWeakCouplingCore N hN)
    (ha_lim : Filter.Tendsto (fun m => ymSpacing (B.φ m)) Filter.atTop (𝓝 0))
    (h_box_lim : Filter.Tendsto (fun m =>
      ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)) Filter.atTop Filter.atTop)
    (hZa_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n * ymSpacing (B.φ m)) Filter.atTop (𝓝 0))
    (hZbox_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n / (ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)))
      Filter.atTop (𝓝 0)) :
    ∀ (v : Fin 3 → ℝ) (F G : BorchersPos),
      concreteBorchersForm (toConcreteBalabanTarget B).C (borchersSpaceShift v F)
        (borchersSpaceShift v G) =
      concreteBorchersForm (toConcreteBalabanTarget B).C F G := by
  letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
  letI : ∀ m, NeZero (2 * B.M_vol m) := fun m =>
    ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (B.M_vol m))⟩
  have hS := canonicalMagneticSchwinger_space_shift_tendsto N (fun m => 2 * B.M_vol m)
    (fun m => ymSpacing (B.φ m)) (fun m => ymBetaAF N (B.φ m)) B.Z_ren
    (fun m => ymSpacing_pos (B.φ m))
    (fun m => by
      unfold ymSpacing
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (B.φ m)]) (by positivity))
    ha_lim (fun m => (ymBetaAF_pos hN (B.φ m)).le) h_box_lim hZa_lim hZbox_lim B.S_inf B.h_lim
  exact concreteBorchersForm_space_inv (toConcreteBalabanTarget B).C hS

end Imscribing.YangMills.SpaceShiftLimit

#print axioms Imscribing.YangMills.SpaceShiftLimit.centeredCoord_intCast
#print axioms Imscribing.YangMills.SpaceShiftLimit.two_zdiv_eight_le_zdiv_four
#print axioms Imscribing.YangMills.SpaceShiftLimit.centeredCoord_add_exact
#print axioms Imscribing.YangMills.SpaceShiftLimit.not_inHalfInteriorBox_sub
#print axioms Imscribing.YangMills.SpaceShiftLimit.centered_half_exterior_tail_bound
#print axioms Imscribing.YangMills.SpaceShiftLimit.approxSpaceLat_centered_lt
#print axioms Imscribing.YangMills.SpaceShiftLimit.approxSpaceLat_diff_norm
#print axioms Imscribing.YangMills.SpaceShiftLimit.canonicalMagneticSchwinger_space_shift_diff_le
#print axioms Imscribing.YangMills.SpaceShiftLimit.canonicalMagneticSchwinger_space_shift_tendsto
#print axioms Imscribing.YangMills.SpaceShiftLimit.os_h_space_inv_from_lattice
