module

import Imscribing.YangMills.CanonicalLatticeBorchers4D

/-!
# Lattice Translation Invariance of the Canonical Magnetic Schwinger Functional

Combines `shiftConfig` / `wilsonAction_shiftConfig` (WilsonLattice4D),
`wilsonHaar_shiftInvariant` (CanonicalHaar4D), and `spatialPlaqDensity_shiftConfig`
into full translation invariance of `canonicalMagneticSchwinger` under lattice
spatial shifts `xs k ↦ xs k + δ`, provided the test function is shifted
accordingly by `centeredLatSite`.
-/

noncomputable section

namespace Imscribing.YangMills.LatticeShift4D

set_option maxHeartbeats 1000000

open MeasureTheory
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D
open Imscribing.YangMills.LatticeSchwingerRP4D
open Imscribing.YangMills.CenteredTranslation4D
open Imscribing.YangMills.CanonicalHaar4D
open Imscribing.YangMills.CanonicalLatticeBorchers

theorem spatialPlaqDensity_shiftConfig (N L : ℕ) [NeZero N] (δ : Lat4 L)
    (U : LinkConfig N L) (x : Lat4 L) :
    spatialPlaqDensity N L (shiftConfig δ U) x = spatialPlaqDensity N L U (x + δ) := by
  unfold spatialPlaqDensity
  simp only [plaquetteHolonomy_shiftConfig]

theorem wilsonExpectation_shiftInvariant (N L : ℕ) [NeZero N] [NeZero L]
    (β : ℝ) (δ : Lat4 L)
    (F : LinkConfig N L → ℂ)
    (hF_meas : letI := borel (GaugeGroup N); Measurable F) :
    letI := borel (GaugeGroup N)
    wilsonExpectation N L β (wilsonHaarLinkMeasure N L) (fun U => F (shiftConfig δ U)) =
      wilsonExpectation N L β (wilsonHaarLinkMeasure N L) F := by
  letI := borel (GaugeGroup N)
  have h_mp := wilsonHaar_shiftInvariant N L δ
  have h_shift_meas : Measurable (shiftConfig (N := N) (L := L) δ) :=
    measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun μ =>
      (measurable_pi_apply μ).comp
        (measurable_pi_apply (x + δ) : Measurable fun U : LinkConfig N L => U (x + δ))
  have h_act_meas : Measurable (fun U : LinkConfig N L => wilsonAction N L β U) :=
    canonicalWilsonActionMeasurable N L β
  have hg_meas : Measurable (fun U : LinkConfig N L =>
      F U * (Real.exp (-wilsonAction N L β U) : ℂ)) :=
    hF_meas.mul (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp h_act_meas.neg))
  unfold wilsonExpectation
  congr 1
  have h_eq : (fun U : LinkConfig N L =>
      F (shiftConfig δ U) * (Real.exp (-wilsonAction N L β U) : ℂ)) =
      fun U => (fun V => F V * (Real.exp (-wilsonAction N L β V) : ℂ)) (shiftConfig δ U) := by
    funext U
    dsimp only
    rw [wilsonAction_shiftConfig]
  rw [h_eq]
  conv_rhs => rw [← h_mp, integral_map h_shift_meas.aemeasurable hg_meas.aestronglyMeasurable]

theorem canonicalMagneticSchwinger_lat_shift (N L n : ℕ) [NeZero N] [NeZero L]
    (a β Z_ren : ℝ) (δ : Lat4 L) (f f_δ : EuclideanSchwartz n)
    (hf : ∀ xs : Fin n → Lat4 L,
      f_δ (fun k => centeredLatSite L a (xs k)) =
        f (fun k => centeredLatSite L a (xs k + δ))) :
    canonicalMagneticSchwinger N L n a β Z_ren f_δ =
      canonicalMagneticSchwinger N L n a β Z_ren f := by
  letI := borel (GaugeGroup N)
  simp only [canonicalMagneticSchwinger]
  let e : (Fin n → Lat4 L) ≃ (Fin n → Lat4 L) :=
    { toFun := fun xs k => xs k + δ
      invFun := fun xs k => xs k - δ
      left_inv := fun xs => by funext k; exact add_sub_cancel_right (xs k) δ
      right_inv := fun xs => by funext k; exact sub_add_cancel (xs k) δ }
  refine congrArg (fun S => (Z_ren ^ n * a ^ (4 * n) : ℂ) * S)
    (Fintype.sum_equiv e _ _ fun xs => ?_)
  rw [hf xs]
  have hfun : (fun U : LinkConfig N L =>
      (∏ k : Fin n, spatialPlaqDensity N L U (e xs k) : ℂ)) =
      (fun V : LinkConfig N L =>
        (∏ k : Fin n, spatialPlaqDensity N L V (xs k) : ℂ)) ∘ shiftConfig δ := by
    funext U
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [spatialPlaqDensity_shiftConfig]
    rfl
  have hE : wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
      (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (xs k) : ℂ)) =
      wilsonExpectation N L β (wilsonHaarLinkMeasure N L)
      (fun U => (∏ k : Fin n, spatialPlaqDensity N L U (e xs k) : ℂ)) := by
    rw [hfun]
    exact (wilsonExpectation_shiftInvariant N L β δ
      (fun V : LinkConfig N L => (∏ k : Fin n, spatialPlaqDensity N L V (xs k) : ℂ))
      (canonicalSpatialPlaqProdMeasurable N L n xs)).symm
  rw [hE]
  rfl

end Imscribing.YangMills.LatticeShift4D

#print axioms Imscribing.YangMills.LatticeShift4D.spatialPlaqDensity_shiftConfig
#print axioms Imscribing.YangMills.LatticeShift4D.wilsonExpectation_shiftInvariant
#print axioms Imscribing.YangMills.LatticeShift4D.canonicalMagneticSchwinger_lat_shift
