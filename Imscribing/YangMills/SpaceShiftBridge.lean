module

import Imscribing.YangMills.BorchersPairingFromSchwinger
import Imscribing.YangMills.ConcreteTensorProductSchwartz
import Imscribing.YangMills.SpatialISO3UnitariesOnOS
import Imscribing.YangMills.ConcreteMinimalClayReduction

noncomputable section

namespace Imscribing.YangMills.SpaceShiftBridge

open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.OSBorchers
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.BorchersSchwinger
open Imscribing.YangMills.ConcreteReflectOps
open Imscribing.YangMills.ConcreteTensorSchwartz
open Imscribing.YangMills.SpatialISO3Unitaries
open Imscribing.YangMills.ConcreteMinimalReduction

private lemma euclidTimeReflect_spaceShiftVec (m : ℕ) (v : Fin 3 → ℝ) :
    euclidTimeReflect m (spaceShiftVec m v) = spaceShiftVec m v := by
  have h0 : ∀ k : Fin m, (spaceShiftVec m v k).ofLp 0 = 0 := by
    intro k
    simp only [spaceShiftVec, WithLp.equiv_symm_apply, Matrix.cons_val_zero]
  ext k μ
  dsimp [euclidTimeReflect, ConcreteSchwartzShiftAndReflect.timeReflectCLM]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ConcreteSchwartzShiftAndReflect.stdBasis4_apply, Fin.isValue, h0]
  split_ifs <;> ring

private lemma reflectConjSchwartz_shiftSpace (m : ℕ) (v : Fin 3 → ℝ)
    (f : EuclideanSchwartz m) :
    reflectConjSchwartz m (shiftSpaceSchwartz m v f) =
      shiftSpaceSchwartz m v (reflectConjSchwartz m f) := by
  ext x
  simp only [reflectConjSchwartz_apply, shiftSpaceSchwartz_apply]
  have h_sub : euclidTimeReflect m (x - spaceShiftVec m v) =
      euclidTimeReflect m x - spaceShiftVec m v := by
    rw [map_sub, euclidTimeReflect_spaceShiftVec]
  rw [h_sub]

private lemma projLeft_spaceShiftVec (m n : ℕ) (v : Fin 3 → ℝ) :
    projLeft m n (spaceShiftVec (m + n) v) = spaceShiftVec m v := by
  ext k μ
  rfl

private lemma projRight_spaceShiftVec (m n : ℕ) (v : Fin 3 → ℝ) :
    projRight m n (spaceShiftVec (m + n) v) = spaceShiftVec n v := by
  ext k μ
  rfl

private lemma tensorSchwartz_shiftSpace (m n : ℕ) (v : Fin 3 → ℝ)
    (f : EuclideanSchwartz m) (g : EuclideanSchwartz n) :
    tensorSchwartz (shiftSpaceSchwartz m v f) (shiftSpaceSchwartz n v g) =
      shiftSpaceSchwartz (m + n) v (tensorSchwartz f g) := by
  ext x
  have hL : projLeft m n (x - spaceShiftVec (m + n) v) =
      projLeft m n x - spaceShiftVec m v := by
    rw [map_sub, projLeft_spaceShiftVec]
  have hR : projRight m n (x - spaceShiftVec (m + n) v) =
      projRight m n x - spaceShiftVec n v := by
    rw [map_sub, projRight_spaceShiftVec]
  change f (projLeft m n x - spaceShiftVec m v) * g (projRight m n x - spaceShiftVec n v) =
    f (projLeft m n (x - spaceShiftVec (m + n) v)) *
      g (projRight m n (x - spaceShiftVec (m + n) v))
  rw [hL, hR]

/-- Reduces `OSAnalyticCore.h_space_inv` directly to 3D spatial translation invariance
    of the underlying continuum Schwinger functionals `C.S`. -/
theorem concreteBorchersForm_space_inv
    (C : ContinuumSchwingerOS)
    (h_S_space : ∀ (k : ℕ) (v : Fin 3 → ℝ) (f : EuclideanSchwartz k),
      C.S k (shiftSpaceSchwartz k v f) = C.S k f)
    (v : Fin 3 → ℝ) (F G : BorchersPos) :
    concreteBorchersForm C (borchersSpaceShift v F) (borchersSpaceShift v G) =
      concreteBorchersForm C F G := by
  unfold concreteBorchersForm borchersSpaceShift
  refine borchersForm_mapRange_invariant C concreteReflectTensorData (shiftSpacePos v) ?_ F G
  intro m n fm gn
  change C.S (m + n)
      (tensorSchwartz (reflectConjSchwartz m (shiftSpaceSchwartz m v fm.1))
        (shiftSpaceSchwartz n v gn.1)) =
    C.S (m + n) (tensorSchwartz (reflectConjSchwartz m fm.1) gn.1)
  rw [reflectConjSchwartz_shiftSpace, tensorSchwartz_shiftSpace]
  exact h_S_space (m + n) v _

end Imscribing.YangMills.SpaceShiftBridge

#print axioms Imscribing.YangMills.SpaceShiftBridge.euclidTimeReflect_spaceShiftVec
#print axioms Imscribing.YangMills.SpaceShiftBridge.reflectConjSchwartz_shiftSpace
#print axioms Imscribing.YangMills.SpaceShiftBridge.projLeft_spaceShiftVec
#print axioms Imscribing.YangMills.SpaceShiftBridge.projRight_spaceShiftVec
#print axioms Imscribing.YangMills.SpaceShiftBridge.tensorSchwartz_shiftSpace
#print axioms Imscribing.YangMills.SpaceShiftBridge.concreteBorchersForm_space_inv
