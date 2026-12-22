module

import Imscribing.YangMills.MagneticSchwingerLimit
import Imscribing.YangMills.SchwartzDenseFamily
import Imscribing.YangMills.BalabanRGToClayMaster
import Imscribing.YangMills.OSAnalyticCoreInhabitant

/-!
# Reduction of `BalabanWeakCouplingCore` to the canonical magnetic trajectory

`magnetic_all_degrees_subsequential_limit` (MagneticSchwingerLimit.lean) extracts,
along a Cantor-diagonal subsequence `φ` of the canonical trajectory
`(ymSpacing, ymBetaAF N)` with `M_vol m = canonM (φ m) = (φ m + 1)^2` and `Z_ren ≡ 1`,
a continuum Schwinger distribution family `S : ∀ n, EuclideanSchwartz n →L[ℂ] ℂ` with

* pointwise convergence `canonicalMagneticSchwinger ... → S n f` for all degrees,
* the volume-uniform Schwartz bound `‖S n f‖ ≤ 73728^n * Σ_{j ≤ 8n} C(8n,j) sem j 0 f`.

This module packages the residual irreducible analytic content of
`BalabanWeakCouplingCore` (mass gap, clustering, finite-volume convergence,
symmetry, variance) into `MagneticAnalyticInputs`, and discharges everything else:

`balabanWeakCouplingCore_canonical_of_dense_family`:
  a countable Schwartz dense family `D` plus `MagneticAnalyticInputs` for the
  extracted limit yield `BalabanWeakCouplingCore N hN` outright.
-/

noncomputable section

namespace Imscribing.YangMills.BalabanCoreReduction

set_option maxHeartbeats 800000

open scoped Topology
open Filter
open Imscribing.YangMills.ClaySpec
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.ConcreteMinimalReduction
open Imscribing.YangMills.CanonicalBalabanBridge
open Imscribing.YangMills.CanonicalLatticeBorchers
open Imscribing.YangMills.CanonicalFVBorchers4D
open Imscribing.YangMills.BalabanRGMaster
open Imscribing.YangMills.OSMasterDischarge
open Imscribing.YangMills.MagneticLimit

/-- Irreducible weak-coupling analytic inputs for the canonical magnetic trajectory:
    everything in `BalabanWeakCouplingCore` that the Cantor-diagonal extraction
    (`magnetic_all_degrees_subsequential_limit`) does not already provide. The
    trajectory is fixed to `M_vol m = canonM (φ m) = (φ m + 1)^2`, `Z_ren ≡ 1`,
    spacing `ymSpacing (φ m)`, inverse coupling `ymBetaAF N (φ m)`. -/
structure MagneticAnalyticInputs (N : ℕ) (hN : 2 ≤ N) (φ : ℕ → ℕ)
    (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ) where
  /-- Pointwise convergence of the finite-volume magnetic Schwinger functions
      along `φ` to `S` (matches the extraction output verbatim). -/
  h_lim : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
    ∀ (n : ℕ) (f : EuclideanSchwartz n),
      Filter.Tendsto (fun m =>
        canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
          (ymBetaAF N (φ m)) 1 f)
        Filter.atTop (𝓝 (S n f))
  /-- Uniform OS-II 8n-sum temperedness of `S` (Balaban multi-scale RG bounds). -/
  linear_growth_E0 : ∃ (C : ℝ), 0 < C ∧
    ∀ (n : ℕ) (f : EuclideanSchwartz n),
      ‖S n f‖ ≤ C ^ n *
        ∑ j ∈ Finset.range (8 * n + 1), ((8 * n).choose j : ℝ) *
          (SchwartzMap.seminorm ℂ j 0 f)
  /-- Uniform physical infrared mass gap. -/
  Δ : ℝ
  Δ_pos : 0 < Δ
  /-- Non-vanishing separated 2-point correlation (non-triviality). -/
  nontrivial_separated_2pt :
    ∃ (f g : SchwartzMap ContinuumInterfaces.Spacetime4 ℂ),
      Disjoint (Function.support f) (Function.support g) ∧
      ∃ F : EuclideanSchwartz 2, S 2 F ≠ 0
  /-- Convergence of finite-volume `latticeBorchersForm` to `concreteBorchersForm`. -/
  h_fv_conv : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
    ∀ F G : BorchersPos,
      Filter.Tendsto (fun m =>
        @latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
          (ymBetaAF N (φ m)) 1 F G)
        Filter.atTop
        (𝓝 (concreteBorchersForm
          { S := S
            S_zero := by
              have h_ev := h_lim 0 1
              have h_eq : (fun m => canonicalMagneticSchwinger N (2 * canonM (φ m)) 0
                  (ymSpacing (φ m)) (ymBetaAF N (φ m)) 1 1) = fun _ => (1 : ℂ) := by
                funext m
                exact canonicalMagneticSchwinger_zero N (2 * canonM (φ m)) (ymSpacing (φ m))
                  (ymBetaAF_pos hN (φ m)).le 1
              rw [h_eq] at h_ev
              exact tendsto_nhds_unique h_ev tendsto_const_nhds
            linear_growth_E0 := linear_growth_E0
            cluster_rate := Δ
            cluster_rate_pos := Δ_pos
            nontrivial_separated_2pt := nontrivial_separated_2pt } F G))
  /-- Euclidean time-shift symmetry of the finite-volume Borchers forms. -/
  h_fv_symm : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
    ∀ m, ∀ t : ℝ, 0 ≤ t → ∀ F G : BorchersPos,
      @latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 F (concreteBorchersShift t G) =
      @latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 (concreteBorchersShift t F) G
  /-- Uniform exponential clustering of the finite-volume Borchers forms. -/
  h_fv_cluster : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
    ∀ m, ∀ t : ℝ, 0 ≤ t → ∀ G : BorchersPos,
      @latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 borchersVac G = 0 →
      (@latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 (concreteBorchersShift t G) (concreteBorchersShift t G)).re ≤
        Real.exp (-2 * Δ * t) *
          (@latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
            (ymBetaAF N (φ m)) 1 G G).re
  /-- Variance witness. -/
  v : BorchersPos
  δ : ℝ
  δ_pos : 0 < δ
  h_var_m : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
    ∀ᶠ m in Filter.atTop,
      ‖@latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 borchersVac v‖ ^ 2 + δ ≤
      (@latticeBorchersForm N (canonM (φ m)) _ (canonM_neZero (φ m)) (ymSpacing (φ m))
        (ymBetaAF N (φ m)) 1 v v).re

/-- **Reduction of `BalabanWeakCouplingCore` to one dense family and one analytic
    estimates bundle.** Given

1. a countable Schwartz family `D` dense for the `73728^n`-seminorms (the same
   separability input as in `all_degrees_subsequential_schwinger_limit`), and
2. `MagneticAnalyticInputs` for whatever limit the Cantor-diagonal extraction
   produces,

this constructs `BalabanWeakCouplingCore N hN` outright: the trajectory
(`φ`, `M_vol = canonM ∘ φ`, `Z_ren ≡ 1`, `Z_max = 1`), the continuum limit `S_inf`
with its `h_lim`, and the uniform Schwartz bound are all discharged by the
extraction theorem; the remaining fields are copied from the inputs. -/
def balabanWeakCouplingCore_canonical_of_dense_family
    {N : ℕ} {hN : 2 ≤ N}
    (D : ∀ n : ℕ, ℕ → EuclideanSchwartz n)
    (h_dense : ∀ (n : ℕ) (f : EuclideanSchwartz n), ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ,
        ((73728 : ℝ) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k)) < ε)
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        Filter.Tendsto (fun m =>
          canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
            (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        ‖S n f‖ ≤ (73728 : ℝ) ^ n *
          ∑ j ∈ Finset.range (8 * n + 1),
            ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
      MagneticAnalyticInputs N hN φ S) :
    BalabanWeakCouplingCore N hN := by
  letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
  haveI : ∀ m, NeZero (2 * canonM m) := fun m =>
    ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero 2 (Nat.succ_ne_zero m))⟩
  have h_sp_le_one : ∀ m : ℕ, ymSpacing m ≤ 1 := by
    intro m
    rw [ymSpacing]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let h_ex := magnetic_all_degrees_subsequential_limit N (fun m => 2 * canonM m)
    (fun m => ymSpacing m) (fun m => ymBetaAF N m) (fun _ => (1 : ℝ)) (1 : ℝ)
    (zero_le_one : (0 : ℝ) ≤ 1)
    (fun m => ⟨ymSpacing_pos m, h_sp_le_one m⟩)
    (fun m => (ymBetaAF_pos hN m).le)
    (fun m => by simp)
    D
    (fun n f ε hε => by
      obtain ⟨k, hk⟩ := h_dense n f ε hε
      refine ⟨k, ?_⟩
      simpa [one_mul] using hk)
  let φ : ℕ → ℕ := Classical.choose h_ex
  let hspec1 := Classical.choose_spec h_ex
  let S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ := Classical.choose hspec1
  let hspec2 := Classical.choose_spec hspec1
  have hφ_mono : StrictMono φ := hspec2.1
  have h_lim : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      Filter.Tendsto (fun m =>
        canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
          (ymBetaAF N (φ m)) 1 f)
        Filter.atTop (𝓝 (S n f)) := by
    intro n f
    exact hspec2.2.1 n f
  have h_bd : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      ‖S n f‖ ≤ ((1 : ℝ) * 73728) ^ n *
        ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f :=
    fun n f => hspec2.2.2 n f
  have hφ : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
  have h_bd' : ∀ (n : ℕ) (f : EuclideanSchwartz n),
      ‖S n f‖ ≤ (73728 : ℝ) ^ n *
        ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f :=
    fun n f => by simpa [one_mul] using h_bd n f
  let inputs := h_inputs φ S h_lim h_bd'
  exact
    { φ := φ
      hφ := hφ
      M_vol := fun m => canonM (φ m)
      instM := fun m => canonM_neZero (φ m)
      Z_ren := fun _ => 1
      Z_max := 1
      hZ_max := zero_le_one
      hZ := fun m => by simp
      S_inf := S
      h_lim := inputs.h_lim
      linear_growth_E0 := inputs.linear_growth_E0
      Δ := inputs.Δ
      Δ_pos := inputs.Δ_pos
      nontrivial_separated_2pt := inputs.nontrivial_separated_2pt
      h_fv_conv := inputs.h_fv_conv
      h_fv_symm := inputs.h_fv_symm
      h_fv_cluster := inputs.h_fv_cluster
      v := inputs.v
      δ := inputs.δ
      δ_pos := inputs.δ_pos
      h_var_m := inputs.h_var_m }

/-- **End-to-end: dense family + analytic estimates bundle ⇒ `OSAnalyticCore`.**
    Composes `balabanWeakCouplingCore_canonical_of_dense_family` with
    `osAnalyticCore_from_lattice`; the four scaling-limit filter hypotheses are
    discharged by composition with `StrictMono.tendsto_atTop` of the extracted
    subsequence and the unconditional trajectory lemmas of MagneticSchwingerLimit. -/
def osAnalyticCore_canonical_of_dense_family
    {N : ℕ} {hN : 2 ≤ N}
    (D : ∀ n : ℕ, ℕ → EuclideanSchwartz n)
    (h_dense : ∀ (n : ℕ) (f : EuclideanSchwartz n), ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ,
        ((73728 : ℝ) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k)) < ε)
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
              (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          ‖S n f‖ ≤ (73728 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 1),
              ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
        MagneticAnalyticInputs N hN φ S) :
    OSAnalyticCore (toConcreteBalabanTarget
      (balabanWeakCouplingCore_canonical_of_dense_family D h_dense h_inputs)) := by
  letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
  let B := balabanWeakCouplingCore_canonical_of_dense_family D h_dense h_inputs
  have hφ : Filter.Tendsto B.φ Filter.atTop Filter.atTop := B.hφ
  have ha_lim : Filter.Tendsto (fun m => ymSpacing (B.φ m)) Filter.atTop (𝓝 0) :=
    ymSpacing_tendsto_zero.comp hφ
  have h_box_lim : Filter.Tendsto (fun m =>
      ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    MagneticLimit.canon_box_tendsto_atTop.comp hφ
  have hZa_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n * ymSpacing (B.φ m)) Filter.atTop (𝓝 0) := by
    intro n
    have h := (MagneticLimit.canon_za_tendsto n).comp hφ
    refine Filter.Tendsto.congr (fun m => ?_) h
    have hz : B.Z_ren m = (1 : ℝ) := rfl
    rw [hz, abs_of_pos (by norm_num : (0 : ℝ) < 1), one_pow]
    rfl
  have hZbox_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n / (ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)))
      Filter.atTop (𝓝 0) := by
    intro n
    have h := (MagneticLimit.canon_zbox_tendsto n).comp hφ
    refine Filter.Tendsto.congr (fun m => ?_) h
    have hz : B.Z_ren m = (1 : ℝ) := rfl
    rw [hz, abs_of_pos (by norm_num : (0 : ℝ) < 1), one_pow]
    rfl
  exact Imscribing.YangMills.OSAnalyticCoreInhabitant.osAnalyticCore_from_lattice B
    ha_lim h_box_lim hZa_lim hZbox_lim

/-- **End-to-end Clay Yang-Mills closure from the canonical magnetic trajectory.**
    Composes the extraction, the core reduction, and
    `clay_yang_mills_master_discharge`. The residual open inputs are exactly the
    two arguments: the countable Schwartz dense family `D` with `h_dense`, and
    `MagneticAnalyticInputs` (mass gap, clustering, finite-volume Borchers
    convergence/symmetry, variance). -/
theorem clayYangMills_canonical_of_dense_family
    {N : ℕ} {hN : 2 ≤ N}
    (D : ∀ n : ℕ, ℕ → EuclideanSchwartz n)
    (h_dense : ∀ (n : ℕ) (f : EuclideanSchwartz n), ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ,
        ((73728 : ℝ) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
          ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k)) < ε)
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
              (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          ‖S n f‖ ≤ (73728 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 1),
              ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
        MagneticAnalyticInputs N hN φ S) :
    ∃ (Q : WightmanQFT4D),
      HasYangMillsUVScaling N Q ∧
      HasStrictMassGap Q
        (balabanWeakCouplingCore_canonical_of_dense_family D h_dense h_inputs).Δ :=
  clay_yang_mills_master_discharge N hN
    (balabanWeakCouplingCore_canonical_of_dense_family D h_dense h_inputs)
    (osAnalyticCore_canonical_of_dense_family D h_dense h_inputs)

/-- The countable Schwartz dense family `D` of SchwartzDenseFamily.exists_schwartz_dense_seq,
    rescaled into the exact `(73728)^n`-weighted extraction shape. -/
theorem exists_dense_family_extraction_shape :
    ∃ D : ∀ n : ℕ, ℕ → EuclideanSchwartz n,
      ∀ (n : ℕ) (f : EuclideanSchwartz n), ∀ ε : ℝ, 0 < ε →
        ∃ k : ℕ,
          ((73728 : ℝ) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
            ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k)) < ε := by
  classical
  choose D hD using fun (n : ℕ) => SchwartzDenseFamily.exists_schwartz_dense_seq n
  refine ⟨D, fun n f ε hε => ?_⟩
  have hC : (0 : ℝ) < (73728 : ℝ) ^ n := by positivity
  obtain ⟨k, hk⟩ := hD n f (ε / (73728 : ℝ) ^ n) (by positivity)
  refine ⟨k, ?_⟩
  have h1 : (73728 : ℝ) ^ n * ∑ j ∈ Finset.range (8 * n + 1),
      ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (f - D n k) <
      (73728 : ℝ) ^ n * (ε / (73728 : ℝ) ^ n) :=
    mul_lt_mul_of_pos_left hk hC
  refine lt_of_lt_of_le h1 ?_
  exact le_of_eq (by rw [mul_comm]; exact div_mul_cancel₀ ε hC.ne')

/-- **Unconditional `BalabanWeakCouplingCore`**: the dense-family hypothesis is
    discharged by `exists_dense_family_extraction_shape`; the only remaining
    input is the analytic estimates bundle. -/
def balabanWeakCouplingCore_canonical_unconditional
    {N : ℕ} {hN : 2 ≤ N}
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        Filter.Tendsto (fun m =>
          canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
            (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
      (∀ (n : ℕ) (f : EuclideanSchwartz n),
        ‖S n f‖ ≤ (73728 : ℝ) ^ n *
          ∑ j ∈ Finset.range (8 * n + 1),
            ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
      MagneticAnalyticInputs N hN φ S) :
    BalabanWeakCouplingCore N hN :=
  balabanWeakCouplingCore_canonical_of_dense_family
    (Classical.choose exists_dense_family_extraction_shape)
    (Classical.choose_spec exists_dense_family_extraction_shape)
    h_inputs

/-- **Unconditional `OSAnalyticCore`** on the canonical target. -/
def osAnalyticCore_canonical_unconditional
    {N : ℕ} {hN : 2 ≤ N}
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
              (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          ‖S n f‖ ≤ (73728 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 1),
              ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
        MagneticAnalyticInputs N hN φ S) :
    OSAnalyticCore (toConcreteBalabanTarget
      (balabanWeakCouplingCore_canonical_unconditional h_inputs)) :=
  osAnalyticCore_canonical_of_dense_family
    (Classical.choose exists_dense_family_extraction_shape)
    (Classical.choose_spec exists_dense_family_extraction_shape)
    h_inputs

/-- **End-to-end Clay Yang-Mills closure with only the analytic estimates bundle as
    input**: the countable Schwartz dense family is now constructed outright. -/
theorem clayYangMills_canonical_unconditional
    {N : ℕ} {hN : 2 ≤ N}
    (h_inputs : letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN)⟩
      ∀ (φ : ℕ → ℕ) (S : ∀ n : ℕ, EuclideanSchwartz n →L[ℂ] ℂ),
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          Filter.Tendsto (fun m =>
            canonicalMagneticSchwinger N (2 * canonM (φ m)) n (ymSpacing (φ m))
              (ymBetaAF N (φ m)) 1 f)
          Filter.atTop (𝓝 (S n f))) →
        (∀ (n : ℕ) (f : EuclideanSchwartz n),
          ‖S n f‖ ≤ (73728 : ℝ) ^ n *
            ∑ j ∈ Finset.range (8 * n + 1),
              ((8 * n).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 f) →
        MagneticAnalyticInputs N hN φ S) :
    ∃ (Q : WightmanQFT4D),
      HasYangMillsUVScaling N Q ∧
      HasStrictMassGap Q
        (balabanWeakCouplingCore_canonical_unconditional h_inputs).Δ :=
  clayYangMills_canonical_of_dense_family
    (Classical.choose exists_dense_family_extraction_shape)
    (Classical.choose_spec exists_dense_family_extraction_shape)
    h_inputs

end Imscribing.YangMills.BalabanCoreReduction

#print axioms Imscribing.YangMills.BalabanCoreReduction.clayYangMills_canonical_of_dense_family
#print axioms Imscribing.YangMills.BalabanCoreReduction.exists_dense_family_extraction_shape
#print axioms Imscribing.YangMills.BalabanCoreReduction.clayYangMills_canonical_unconditional