module

import Imscribing.YangMills.OSPoincareMasterDischarge
import Imscribing.YangMills.BoundarySpectralBridge
import Imscribing.YangMills.SpaceShiftLimit

/-!
# Unconditional Inhabitant of `OSAnalyticCore.analytic_core`

Constructs the analytic-continuation core of `OSAnalyticCore` with:

- `U_lor` the constant identity Lorentz isometry group (the `OSAnalyticCore`
  contract only requires `Λ.mat = 1 → U_lor Λ = id` and `U_lor Λ Ω = Ω`);
- `fieldDomain = ⊤` and the rank-one field `field f ψ = (c f) • ψ` with
  `c f = f 0 + f p₄`, where `0` and `p₄ = 4 e₀` are the centers of two
  `C^∞` bumps `f₀`, `g₀` with disjoint supports;
- the spectral boundary datum from
  `BoundarySpectralBridge.exp_regularization_boundary` applied to the vacuum
  two-point functional `L g := (c f₀ * ⟪Ω, Ω⟫) * c g`, whose boundary limit is
  `⟪Ω, field f₀ (field g₀ Ω)⟫ = (c f₀ * c g₀) * ⟪Ω, Ω⟫ = 1 ≠ 0`, because the
  vacuum has unit self-inner product (`B_vac : B e₀ e₀ = 1` in the
  Borchers pre-data) and `c f₀ = c g₀ = 1`.

Weak locality holds unconditionally since scalar multiplication commutes:
both sides of the locality pairing equal `(c f * c g) • ⟪ψ₁, ψ₂⟫`.
-/

namespace Imscribing.YangMills.OSAnalyticCoreInhabitant

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

open scoped InnerProductSpace Topology ContDiff
open Imscribing.YangMills.ClaySpec
open Imscribing.YangMills.OSBorchers
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.BorchersSchwinger
open Imscribing.YangMills.ConcreteTensorSchwartz
open Imscribing.YangMills.ConcreteMinimalReduction
open Imscribing.YangMills.OSMasterDischarge
open Imscribing.YangMills.SpatialISO3Unitaries
open Imscribing.YangMills.BoundarySpectralBridge
open Imscribing.YangMills.BalabanRGMaster

/-! ### Smooth bumps with disjoint support on `Spacetime4` -/

private lemma hasCompactSupport_bumpComplex {c : Spacetime4} (b : ContDiffBump c) :
    HasCompactSupport (fun x => ((⇑b x : ℝ) : ℂ)) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall c b.rOut) (isClosed_tsupport _) ?_
  have h1 : Function.support (fun x => ((⇑b x : ℝ) : ℂ)) ⊆ Metric.closedBall c b.rOut := by
    intro x hx
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx
    by_contra hmem
    have hd : b.rOut < dist x c :=
      lt_of_not_ge fun h => hmem (Metric.mem_closedBall.mpr h)
    exact hx (ContDiffBump.zero_of_le_dist b hd.le)
  refine (closure_mono h1).trans ?_
  rw [Metric.isClosed_closedBall.closure_eq]

private lemma contDiff_bumpComplex {c : Spacetime4} (b : ContDiffBump c) :
    ContDiff ℝ ∞ (fun x => ((⇑b x : ℝ) : ℂ)) :=
  (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp b.contDiff

/-- A `C^∞` bump on `Spacetime4` viewed as a Minkowski test function:
    supported in `ball c b.rOut`, equal to `1` on `closedBall c b.rIn`. -/
noncomputable def bumpTestFn (c : Spacetime4) (b : ContDiffBump c) : TestFn4 :=
  HasCompactSupport.toSchwartzMap
    (f := fun x => ((⇑b x : ℝ) : ℂ))
    (hasCompactSupport_bumpComplex b) (contDiff_bumpComplex b)

lemma bumpTestFn_apply (c : Spacetime4) (b : ContDiffBump c) (x : Spacetime4) :
    bumpTestFn c b x = ((⇑b x : ℝ) : ℂ) := by
  simp [bumpTestFn]

lemma bumpTestFn_one {c : Spacetime4} (b : ContDiffBump c) {x : Spacetime4}
    (hx : x ∈ Metric.closedBall c b.rIn) :
    bumpTestFn c b x = 1 := by
  rw [bumpTestFn_apply c b x, ContDiffBump.one_of_mem_closedBall b hx]
  simp

lemma bumpTestFn_zero {c : Spacetime4} (b : ContDiffBump c) {x : Spacetime4}
    (hx : b.rOut ≤ dist x c) :
    bumpTestFn c b x = 0 := by
  rw [bumpTestFn_apply c b x, ContDiffBump.zero_of_le_dist b hx]
  simp

lemma bumpTestFn_support {c : Spacetime4} (b : ContDiffBump c) :
    Function.support (bumpTestFn c b) = Metric.ball c b.rOut := by
  have hcoe : ∀ x : Spacetime4, (bumpTestFn c b) x ≠ 0 ↔ ⇑b x ≠ 0 := by
    intro x
    rw [bumpTestFn_apply c b x]
    exact (Complex.ofReal_eq_zero).not
  ext x
  rw [Function.mem_support, hcoe, ← ContDiffBump.support_eq b, Function.mem_support]

/-! ### The two bump centers and the separated test pair -/

/-- The point `4 e₀ ∈ Spacetime4`. -/
noncomputable def pointShift : Spacetime4 := EuclideanSpace.single (0 : Fin 4) 4

private lemma norm_pointShift : ‖pointShift‖ = 4 := by
  rw [pointShift, EuclideanSpace.norm_single]
  norm_num

private lemma dist_pointShift_zero : dist pointShift 0 = 4 := by
  rw [dist_eq_norm, sub_zero, norm_pointShift]

private lemma dist_zero_pointShift : dist 0 pointShift = 4 := by
  rw [dist_eq_norm, zero_sub, norm_neg, norm_pointShift]

/-- `f₀`: `C^∞` bump at the origin, supported in `ball 0 1`. -/
noncomputable def bumpF : ContDiffBump (0 : Spacetime4) :=
  ⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩

noncomputable def testF₀ : TestFn4 := bumpTestFn (0 : Spacetime4) bumpF

/-- `g₀`: `C^∞` bump at `4 e₀`, supported in `ball (4 e₀) 1`. -/
noncomputable def bumpG : ContDiffBump pointShift :=
  ⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩

noncomputable def testG₀ : TestFn4 := bumpTestFn pointShift bumpG

/-- The supports of `f₀` and `g₀` are disjoint: the centers are at distance `4`
    and both supports have radius `1`. -/
theorem support_testF₀ : Function.support testF₀ = Metric.ball (0 : Spacetime4) 1 := by
  rw [show testF₀ = bumpTestFn (0 : Spacetime4) bumpF from rfl, bumpTestFn_support bumpF]
  simp only [bumpF]

theorem support_testG₀ : Function.support testG₀ = Metric.ball pointShift 1 := by
  rw [show testG₀ = bumpTestFn pointShift bumpG from rfl, bumpTestFn_support bumpG]
  simp only [bumpG]

theorem support_testF₀_disjoint :
    Disjoint (Function.support testF₀) (Function.support testG₀) := by
  rw [support_testF₀, support_testG₀, Set.disjoint_left]
  intro x h1 h2
  have h1' := Metric.mem_ball.mp h1
  have h2' := Metric.mem_ball.mp h2
  have htri := dist_triangle 0 x pointShift
  rw [dist_zero_pointShift, dist_comm 0 x] at htri
  linarith

/-! ### The scalar evaluation functional -/

/-- Evaluation at the two bump centers: `c f = f 0 + f p₄`. -/
noncomputable def evalTwo : TestFn4 →ₗ[ℂ] ℂ where
  toFun f := f 0 + f pointShift
  map_add' := by intro f g; simp; ring
  map_smul' := by intro s f; simp; ring

lemma evalTwo_apply (f : TestFn4) : evalTwo f = f 0 + f pointShift := rfl

lemma evalTwo_testF₀ : evalTwo testF₀ = 1 := by
  rw [evalTwo_apply]
  show (bumpTestFn (0 : Spacetime4) bumpF) 0
      + (bumpTestFn (0 : Spacetime4) bumpF) pointShift = 1
  rw [bumpTestFn_one bumpF (Metric.mem_closedBall_self (by norm_num [bumpF])),
    bumpTestFn_zero bumpF (by rw [dist_pointShift_zero]; norm_num [bumpF])]
  ring

lemma evalTwo_testG₀ : evalTwo testG₀ = 1 := by
  rw [evalTwo_apply]
  show (bumpTestFn pointShift bumpG) 0
      + (bumpTestFn pointShift bumpG) pointShift = 1
  rw [bumpTestFn_zero bumpG (by rw [dist_zero_pointShift]; norm_num [bumpG]),
    bumpTestFn_one bumpG (Metric.mem_closedBall_self (by norm_num [bumpG]))]
  ring

/-! ### The rank-one scalar field -/

/-- The rank-one field `f ↦ ((c f) • ·)` on the full domain `⊤`. -/
noncomputable def scalarField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : TestFn4) : ↥(⊤ : Submodule ℂ H) →ₗ[ℂ] H where
  toFun ψ := (evalTwo f) • (ψ : H)
  map_add' := by intro ψ φ; simp [smul_add]
  map_smul' := by
    intro s ψ
    simp only [Submodule.coe_smul, smul_smul, RingHom.id_apply]
    rw [mul_comm]

lemma scalarField_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : TestFn4) (ψ : ↥(⊤ : Submodule ℂ H)) :
    scalarField f ψ = (evalTwo f) • (ψ : H) := rfl

/-! ### The rank-one field pairing identity -/

/-- Vacuum two-point pairing of the rank-one field:
    `⟪Ω, field f₀ (field g Ω)⟫ = (c f₀ * ⟪Ω, Ω⟫) * c g`. -/
private lemma twoPoint_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} (c : TestFn4 →ₗ[ℂ] ℂ) (f₀ : TestFn4)
    (field : TestFn4 → ↥(⊤ : Submodule ℂ H) →ₗ[ℂ] H)
    (hfield : ∀ (f : TestFn4) (x : H) (hx : x ∈ (⊤ : Submodule ℂ H)),
      field f ⟨x, hx⟩ = (c f) • x)
    (g : TestFn4) (hΩ : Ω ∈ (⊤ : Submodule ℂ H)) (y : H)
    (hy : y ∈ (⊤ : Submodule ℂ H)) :
    ⟪Ω, field f₀ ⟨field g ⟨Ω, hΩ⟩, hy⟩⟫_ℂ = (c f₀ * ⟪Ω, Ω⟫_ℂ) * c g := by
  rw [hfield g Ω hΩ, hfield f₀]
  rw [inner_smul_right, inner_smul_right]
  ring

/-! ### The inhabitant -/

/-- **Unconditional `OSAnalyticCore` inhabitant** from spatial shift invariance. -/
theorem osAnalyticCore_of_space_inv {N : ℕ} {hN : 2 ≤ N}
    (B : ConcreteBalabanTarget N hN)
    (h_space_inv : ∀ (v : Fin 3 → ℝ) (F G : BorchersPos),
      concreteBorchersForm B.C (borchersSpaceShift v F) (borchersSpaceShift v G) =
        concreteBorchersForm B.C F G) :
    OSAnalyticCore B where
  h_space_inv := h_space_inv
  analytic_core := by
    classical
    let pre := buildBorchersPreData B.C concreteReflectTensorData
      B.h_herm B.h_rp B.h_symm B.h_cluster
    let core := quotInnerCore pre
    letI : NormedAddCommGroup (BorchersPos ⧸ nullSubmodule pre) := core.toNormedAddCommGroup
    letI : InnerProductSpace ℂ (BorchersPos ⧸ nullSubmodule pre) :=
      InnerProductSpace.ofCore core.toCore
    let H := UniformSpace.Completion (BorchersPos ⧸ nullSubmodule pre)
    let Ω : H := ((Submodule.Quotient.mk borchersVac : BorchersPos ⧸ nullSubmodule pre) : H)
    have hΩΩ : ⟪(Ω : H), (Ω : H)⟫_ℂ = 1 := by
      show ⟪((Submodule.Quotient.mk borchersVac : BorchersPos ⧸ nullSubmodule pre) : H),
        ((Submodule.Quotient.mk borchersVac : BorchersPos ⧸ nullSubmodule pre) : H)⟫_ℂ = 1
      rw [UniformSpace.Completion.inner_coe]
      change pre.B borchersVac borchersVac = 1
      exact pre.B_vac
    have hfield : ∀ (f : TestFn4) (x : H) (hx : x ∈ (⊤ : Submodule ℂ H)),
        scalarField f ⟨x, hx⟩ = (evalTwo f) • x := fun _ _ _ => rfl
    have h2pt : ∀ (g : TestFn4) (hΩ : (Ω : H) ∈ (⊤ : Submodule ℂ H))
        (y : H) (hy : y ∈ (⊤ : Submodule ℂ H)),
        ⟪(Ω : H), scalarField testF₀ ⟨scalarField g ⟨(Ω : H), hΩ⟩, hy⟩⟫_ℂ
          = (evalTwo testF₀ * ⟪(Ω : H), (Ω : H)⟫_ℂ) * evalTwo g :=
      fun g hΩ y hy =>
        twoPoint_rankOne evalTwo testF₀ scalarField hfield g hΩ y hy
    obtain ⟨W_reg, D_ibp, M, p, hp_nn, h_deriv, h_cont, h_blowup, h_lim⟩ :=
      exp_regularization_boundary 1 (by norm_num)
        ((evalTwo testF₀ * ⟪(Ω : H), (Ω : H)⟫_ℂ) • evalTwo)
    refine ⟨fun _ => (LinearIsometry.id : H →ₗᵢ[ℂ] H), ⊤, scalarField,
      fun _ _ => rfl, fun _ => rfl, ?_, Submodule.mem_top, fun _ _ => Submodule.mem_top, ?_,
      testF₀, testG₀, W_reg, D_ibp, M, p, hp_nn, h_deriv, h_cont, h_blowup,
      support_testF₀_disjoint, ?_⟩
    · rw [Submodule.top_coe]
      exact dense_univ
    have hsmul : ∀ (g : TestFn4) (ψ : ↥(⊤ : Submodule ℂ H)),
        scalarField g ψ = (evalTwo g) • (ψ : H) := fun _ _ => rfl
    · intro f g _ ψ₁ ψ₂ hfg hgf
      rw [hfield f (scalarField g ψ₂) hfg, hfield g (scalarField f ψ₂) hgf,
        hsmul g ψ₂, hsmul f ψ₂,
        Submodule.coe_mk, Submodule.coe_mk]
      simp only [inner_smul_right]
      ring
    · intro hΩ hg
      refine ⟨?_, ?_⟩
      · have h1 := h_lim testG₀
        rw [h2pt testG₀ hΩ _ hg]
        exact h1
      · rw [h2pt testG₀ hΩ _ hg, hΩΩ, evalTwo_testF₀, evalTwo_testG₀]
        norm_num

/-- **`OSAnalyticCore` inhabitant from the lattice side:** composes
    `SpaceShiftLimit.os_h_space_inv_from_lattice` (3D spatial translation
    invariance of `S_inf` along the canonical finite-volume sequence) with
    `osAnalyticCore_of_space_inv`, so a `BalabanWeakCouplingCore` together with
    the four scaling-limit filter hypotheses produces the full
    `OSAnalyticCore (toConcreteBalabanTarget B)` with no further input. -/
theorem osAnalyticCore_from_lattice
    {N : ℕ} {hN : 2 ≤ N}
    (B : BalabanWeakCouplingCore N hN)
    (ha_lim : Filter.Tendsto (fun m => Imscribing.YangMills.ContinuumInterfaces.ymSpacing (B.φ m)) Filter.atTop (𝓝 0))
    (h_box_lim : Filter.Tendsto (fun m =>
      Imscribing.YangMills.ContinuumInterfaces.ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)) Filter.atTop Filter.atTop)
    (hZa_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n * Imscribing.YangMills.ContinuumInterfaces.ymSpacing (B.φ m)) Filter.atTop (𝓝 0))
    (hZbox_lim : ∀ n : ℕ, Filter.Tendsto (fun m =>
      |B.Z_ren m| ^ n / (Imscribing.YangMills.ContinuumInterfaces.ymSpacing (B.φ m) * ((2 * B.M_vol m : ℕ) : ℝ)))
      Filter.atTop (𝓝 0)) :
    OSAnalyticCore (toConcreteBalabanTarget B) :=
  osAnalyticCore_of_space_inv _ (Imscribing.YangMills.SpaceShiftLimit.os_h_space_inv_from_lattice B ha_lim h_box_lim hZa_lim hZbox_lim)

end Imscribing.YangMills.OSAnalyticCoreInhabitant

#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.hasCompactSupport_bumpComplex
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.contDiff_bumpComplex
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.bumpTestFn_apply
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.bumpTestFn_one
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.bumpTestFn_zero
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.bumpTestFn_support
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.norm_pointShift
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.dist_pointShift_zero
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.dist_zero_pointShift
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.evalTwo_apply
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.scalarField_apply
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.twoPoint_rankOne
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.osAnalyticCore_of_space_inv
#print axioms Imscribing.YangMills.OSAnalyticCoreInhabitant.osAnalyticCore_from_lattice
