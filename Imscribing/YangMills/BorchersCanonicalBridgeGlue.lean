module

import all Imscribing.YangMills.CanonicalFiniteVolumeBorchers4D
import all Imscribing.YangMills.CanonicalWilsonHaar4D
import all Imscribing.YangMills.BorchersCanonicalBridgePrep
import Mathlib.Topology.Metrizable.Basic

/-!
# Canonical Borchers bridge: the glued-configuration integral identity

Part 4 of the bridge: the double half-variable Haar integral of
`Φ₁ p.1 * Φ₂ q.1 * K (glueConfig p q)` equals the triple block integral over the
positive, Q, and cut blocks in the pointwise normal form `glueNF3`.
-/

noncomputable section

namespace Imscribing.YangMills.BorchersCanonicalBridge

open scoped Topology
open Filter MeasureTheory
open Imscribing.YangMills.ClaySpec
open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonMeasure4D
open Imscribing.YangMills.LatticeRP4D
open Imscribing.YangMills.LatticeOSRP4D
open Imscribing.YangMills.LatticeSchwingerRP4D
open Imscribing.YangMills.CenteredTranslation4D
open Imscribing.YangMills.CanonicalHaar4D
open Imscribing.YangMills.CanonicalHalfRP4D
open Imscribing.YangMills.CanonicalLatticeBorchers
open Imscribing.YangMills.CanonicalFVBorchers4D
open Imscribing.YangMills.BorchersReconstruction
open Imscribing.YangMills.ConcreteTensorSchwartz
open Imscribing.YangMills.ConcreteSchwartzShiftAndReflect
open Imscribing.YangMills.ConcreteReflectOps
open Imscribing.YangMills.ConcreteMinimalReduction


section Part4Glue

open Imscribing.YangMills.LatticeCutSplit4D
open scoped Classical

variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### Part 4: the glued-configuration integral identity -/

private lemma pos_not_neg {x : Lat4 (2 * M)} {μ : Fin 4}
    (h : IsPosLink M x μ) (hn : IsNegLink M x μ) : False :=
  lt_irrefl ((x 0).val) (lt_of_lt_of_le h.1 hn.1)

private lemma pos_not_mid {x : Lat4 (2 * M)} {μ : Fin 4}
    (h : IsPosLink M x μ) (hm : IsCutLinkMid M x μ) : False := h.2 hm.1 hm.2

private lemma pos_not_top {x : Lat4 (2 * M)} {μ : Fin 4}
    (h : IsPosLink M x μ) (ht : IsCutLinkTop M x μ) : False := by
  have hM : 0 < M := NeZero.pos M
  have : (2 * M - 1 : ℕ) < M := ht.2 ▸ h.1
  omega

private lemma mid_not_top {x : Lat4 (2 * M)} {μ : Fin 4}
    (hm : IsCutLinkMid M x μ) (ht : IsCutLinkTop M x μ) : False := by
  have hM : 0 < M := NeZero.pos M
  have : (M - 1 : ℕ) = 2 * M - 1 := hm.2 ▸ ht.2
  omega

private lemma mid_not_neg {x : Lat4 (2 * M)} {μ : Fin 4}
    (hm : IsCutLinkMid M x μ) (hn : IsNegLink M x μ) : False := by
  have hM : 0 < M := NeZero.pos M
  have : M ≤ M - 1 := by rw [← hm.2]; exact hn.1
  omega

private lemma top_not_neg {x : Lat4 (2 * M)} {μ : Fin 4}
    (ht : IsCutLinkTop M x μ) (hn : IsNegLink M x μ) : False := hn.2 ht.1 ht.2

private lemma sector_cases (x : Lat4 (2 * M)) (μ : Fin 4) :
    IsPosLink M x μ ∨ IsCutLinkMid M x μ ∨ IsCutLinkTop M x μ ∨ IsNegLink M x μ := by
  have hv : (x 0).val < 2 * M := ZMod.val_lt _
  have hM : 0 < M := NeZero.pos M
  rcases Nat.lt_or_ge (x 0).val M with hlt | hge
  · by_cases hμ : μ = 0
    · by_cases hvm : (x 0).val = M - 1
      · exact Or.inr (Or.inl ⟨hμ, hvm⟩)
      · exact Or.inl ⟨hlt, fun _ => hvm⟩
    · exact Or.inl ⟨hlt, fun hμ0 => absurd hμ0 hμ⟩
  · by_cases hμ : μ = 0
    · by_cases hvt : (x 0).val = 2 * M - 1
      · exact Or.inr (Or.inr (Or.inl ⟨hμ, hvt⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hge, fun _ => hvt⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hge, fun hμ0 => absurd hμ0 hμ⟩))

private lemma not3_isNeg {x : Lat4 (2 * M)} {μ : Fin 4}
    (h1 : ¬ IsPosLink M x μ) (h2 : ¬ IsCutLinkMid M x μ) (h3 : ¬ IsCutLinkTop M x μ) :
    IsNegLink M x μ := by
  rcases sector_cases x μ with h | h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · exact h

private lemma mid_step (a b : GaugeGroup N) : a⁻¹ * (a * b) = b := inv_mul_cancel_left a b

private lemma top_step (a b : GaugeGroup N) : (a * b)⁻¹ * a = b⁻¹ := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- Flattening of a link configuration to a function on `Lat4 (2*M) × Fin 4`. -/
private def uncurryLink (u : Lat4 (2 * M) × Fin 4 → GaugeGroup N) : LinkConfig N (2 * M) :=
  fun x μ => u (x, μ)

private lemma uncurryLink_inj : Function.Injective (uncurryLink (N := N) (M := M)) := by
  intro u v huv
  funext c
  have h := congrFun (congrFun huv c.1) c.2
  simpa only [uncurryLink] using h

/-- Pointwise dir-0 inversion on a flattened configuration. -/
private def coordInv (u : Lat4 (2 * M) × Fin 4 → GaugeGroup N) :
    Lat4 (2 * M) × Fin 4 → GaugeGroup N :=
  fun c => if c.2 = 0 then (u c)⁻¹ else u c

private lemma coordInv_apply_0 (u : Lat4 (2 * M) × Fin 4 → GaugeGroup N) (x : Lat4 (2 * M)) :
    coordInv u (x, 0) = (u (x, 0))⁻¹ := by
  simp [coordInv]

private lemma coordInv_apply_spat (u : Lat4 (2 * M) × Fin 4 → GaugeGroup N) (x : Lat4 (2 * M))
    {μ : Fin 4} (hμ : μ ≠ 0) : coordInv u (x, μ) = u (x, μ) := by simp [coordInv, hμ]

/-- Per-site cut adjustment: identity on the mid slice, inversion elsewhere. -/
private def cutAdj (w : Lat4 (2 * M) → GaugeGroup N) : Lat4 (2 * M) → GaugeGroup N :=
  fun x => if (x 0).val = M - 1 then w x else (w x)⁻¹

private lemma cutAdj_mid (w : Lat4 (2 * M) → GaugeGroup N) (x : Lat4 (2 * M))
    (hx : (x 0).val = M - 1) : cutAdj w x = w x := by simp [cutAdj, hx]

private lemma cutAdj_top (w : Lat4 (2 * M) → GaugeGroup N) (x : Lat4 (2 * M))
    (hx : (x 0).val = 2 * M - 1) :
    (cutAdj w x)⁻¹ = w x := by
  have hM : 0 < M := NeZero.pos M
  have hx' : ¬ ((x 0).val = M - 1) := by omega
  simp only [cutAdj, if_neg hx', inv_inv]

/-- The glued configuration after the aux shear `w₂ ↦ w₁ ⋆ w₂`, in pointwise normal form. -/
private noncomputable def glueNF1 (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₂ : Lat4 (2 * M) → GaugeGroup N) : LinkConfig N (2 * M) :=
  fun x μ =>
    if IsPosLink M x μ then u₁ (x, μ)
    else if IsCutLinkMid M x μ then w₂ x
    else if IsCutLinkTop M x μ then (w₂ x)⁻¹
    else linkReflect (uncurryLink u₂) x μ

private lemma glueConfig_shear_eq (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₁ w₂ : Lat4 (2 * M) → GaugeGroup N) (x : Lat4 (2 * M)) (μ : Fin 4) :
    glueConfig (uncurryLink u₁, w₁) (uncurryLink u₂, fun y => w₁ y * w₂ y) x μ
      = glueNF1 u₁ u₂ w₂ x μ := by
  by_cases hpos : IsPosLink M x μ
  · simp only [glueConfig, glueNF1, hpos, if_true, if_false, uncurryLink]
  · by_cases hmid : IsCutLinkMid M x μ
    · simp only [glueConfig, glueNF1, hpos, if_false, hmid, if_true, if_false, uncurryLink,
        mid_step]
    · by_cases htop : IsCutLinkTop M x μ
      · simp only [glueConfig, glueNF1, hpos, if_false, hmid, if_false, htop, if_true,
          if_false, uncurryLink, top_step]
      · simp only [glueConfig, glueNF1, hpos, if_false, hmid, if_false, htop, if_false,
          uncurryLink]

/-- The glued configuration after the dir-0 inversion substitution, in pointwise normal form. -/
private noncomputable def glueNF2 (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₂ : Lat4 (2 * M) → GaugeGroup N) : LinkConfig N (2 * M) :=
  fun x μ =>
    if IsPosLink M x μ then u₁ (x, μ)
    else if IsCutLinkMid M x μ then w₂ x
    else if IsCutLinkTop M x μ then (w₂ x)⁻¹
    else if μ = 0 then u₂ (reflectSite (2 * M) x - stepDir (2 * M) 0, 0)
    else u₂ (reflectSite (2 * M) x, μ)

private lemma glueNF1_coordInv_eq (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₂ : Lat4 (2 * M) → GaugeGroup N) :
    glueNF1 u₁ (coordInv u₂) w₂ = glueNF2 u₁ u₂ w₂ := by
  funext x μ
  by_cases hpos : IsPosLink M x μ
  · simp only [glueNF1, glueNF2, hpos, if_true, if_false]
  · by_cases hmid : IsCutLinkMid M x μ
    · simp only [glueNF1, glueNF2, hpos, hmid, if_true, if_false]
    · by_cases htop : IsCutLinkTop M x μ
      · simp only [glueNF1, glueNF2, hpos, hmid, htop, if_true, if_false]
      · simp only [glueNF1, glueNF2, hpos, hmid, htop, if_true, if_false, linkReflect,
          uncurryLink]
        by_cases hμ : μ = 0
        · simp only [hμ, if_true, if_false, coordInv_apply_0, inv_inv]
        · simp only [hμ, if_true, if_false, coordInv_apply_spat _ _ hμ]

/-- The glued configuration after the cut-adjustment substitution, in pointwise normal form. -/
private noncomputable def glueNF3 (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₂ : Lat4 (2 * M) → GaugeGroup N) : LinkConfig N (2 * M) :=
  fun x μ =>
    if IsPosLink M x μ then u₁ (x, μ)
    else if IsCutLinkMid M x μ then w₂ x
    else if IsCutLinkTop M x μ then w₂ x
    else if μ = 0 then u₂ (reflectSite (2 * M) x - stepDir (2 * M) 0, 0)
    else u₂ (reflectSite (2 * M) x, μ)

private lemma glueNF2_cutAdj_eq (u₁ u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₂ : Lat4 (2 * M) → GaugeGroup N) :
    glueNF2 u₁ u₂ (cutAdj w₂) = glueNF3 u₁ u₂ w₂ := by
  funext x μ
  by_cases hpos : IsPosLink M x μ
  · simp only [glueNF2, glueNF3, hpos, if_true, if_false]
  · by_cases hmid : IsCutLinkMid M x μ
    · simp only [glueNF2, glueNF3, hpos, hmid, if_true, if_false, cutAdj_mid _ _ hmid.2]
    · by_cases htop : IsCutLinkTop M x μ
      · simp only [glueNF2, glueNF3, hpos, hmid, htop, if_true, if_false,
          cutAdj_top _ _ htop.2]
      · simp only [glueNF2, glueNF3, hpos, hmid, htop, if_true, if_false]

/-! ### Measure preservation of the substitution maps -/

private lemma mpSuHaar_inv (N : ℕ) :
    letI := borel (GaugeGroup N)
    MeasurePreserving (fun u : GaugeGroup N => u⁻¹) (suHaar N) (suHaar N) :=
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  ⟨continuous_inv.measurable, suHaar_map_inv_eq N⟩

private lemma mpSuHaar_mulLeft (N : ℕ) (a : GaugeGroup N) :
    letI := borel (GaugeGroup N)
    MeasurePreserving (fun u : GaugeGroup N => a * u) (suHaar N) (suHaar N) :=
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  ⟨(continuous_const.mul continuous_id).measurable, suHaar_map_mul_left_eq N a⟩

/-- Measure preservation of the dir-0 inversion on flattened configurations. -/
private lemma mp_coordInv :
    letI := borel (GaugeGroup N)
    MeasurePreserving (coordInv (N := N) (M := M))
      (Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
      (Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N) := by
  letI := borel (GaugeGroup N)
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  classical
  refine mp_pi_pointwise
    (T := fun (c : Lat4 (2 * M) × Fin 4) (b : GaugeGroup N) =>
      if c.2 = 0 then b⁻¹ else b) ?_
  intro c
  by_cases hμ : c.2 = 0
  · simpa only [hμ, if_true, if_false] using mpSuHaar_inv N
  · simpa only [hμ, if_true, if_false] using MeasurePreserving.id (suHaar N)

/-- Measure preservation of the cut adjustment on cut-aux configurations. -/
private lemma mp_cutAdj :
    letI := borel (GaugeGroup N)
    MeasurePreserving (cutAdj (N := N) (M := M))
      (Measure.pi fun _ : Lat4 (2 * M) => suHaar N)
      (Measure.pi fun _ : Lat4 (2 * M) => suHaar N) := by
  letI := borel (GaugeGroup N)
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  classical
  refine mp_pi_pointwise
    (T := fun (x : Lat4 (2 * M)) (b : GaugeGroup N) =>
      if (x 0).val = M - 1 then b else b⁻¹) ?_
  intro x
  by_cases hx : (x 0).val = M - 1
  · simpa only [hx, if_true, if_false] using MeasurePreserving.id (suHaar N)
  · simpa only [hx, if_true, if_false] using mpSuHaar_inv N


/-! ### Part 4, stage B: block decomposition infrastructure -/

/-- Temporal value of the reflected-and-shifted site. -/
private lemma reflectSub_stepDir_val {M : ℕ} [NeZero M] (x : Lat4 (2 * M))
    (hx : (x 0).val < 2 * M - 1) :
    ((reflectSite (2 * M) x - stepDir (2 * M) 0) 0).val = 2 * M - 2 - (x 0).val := by
  have hM : 0 < M := NeZero.pos M
  simp only [reflectSite, stepDir, Pi.sub_apply, ↓reduceIte]
  have heq : -(x 0 + 1) - 1 = (((2 * M - 2 - (x 0).val : ℕ) : ZMod (2 * M))) := by
    have hsub : ((x 0).val + (2 * M - 2 - (x 0).val) + 2 : ℕ) = 2 * M := by omega
    have hz := congrArg (Nat.cast (R := ZMod (2 * M))) hsub
    rw [ZMod.natCast_self] at hz
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    linear_combination -hz
  rw [heq, ZMod.val_natCast_of_lt (by omega)]

/-- Q-block coordinates: the dir-0 images of temporal neg links and the spatial images of
    neg links, i.e. exactly the flat coordinates read by the reflected half. -/
private def IsQCoord (M : ℕ) (c : Lat4 (2 * M) × Fin 4) : Prop :=
  (c.2 = 0 ∧ (c.1 0).val ≤ M - 1) ∨ (c.2 ≠ 0 ∧ (c.1 0).val ≤ M)

private lemma isQCoord_e0 {M : ℕ} [NeZero M] {x : Lat4 (2 * M)} (hx : M ≤ (x 0).val)
    (hx2 : (x 0).val < 2 * M - 1) :
    IsQCoord M (reflectSite (2 * M) x - stepDir (2 * M) 0, 0) := by
  have hM : 0 < M := NeZero.pos M
  refine Or.inl ⟨rfl, ?_⟩
  rw [reflectSub_stepDir_val x hx2]
  omega

private lemma isQCoord_rho {M : ℕ} [NeZero M] {x : Lat4 (2 * M)} (hx : M ≤ (x 0).val)
    {μ : Fin 4} (hμ : μ ≠ 0) : IsQCoord M (reflectSite (2 * M) x, μ) := by
  have hM : 0 < M := NeZero.pos M
  refine Or.inr ⟨hμ, ?_⟩
  rw [reflectSite_val_time]
  omega

/-- The positive-link block of flat coordinates. -/
private abbrev PosBlock (N M : ℕ) :=
  {c : Lat4 (2 * M) × Fin 4 // IsPosLink M c.1 c.2}

/-- The Q-block of flat coordinates read by the reflected half. -/
private abbrev QBlock (N M : ℕ) := {c : Lat4 (2 * M) × Fin 4 // IsQCoord M c}

/-- The cut block: sites of the mid and top slices. -/
private abbrev CutBlock (N M : ℕ) :=
  {x : Lat4 (2 * M) // (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1}

private instance : Fintype (PosBlock N M) := by
  classical
  refine Fintype.subtype
    (Finset.univ.filter fun c : Lat4 (2 * M) × Fin 4 => IsPosLink M c.1 c.2) (fun c => ?_)
  simp [Finset.mem_filter]

private instance : Fintype (QBlock N M) := by
  classical
  refine Fintype.subtype (Finset.univ.filter fun c : Lat4 (2 * M) × Fin 4 => IsQCoord M c)
    (fun c => ?_)
  simp [Finset.mem_filter]

private instance : Fintype (CutBlock N M) := by
  classical
  refine Fintype.subtype (Finset.univ.filter fun x : Lat4 (2 * M) =>
      (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1) (fun x => ?_)
  simp [Finset.mem_filter]

/-- Extension of a positive-block configuration by `1` off the block. -/
private noncomputable def extP (a : PosBlock N M → GaugeGroup N) :
    Lat4 (2 * M) × Fin 4 → GaugeGroup N :=
  fun c => if hc : IsPosLink M c.1 c.2 then a ⟨c, hc⟩ else 1

/-- Extension of a Q-block configuration by `1` off the block. -/
private noncomputable def extQ (e : QBlock N M → GaugeGroup N) :
    Lat4 (2 * M) × Fin 4 → GaugeGroup N :=
  fun c => if hc : IsQCoord M c then e ⟨c, hc⟩ else 1

/-- Extension of a cut-block configuration by `1` off the cut slices. -/
private noncomputable def extCut (d : CutBlock N M → GaugeGroup N) :
    Lat4 (2 * M) → GaugeGroup N :=
  fun x => if hc : (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1 then d ⟨x, hc⟩ else 1

private lemma extP_apply (a : PosBlock N M → GaugeGroup N) (c : Lat4 (2 * M) × Fin 4)
    (hc : IsPosLink M c.1 c.2) : extP a c = a ⟨c, hc⟩ := by
  unfold extP; exact dif_pos hc

private lemma extP_apply_off (a : PosBlock N M → GaugeGroup N) (c : Lat4 (2 * M) × Fin 4)
    (hc : ¬ IsPosLink M c.1 c.2) : extP a c = 1 := by
  unfold extP; exact dif_neg hc

private lemma extQ_apply (e : QBlock N M → GaugeGroup N) (c : Lat4 (2 * M) × Fin 4)
    (hc : IsQCoord M c) : extQ e c = e ⟨c, hc⟩ := by
  unfold extQ; exact dif_pos hc

private lemma extQ_apply_off (e : QBlock N M → GaugeGroup N) (c : Lat4 (2 * M) × Fin 4)
    (hc : ¬ IsQCoord M c) : extQ e c = 1 := by
  unfold extQ; exact dif_neg hc

private lemma extCut_apply (d : CutBlock N M → GaugeGroup N) (x : Lat4 (2 * M))
    (hc : (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1) : extCut d x = d ⟨x, hc⟩ := by
  unfold extCut; exact dif_pos hc

private lemma extCut_apply_off (d : CutBlock N M → GaugeGroup N) (x : Lat4 (2 * M))
    (hc : ¬ ((x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1)) : extCut d x = 1 := by
  unfold extCut; exact dif_neg hc

private lemma extP_pull_agree (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (c : Lat4 (2 * M) × Fin 4) (hc : IsPosLink M c.1 c.2) :
    extP (fun d : PosBlock N M => u₁ d.1) c = u₁ c := by
  rw [extP_apply _ _ hc]

private lemma extQ_pull_agree (e : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (c : Lat4 (2 * M) × Fin 4) (hc : IsQCoord M c) :
    extQ (fun d : QBlock N M => e d.1) c = e c := by
  rw [extQ_apply _ _ hc]

private lemma extCut_pull_agree (w : Lat4 (2 * M) → GaugeGroup N) (x : Lat4 (2 * M))
    (hx : (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1) :
    extCut (fun c : CutBlock N M => w c.1) x = w x := by
  rcases hx with hx | hx
  · rw [extCut_apply (fun c : CutBlock N M => w c.1) x (Or.inl hx)]
  · rw [extCut_apply (fun c : CutBlock N M => w c.1) x (Or.inr hx)]

/-- Pos-sector congruence of the normal form: it reads `u₁` only at positive links. -/
private lemma glueNF3_congr_pos (u₁ u₁' : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (e : Lat4 (2 * M) × Fin 4 → GaugeGroup N) (w : Lat4 (2 * M) → GaugeGroup N)
    (h : ∀ c : Lat4 (2 * M) × Fin 4, IsPosLink M c.1 c.2 → u₁ c = u₁' c) :
    glueNF3 u₁ e w = glueNF3 u₁' e w := by
  funext x μ
  by_cases hpos : IsPosLink M x μ
  · simp only [glueNF3, hpos, if_true, if_false]
    exact h _ hpos
  · simp only [glueNF3, hpos, if_false]

/-- Q-sector congruence of the normal form: it reads `e` only at Q-block coordinates. -/
private lemma glueNF3_congr_q (u₁ e e' : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w : Lat4 (2 * M) → GaugeGroup N)
    (h : ∀ c : Lat4 (2 * M) × Fin 4, IsQCoord M c → e c = e' c) :
    glueNF3 u₁ e w = glueNF3 u₁ e' w := by
  funext x μ
  by_cases hpos : IsPosLink M x μ
  · simp only [glueNF3, hpos, if_true, if_false]
  · by_cases hmid : IsCutLinkMid M x μ
    · simp only [glueNF3, hpos, if_false, hmid, if_true, if_false]
    · by_cases htop : IsCutLinkTop M x μ
      · simp only [glueNF3, hpos, if_false, hmid, if_false, htop, if_true, if_false]
      · have hn : IsNegLink M x μ := not3_isNeg hpos hmid htop
        simp only [glueNF3, hpos, hmid, htop, if_true, if_false]
        by_cases hμ : μ = 0
        · have hv2 : (x 0).val < 2 * M - 1 := by
            have hvlt : (x 0).val < 2 * M := ZMod.val_lt _
            have hne := hn.2 hμ
            omega
          simp only [hμ, if_true, if_false]
          exact h _ (isQCoord_e0 hn.1 hv2)
        · simp only [hμ, if_true, if_false]
          exact h _ (isQCoord_rho hn.1 hμ)

/-- Cut-sector congruence of the normal form: it reads `w` only on the cut slices. -/
private lemma glueNF3_congr_cut (u₁ e : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w w' : Lat4 (2 * M) → GaugeGroup N)
    (h : ∀ x : Lat4 (2 * M), (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1 → w x = w' x) :
    glueNF3 u₁ e w = glueNF3 u₁ e w' := by
  funext x μ
  by_cases hpos : IsPosLink M x μ
  · simp only [glueNF3, hpos, if_true, if_false]
  · by_cases hmid : IsCutLinkMid M x μ
    · simp only [glueNF3, hpos, if_false, hmid, if_true, if_false]
      exact h x (Or.inl hmid.2)
    · by_cases htop : IsCutLinkTop M x μ
      · simp only [glueNF3, hpos, if_false, hmid, if_false, htop, if_true, if_false]
        exact h x (Or.inr htop.2)
      · simp only [glueNF3, hpos, if_false, hmid, if_false, htop, if_false]

/-- The `w`-argument of the normal form may be replaced by the extension of its pullback
    to the cut block. -/
private lemma glueNF3_extCut_rel (u₁ e : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w : Lat4 (2 * M) → GaugeGroup N) :
    glueNF3 u₁ e w = glueNF3 u₁ e (extCut (fun c : CutBlock N M => w c.1)) := by
  apply glueNF3_congr_cut
  intro x hx
  exact (extCut_pull_agree w x hx).symm

/-- Transport of integrals along measure-preserving maps. -/
private lemma integral_mp_transport {α β} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {f : α → β} (hmp : MeasurePreserving f μ ν) {g : β → ℂ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq]
  exact (MeasureTheory.integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm

private lemma measurable_of_bounded_aux {α} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {f : α → ℂ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)


/-! ### Part 4, stage B: transport lemmas -/

/-- Global Borel measurable structure on the gauge group. From this point on, statements may
bind concrete measures over gauge-group-valued functions without a preceding `letI`. -/
instance gaugeGroupMeasurableSpace (N : ℕ) :
    MeasurableSpace (GaugeGroup N) := borel (GaugeGroup N)

private lemma cutAuxHaarMeasure_isProbability (N M : ℕ) [NeZero M] :
    letI := borel (GaugeGroup N)
    IsProbabilityMeasure (cutAuxHaarMeasure N M) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (GaugeGroup N))) :=
    ⟨by simpa using Measure.haarMeasure_self⟩
  unfold cutAuxHaarMeasure
  infer_instance

private lemma measurable_glueConfig_flat (d₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
    (w₁ : Lat4 (2 * M) → GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measurable (fun w₂ : Lat4 (2 * M) → GaugeGroup N =>
      glueConfig (uncurryLink d₁, w₁) (uncurryLink d₂, w₂)) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueConfig, uncurryLink]
  split_ifs
  · exact measurable_const
  · exact (measurable_const.inv).mul (measurable_pi_apply y)
  · exact ((measurable_pi_apply y).inv).mul measurable_const
  · dsimp only [linkReflect]
    split_ifs
    · exact measurable_const.inv
    · exact measurable_const

private lemma measurable_extP :
    letI := borel (GaugeGroup N)
    Measurable (fun a : PosBlock N M → GaugeGroup N => extP a) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun c => ?_
  by_cases hc : IsPosLink M c.1 c.2
  · simp only [extP, dif_pos hc]
    exact measurable_pi_apply _
  · simp only [extP, dif_neg hc]
    exact measurable_const

private lemma measurable_extQ :
    letI := borel (GaugeGroup N)
    Measurable (fun e : QBlock N M → GaugeGroup N => extQ e) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun c => ?_
  by_cases hc : IsQCoord M c
  · simp only [extQ, dif_pos hc]
    exact measurable_pi_apply _
  · simp only [extQ, dif_neg hc]
    exact measurable_const

private lemma measurable_extCut :
    letI := borel (GaugeGroup N)
    Measurable (fun d : CutBlock N M → GaugeGroup N => extCut d) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases hx : (x 0).val = M - 1 ∨ (x 0).val = 2 * M - 1
  · simp only [extCut, dif_pos hx]
    exact measurable_pi_apply _
  · simp only [extCut, dif_neg hx]
    exact measurable_const

/-- Measurability of the flattening map. -/
private lemma measurable_uncurryLink :
    letI := borel (GaugeGroup N)
    Measurable (uncurryLink (N := N) (M := M)) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun μ => ?_
  dsimp only [uncurryLink]
  exact measurable_pi_apply (x, μ)

/-- Measurability of the OS link reflection evaluated at a fixed flat coordinate. -/
private lemma measurable_linkReflect_at (x : Lat4 (2 * M)) (μ : Fin 4) :
    letI := borel (GaugeGroup N)
    Measurable (fun U : LinkConfig N (2 * M) => linkReflect U x μ) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  dsimp only [linkReflect]
  split_ifs
  · exact (((measurable_pi_apply (X := fun _ : Fin 4 => GaugeGroup N) 0).comp
      (measurable_pi_apply (X := fun _ : Lat4 (2 * M) => Fin 4 → GaugeGroup N)
        (reflectSite (2 * M) x - stepDir (2 * M) 0)))).inv
  · exact (measurable_pi_apply (X := fun _ : Fin 4 => GaugeGroup N) μ).comp
      (measurable_pi_apply (X := fun _ : Lat4 (2 * M) => Fin 4 → GaugeGroup N)
        (reflectSite (2 * M) x))

/-- Joint measurability of the glued configuration over pairs of half-variables. -/
private lemma measurable_glueConfig_joint :
    letI := borel (GaugeGroup N)
    Measurable (fun r : HalfVar N M × HalfVar N M => glueConfig r.1 r.2) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueConfig]
  split_ifs
  · exact (measurable_pi_apply (X := fun _ : Fin 4 => GaugeGroup N) ν).comp
      ((measurable_pi_apply (X := fun _ : Lat4 (2 * M) => Fin 4 → GaugeGroup N) x).comp
        (measurable_fst.comp measurable_fst))
  · exact (((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).inv).mul
      ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))
  · exact (((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)).inv).mul
      ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  · exact (measurable_linkReflect_at x ν).comp (measurable_fst.comp measurable_snd)

/-- Measurability of the sheared normal form jointly in the flat and cut-aux variables. -/
private lemma measurable_glueNF1_joint (d₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measurable (fun p : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) × (Lat4 (2 * M) → GaugeGroup N) =>
      glueNF1 d₁ p.1 p.2) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueNF1]
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply x).comp measurable_snd
  · exact ((measurable_pi_apply x).comp measurable_snd).inv
  · exact (measurable_linkReflect_at x ν).comp
      (measurable_uncurryLink.comp measurable_fst)

/-- Measurability of the dir-0-inverted normal form in the cut-aux variable. -/
private lemma measurable_glueNF2_in_w (d₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measurable (fun w₂ : Lat4 (2 * M) → GaugeGroup N => glueNF2 d₁ d₂ w₂) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueNF2]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply x
  · exact (measurable_pi_apply x).inv
  · exact measurable_const
  · exact measurable_const

/-- Measurability of the cut-adjusted normal form in the cut-aux variable. -/
private lemma measurable_glueNF3_in_w (d₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measurable (fun w₂ : Lat4 (2 * M) → GaugeGroup N => glueNF3 d₁ d₂ w₂) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueNF3]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply x
  · exact measurable_pi_apply x
  · exact measurable_const
  · exact measurable_const

/-- Measurability of the cut-adjusted normal form jointly in the Q- and cut-block
variables, with the Q-block variable passed through `extQ` and the cut variable
through `extCut`. -/
private lemma measurable_glueNF3_ed (d₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) :
    letI := borel (GaugeGroup N)
    Measurable (fun p : (QBlock N M → GaugeGroup N) × (CutBlock N M → GaugeGroup N) =>
      glueNF3 d₁ (extQ p.1) (extCut p.2)) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueNF3]
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply x).comp (measurable_extCut.comp measurable_snd)
  · exact (measurable_pi_apply x).comp (measurable_extCut.comp measurable_snd)
  · dsimp only [extQ]
    split_ifs with hQ
    · exact (measurable_pi_apply (X := fun _ : QBlock N M => GaugeGroup N)
        ⟨(reflectSite (2 * M) x - stepDir (2 * M) 0, 0), hQ⟩).comp measurable_fst
    · exact measurable_const
  · dsimp only [extQ]
    split_ifs with hQ
    · exact (measurable_pi_apply (X := fun _ : QBlock N M => GaugeGroup N)
        ⟨(reflectSite (2 * M) x, ν), hQ⟩).comp measurable_fst
    · exact measurable_const

/-- Measurability of the fully extended cut-adjusted normal form in the triple of
block variables. -/
private lemma measurable_glueNF3_full :
    letI := borel (GaugeGroup N)
    Measurable (fun p : ((PosBlock N M → GaugeGroup N) × (QBlock N M → GaugeGroup N)) ×
      (CutBlock N M → GaugeGroup N) =>
      glueNF3 (extP p.1.1) (extQ p.1.2) (extCut p.2)) := by
  letI := borel (GaugeGroup N)
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun ν => ?_
  dsimp only [glueNF3]
  split_ifs with hpos
  · dsimp only [extP]
    simp only [dif_pos hpos]
    exact (measurable_pi_apply (X := fun _ : PosBlock N M => GaugeGroup N)
      ⟨(x, ν), hpos⟩).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply x).comp (measurable_extCut.comp measurable_snd)
  · exact (measurable_pi_apply x).comp (measurable_extCut.comp measurable_snd)
  · dsimp only [extQ]
    split_ifs with hQ
    · exact (measurable_pi_apply (X := fun _ : QBlock N M => GaugeGroup N)
        ⟨(reflectSite (2 * M) x - stepDir (2 * M) 0, 0), hQ⟩).comp
        (measurable_snd.comp measurable_fst)
    · exact measurable_const
  · dsimp only [extQ]
    split_ifs with hQ
    · exact (measurable_pi_apply (X := fun _ : QBlock N M => GaugeGroup N)
        ⟨(reflectSite (2 * M) x, ν), hQ⟩).comp
        (measurable_snd.comp measurable_fst)
    · exact measurable_const

/-- The integral over one factor of a product is measurable in the other variable. -/
private lemma measurable_integral_prod_right {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] {μ : Measure β} [SFinite μ]
    {F : α × β → ℂ} (hF : Measurable F) :
    Measurable (fun a : α => ∫ b, F (a, b) ∂μ) :=
  (StronglyMeasurable.integral_prod_right' hF.stronglyMeasurable).measurable

/-- Pointwise congruence of integrands passes to a single integral. -/
private lemma integral_congr_single {α : Type} [MeasurableSpace α] {μ : Measure α}
    {J₁ J₂ : α → ℂ} (h : ∀ x, J₁ x = J₂ x) : (∫ x, J₁ x ∂μ) = (∫ x, J₂ x ∂μ) :=
  congrArg (fun I : α → ℂ => ∫ x, I x ∂μ) (funext h)

/-- Pointwise congruence of integrands passes to a two-fold integral over paired
variables. -/
private lemma integral_congr_paired {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {J₁ J₂ : α × β → ℂ} (h : ∀ p, J₁ p = J₂ p) :
    (∫ x : α, ∫ y : β, J₁ (x, y) ∂ν ∂μ) = (∫ x : α, ∫ y : β, J₂ (x, y) ∂ν ∂μ) :=
  congrArg (fun I : α × β → ℂ => ∫ x : α, ∫ y : β, I (x, y) ∂ν ∂μ) (funext h)

/-- Pointwise congruence of curried integrands passes to a two-fold integral. -/
private lemma integral_congr_curried2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {J₁ J₂ : α → β → ℂ} (h : ∀ x y, J₁ x y = J₂ x y) :
    (∫ x : α, ∫ y : β, J₁ x y ∂ν ∂μ) = (∫ x : α, ∫ y : β, J₂ x y ∂ν ∂μ) :=
  congrArg (fun I : α → β → ℂ => ∫ x : α, ∫ y : β, I x y ∂ν ∂μ)
    (funext fun x => funext (h x))

/-- Pointwise congruence of curried integrands passes to a three-fold integral. -/
private lemma integral_congr_curried3 {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    {J₁ J₂ : α → β → γ → ℂ} (h : ∀ x y z, J₁ x y z = J₂ x y z) :
    (∫ x : α, ∫ y : β, ∫ z : γ, J₁ x y z ∂ρ ∂ν ∂μ)
      = (∫ x : α, ∫ y : β, ∫ z : γ, J₂ x y z ∂ρ ∂ν ∂μ) :=
  congrArg (fun I : α → β → γ → ℂ => ∫ x : α, ∫ y : β, ∫ z : γ, I x y z ∂ρ ∂ν ∂μ)
    (funext fun x => funext fun y => funext (h x y))

/-- Marginal reduction: replacing the integration variable by the extension of its
pullback along a measure-preserving coordinate collapse leaves the integral
invariant. -/
private lemma marginal_transport {ι κ α : Type} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSpace κ] {ν : Measure (ι → α)} [IsProbabilityMeasure ν]
    {μ : Measure (κ → α)} [IsProbabilityMeasure μ] (pull : (ι → α) → (κ → α))
    (hmp : MeasurePreserving pull ν μ) (ext : (κ → α) → (ι → α)) {H : (ι → α) → ℂ}
    (hrel : ∀ w : ι → α, H w = H (ext (pull w)))
    (hg : Measurable (fun y : κ → α => H (ext y))) :
    ∫ w : ι → α, H w ∂ν = ∫ y : κ → α, H (ext y) ∂μ := by
  have h1 : ∫ w : ι → α, H w ∂ν = ∫ w : ι → α, H (ext (pull w)) ∂ν :=
    congrArg (fun I : (ι → α) → ℂ => ∫ w : ι → α, I w ∂ν) (funext hrel)
  rw [h1]
  exact integral_mp_transport hmp hg

/-- An integral of a constant integrand over a probability measure equals the
constant. -/
private lemma integral_const_prob {β : Type} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] (J₀ : ℂ) : (∫ _w : β, J₀ ∂μ) = J₀ := by
  rw [MeasureTheory.integral_const]
  have h1 : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [h1, one_smul]

private lemma mpW_cutAdj (N M : ℕ) [NeZero M] :
    letI := borel (GaugeGroup N)
    MeasurePreserving (cutAdj (N := N) (M := M))
      (cutAuxHaarMeasure N M) (cutAuxHaarMeasure N M) := by
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (GaugeGroup N))) :=
    ⟨by simpa using Measure.haarMeasure_self⟩
  unfold cutAuxHaarMeasure
  refine mp_pi_pointwise
    (T := fun (x : Lat4 (2 * M)) (b : GaugeGroup N) =>
      if (x 0).val = M - 1 then b else b⁻¹) ?_
  intro x
  by_cases hx : (x 0).val = M - 1
  · simp only [hx, if_true, if_false]
    exact MeasurePreserving.id _
  · simp only [hx, if_true, if_false]
    exact mpSuHaar_inv N

private lemma integral_w_shear {μ : Measure (Lat4 (2 * M) → GaugeGroup N)}
    [IsProbabilityMeasure μ]
    (d₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) (w₁ : Lat4 (2 * M) → GaugeGroup N)
    (c₁ c₂ : ℂ) (K : LinkConfig N (2 * M) → ℂ)
    (hK : letI := borel (GaugeGroup N); Measurable K)
    (hshear : MeasurePreserving (fun w₂ : Lat4 (2 * M) → GaugeGroup N => fun x => w₁ x * w₂ x)
      μ μ) :
    letI := borel (GaugeGroup N)
    ∫ w₂ : Lat4 (2 * M) → GaugeGroup N,
        c₁ * c₂ * K (glueConfig (uncurryLink d₁, w₁) (uncurryLink d₂, w₂)) ∂μ
      = ∫ w₂ : Lat4 (2 * M) → GaugeGroup N,
          c₁ * c₂ * K (glueNF1 d₁ d₂ w₂) ∂μ := by
  letI := borel (GaugeGroup N)
  have hK' : Measurable K := hK
  have hmeas : Measurable (fun w₂ : Lat4 (2 * M) → GaugeGroup N =>
      c₁ * c₂ * K (glueConfig (uncurryLink d₁, w₁) (uncurryLink d₂, w₂))) :=
    (measurable_const.mul measurable_const).mul
      (hK'.comp (measurable_glueConfig_flat d₁ d₂ w₁))
  have hcfg : ∀ w₂ : Lat4 (2 * M) → GaugeGroup N,
      glueConfig (uncurryLink d₁, w₁) (uncurryLink d₂, fun y => w₁ y * w₂ y)
        = glueNF1 d₁ d₂ w₂ :=
    fun w₂ => funext fun x => funext fun ν => glueConfig_shear_eq d₁ d₂ w₁ w₂ x ν
  rw [← integral_mp_transport hshear hmeas]
  exact integral_congr_single
    (J₁ := fun t : Lat4 (2 * M) → GaugeGroup N =>
      c₁ * c₂ * K (glueConfig (uncurryLink d₁, w₁) (uncurryLink d₂, fun x => w₁ x * t x)))
    (J₂ := fun t : Lat4 (2 * M) → GaugeGroup N => c₁ * c₂ * K (glueNF1 d₁ d₂ t))
    (fun t => by dsimp only; rw [hcfg t])


/-! ### Part 4, stage C: the glued-configuration integral identity, decomposed -/

/-- Measurability of the glued integrand over paired half-variables. -/
private lemma glue_measurable_joint (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    Measurable (fun r : HalfVar N M × HalfVar N M =>
      Φ₁ r.1.1 * Φ₂ r.2.1 * K (glueConfig r.1 r.2)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact ((hΦ₁m.comp (measurable_fst.comp measurable_fst)).mul
    (hΦ₂m.comp (measurable_fst.comp measurable_snd))).mul
    (hKm.comp (measurable_glueConfig_joint (N := N) (M := M)))

/-- Pointwise bound for the glued integrand. -/
private lemma glue_bound_joint (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (CK C₁ C₂ : ℝ)
    (hCK : ∀ U, ‖K U‖ ≤ CK) (hC₁ : ∀ U, ‖Φ₁ U‖ ≤ C₁) (hC₂ : ∀ U, ‖Φ₂ U‖ ≤ C₂) :
    ∀ r : HalfVar N M × HalfVar N M,
      ‖Φ₁ r.1.1 * Φ₂ r.2.1 * K (glueConfig r.1 r.2)‖ ≤ |C₁| * |C₂| * |CK| := by
  intro r
  have h1 : ‖Φ₁ r.1.1‖ ≤ |C₁| := le_trans (hC₁ _) (le_abs_self _)
  have h2 : ‖Φ₂ r.2.1‖ ≤ |C₂| := le_trans (hC₂ _) (le_abs_self _)
  have h3 : ‖K (glueConfig r.1 r.2)‖ ≤ |CK| := le_trans (hCK _) (le_abs_self _)
  calc ‖Φ₁ r.1.1 * Φ₂ r.2.1 * K (glueConfig r.1 r.2)‖
      ≤ ‖Φ₁ r.1.1 * Φ₂ r.2.1‖ * ‖K (glueConfig r.1 r.2)‖ := norm_mul_le _ _
    _ = (‖Φ₁ r.1.1‖ * ‖Φ₂ r.2.1‖) * ‖K (glueConfig r.1 r.2)‖ := by rw [norm_mul]
    _ ≤ (|C₁| * |C₂|) * |CK| := by
        refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg C₁)
    _ = |C₁| * |C₂| * |CK| := rfl

/-- Integrability of the glued integrand over the paired half-variable measure. -/
private lemma glue_integrable_joint (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKb : ∃ C : ℝ, ∀ U, ‖K U‖ ≤ C)
    (hΦ₁b : ∃ C : ℝ, ∀ U, ‖Φ₁ U‖ ≤ C)
    (hΦ₂b : ∃ C : ℝ, ∀ U, ‖Φ₂ U‖ ≤ C)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    Integrable (fun r : HalfVar N M × HalfVar N M =>
      Φ₁ r.1.1 * Φ₂ r.2.1 * K (glueConfig r.1 r.2))
      (((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M)).prod
        ((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M))) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  obtain ⟨CK, hCK⟩ := hKb
  obtain ⟨C₁, hC₁⟩ := hΦ₁b
  obtain ⟨C₂, hC₂⟩ := hΦ₂b
  exact measurable_of_bounded_aux (glue_measurable_joint K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m)
    (|C₁| * |C₂| * |CK|)
    (glue_bound_joint K Φ₁ Φ₂ CK C₁ C₂ hCK hC₁ hC₂)

/-- Step 5: the inner half-variable integral unfolds into its link and cut-aux factors. -/
private lemma glue_step5 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKb : ∃ C : ℝ, ∀ U, ‖K U‖ ≤ C)
    (hΦ₁b : ∃ C : ℝ, ∀ U, ‖Φ₁ U‖ ≤ C)
    (hΦ₂b : ∃ C : ℝ, ∀ U, ‖Φ₂ U‖ ≤ C)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
      (∫ p₁ : LinkConfig N (2 * M), ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q : HalfVar N M, Φ₁ (p₁, p₂).1 * Φ₂ q.1 * K (glueConfig (p₁, p₂) q)
          ∂((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M)))
      = (∫ p₁ : LinkConfig N (2 * M), ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (p₁, p₂).1 * Φ₂ (q₁, q₂).1 * K (glueConfig (p₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  obtain ⟨CK, hCK⟩ := hKb
  obtain ⟨C₁, hC₁⟩ := hΦ₁b
  obtain ⟨C₂, hC₂⟩ := hΦ₂b
  have hf_slice : ∀ (p₁ : LinkConfig N (2 * M)) (p₂ : Lat4 (2 * M) → GaugeGroup N),
      Integrable (fun q : HalfVar N M =>
        Φ₁ (p₁, p₂).1 * Φ₂ q.1 * K (glueConfig (p₁, p₂) q))
        ((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M)) := by
    intro p₁ p₂
    refine measurable_of_bounded_aux
      ((glue_measurable_joint K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m).comp (measurable_prodMk_left (x := (p₁, p₂)))) (|C₁| * |C₂| * |CK|) ?_
    intro q
    exact glue_bound_joint K Φ₁ Φ₂ CK C₁ C₂ hCK hC₁ hC₂ ((p₁, p₂), q)
  refine integral_congr_curried2 (μ := wilsonHaarLinkMeasure N (2 * M))
    (ν := cutAuxHaarMeasure N M)
    (J₁ := fun (p₁ : LinkConfig N (2 * M)) (p₂ : Lat4 (2 * M) → GaugeGroup N) =>
      ∫ q : HalfVar N M, Φ₁ (p₁, p₂).1 * Φ₂ q.1 * K (glueConfig (p₁, p₂) q)
        ∂((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M)))
    (J₂ := fun (p₁ : LinkConfig N (2 * M)) (p₂ : Lat4 (2 * M) → GaugeGroup N) =>
      ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (p₁, p₂).1 * Φ₂ (q₁, q₂).1 * K (glueConfig (p₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))) ?_
  intro p₁ p₂
  dsimp only
  exact MeasureTheory.integral_prod
    (f := fun q : HalfVar N M => Φ₁ (p₁, p₂).1 * Φ₂ q.1 * K (glueConfig (p₁, p₂) q))
    (hf_slice p₁ p₂)

/-- Step 6: transport of the first link variable under currying. -/
private lemma glue_step6 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
      (∫ p₁ : LinkConfig N (2 * M), ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (p₁, p₂).1 * Φ₂ (q₁, q₂).1 * K (glueConfig (p₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M)))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (q₁, q₂).1 *
            K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  have hpair : Measurable (fun s : (((Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N)) × LinkConfig N (2 * M)) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      ((uncurryLink s.1.1.1, s.1.1.2), (s.1.2, s.2))) :=
    Measurable.prodMk
      (Measurable.prodMk
        (measurable_uncurryLink.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd)
  have hmid : Measurable (fun s : (((Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N)) × LinkConfig N (2 * M)) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      glueConfig (uncurryLink s.1.1.1, s.1.1.2) (s.1.2, s.2)) :=
    measurable_glueConfig_joint.comp
      (g := fun r : HalfVar N M × HalfVar N M => glueConfig r.1 r.2)
      (f := fun s : (((Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N)) × LinkConfig N (2 * M)) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
        ((uncurryLink s.1.1.1, s.1.1.2), (s.1.2, s.2))) hpair
  have hF2 : Measurable (fun s : (((Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N)) × LinkConfig N (2 * M)) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      Φ₁ (uncurryLink s.1.1.1) * Φ₂ s.1.2 *
        K (glueConfig (uncurryLink s.1.1.1, s.1.1.2) (s.1.2, s.2))) :=
    Measurable.mul
      (Measurable.mul
        ((hΦ₁m.comp measurable_uncurryLink).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (hΦ₂m.comp (measurable_snd.comp measurable_fst)))
      (hKm.comp
        (f := fun s : (((Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N)) × LinkConfig N (2 * M)) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
        glueConfig (uncurryLink s.1.1.1, s.1.1.2) (s.1.2, s.2)) hmid)
  have hH1 : Measurable (fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ q₁ *
            K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M)) ∂(cutAuxHaarMeasure N M)) :=
    measurable_integral_prod_right
      (measurable_integral_prod_right
        (measurable_integral_prod_right (μ := cutAuxHaarMeasure N M) hF2))
  exact integral_mp_transport (measurePreserving_curryLink N (2 * M))
    (g := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ q₁ *
            K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))
          ∂(cutAuxHaarMeasure N M)) hH1

/-- Step 7: transport of the second link variable under currying, pointwise. -/
private lemma glue_step7 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    ∀ (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
      (p₂ : Lat4 (2 * M) → GaugeGroup N),
      (∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (q₁, q₂).1 *
          K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
        ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M)))
      = (∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  intro u₁ p₂
  have hpair7 : Measurable (fun s : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      ((uncurryLink u₁, p₂), (uncurryLink s.1, s.2))) :=
    Measurable.prodMk (Measurable.prodMk measurable_const measurable_const)
      (Measurable.prodMk (measurable_uncurryLink.comp measurable_fst) measurable_snd)
  have hmid7 : Measurable (fun s : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      glueConfig (uncurryLink u₁, p₂) (uncurryLink s.1, s.2)) :=
    measurable_glueConfig_joint.comp
      (g := fun r : HalfVar N M × HalfVar N M => glueConfig r.1 r.2)
      (f := fun s : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      ((uncurryLink u₁, p₂), (uncurryLink s.1, s.2))) hpair7
  have hF7 : Measurable (fun s : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink s.1) *
        K (glueConfig (uncurryLink u₁, p₂) (uncurryLink s.1, s.2))) :=
    Measurable.mul
      (Measurable.mul measurable_const
        ((hΦ₂m.comp measurable_uncurryLink).comp measurable_fst))
      (hKm.comp
        (f := fun s : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
      (Lat4 (2 * M) → GaugeGroup N) =>
      glueConfig (uncurryLink u₁, p₂) (uncurryLink s.1, s.2)) hmid7)
  have hg7 : Measurable (fun d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M)) :=
    measurable_integral_prod_right (μ := cutAuxHaarMeasure N M) hF7
  exact integral_mp_transport (measurePreserving_curryLink N (2 * M))
    (g := fun d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M)) hg7

/-- Step 7 lift: the pointwise transport passes under the (u₁, p₂) binders. -/
private lemma glue_step7lift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (q₁, q₂).1 *
            K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
          ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M))
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
            K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_curried2 (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (ν := cutAuxHaarMeasure N M)
    (J₁ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (p₂ : Lat4 (2 * M) → GaugeGroup N) =>
      ∫ q₁ : LinkConfig N (2 * M), ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (q₁, q₂).1 *
          K (glueConfig (uncurryLink u₁, p₂) (q₁, q₂))
        ∂(cutAuxHaarMeasure N M) ∂(wilsonHaarLinkMeasure N (2 * M)))
    (J₂ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (p₂ : Lat4 (2 * M) → GaugeGroup N) =>
      ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
    (fun u₁ p₂ => glue_step7 K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m u₁ p₂)

/-- Step 8: shear of the second cut-aux variable, pointwise. -/
private lemma glue_step8 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K) :
    letI := borel (GaugeGroup N)
    ∀ (u₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
      (p₂ : Lat4 (2 * M) → GaugeGroup N),
      (∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M))
      = (∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (GaugeGroup N))) :=
    ⟨by simpa using Measure.haarMeasure_self⟩
  exact fun u₁ d₂ p₂ =>
    integral_w_shear u₁ d₂ p₂ (Φ₁ (uncurryLink u₁)) (Φ₂ (uncurryLink d₂)) K hKm
      (mp_pi_pointwise (T := fun (x : Lat4 (2 * M)) (b : GaugeGroup N) => p₂ x * b)
        (fun x => mpSuHaar_mulLeft N (p₂ x)))

/-- Step 8 lift: the shear passes under the (u₁, p₂, d₂) binders. -/
private lemma glue_step8lift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
            K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_curried3 (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (ν := cutAuxHaarMeasure N M)
    (ρ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (p₂ : Lat4 (2 * M) → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueConfig (uncurryLink u₁, p₂) (uncurryLink d₂, q₂))
        ∂(cutAuxHaarMeasure N M))
    (J₂ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (p₂ : Lat4 (2 * M) → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
    (fun u₁ p₂ d₂ => glue_step8 K Φ₁ Φ₂ hKm u₁ d₂ p₂)

/-- Step 9: the first cut-aux variable no longer occurs; its integral collapses. -/
private lemma glue_step9 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_single (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ p₂ : Lat4 (2 * M) → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(cutAuxHaarMeasure N M))
    (J₂ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
    (fun u₁ => integral_const_prob _)

/-- Step 10: dir-0 inversion of the second flat variable, pointwise. -/
private lemma glue_step10 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂)
    (hrel₂ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₂ u = Φ₂ v) :
    letI := borel (GaugeGroup N)
    ∀ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
      (∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M) ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M) ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  have hΦ₂coordInv : ∀ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
      Φ₂ (uncurryLink (coordInv d₂)) = Φ₂ (uncurryLink d₂) := by
    intro d₂
    refine hrel₂ _ _ (fun y ν hν _ => ?_)
    simp only [uncurryLink]
    rw [coordInv_apply_spat d₂ y hν]
  intro u₁
  have hg10 : Measurable (fun d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)) :=
    measurable_integral_prod_right
      (F := fun p : (Lat4 (2 * M) × Fin 4 → GaugeGroup N) ×
        (Lat4 (2 * M) → GaugeGroup N) =>
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink p.1) * K (glueNF1 u₁ p.1 p.2))
      (Measurable.mul
        (Measurable.mul measurable_const
          ((hΦ₂m.comp measurable_uncurryLink).comp measurable_fst))
        (hKm.comp (measurable_glueNF1_joint u₁)))
  rw [← integral_mp_transport (mp_coordInv (N := N) (M := M)) hg10]
  exact integral_congr_curried2
    (J₁ := fun d₂ q₂ => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (coordInv d₂)) *
      K (glueNF1 u₁ (coordInv d₂) q₂))
    (J₂ := fun d₂ q₂ => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
      K (glueNF2 u₁ d₂ q₂))
    (fun d₂ q₂ => by dsimp only; rw [hΦ₂coordInv d₂, glueNF1_coordInv_eq])

/-- Step 10 lift: the inversion passes under the u₁ binder. -/
private lemma glue_step10lift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂)
    (hrel₂ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₂ u = Φ₂ v) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_single (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF1 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
    (J₂ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
    (fun u₁ => glue_step10 K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m hrel₂ u₁)

/-- Step 11: cut adjustment of the second cut-aux variable, pointwise. -/
private lemma glue_step11 (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    ∀ (u₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N),
      (∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
      = (∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  intro u₁ d₂
  have hg11 : Measurable (fun w₂ : Lat4 (2 * M) → GaugeGroup N =>
      Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ w₂)) :=
    Measurable.mul
      (Measurable.mul measurable_const measurable_const)
      (hKm.comp (measurable_glueNF2_in_w u₁ d₂))
  rw [← integral_mp_transport (mpW_cutAdj (N := N) (M := M)) hg11]
  exact integral_congr_single
    (J₁ := fun q₂ => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
      K (glueNF2 u₁ d₂ (cutAdj q₂)))
    (J₂ := fun q₂ => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
      K (glueNF3 u₁ d₂ q₂))
    (fun q₂ => by dsimp only; rw [glueNF2_cutAdj_eq])

/-- Step 11 lift: the cut adjustment passes under the (u₁, d₂) binders. -/
private lemma glue_step11lift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_curried2 (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (ν := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF2 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
    (J₂ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
    (fun u₁ d₂ => glue_step11 K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m u₁ d₂)

/-- Step 12a: the cut-aux variable collapses to the cut block, pointwise. -/
private lemma glue_step12a (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    ∀ (u₁ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N),
      (∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
      = (∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
          K (glueNF3 u₁ d₂ (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  haveI : CompactSpace (GaugeGroup N) := compactSpace_gaugeGroup N
  haveI : IsProbabilityMeasure
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (GaugeGroup N))) :=
    ⟨by simpa using Measure.haarMeasure_self⟩
  intro u₁ d₂
  exact marginal_transport
    (pull := fun q₂ : Lat4 (2 * M) → GaugeGroup N => fun c : CutBlock N M => q₂ c.1)
    (mp_pi_comp_injective
      (θ := (Subtype.val : CutBlock N M → Lat4 (2 * M)))
      (fun c c' h => Subtype.ext h))
    extCut
    (fun w => congrArg (fun X => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K X)
      (glueNF3_extCut_rel u₁ d₂ w))
    (Measurable.mul
      (Measurable.mul
        ((hΦ₁m.comp measurable_uncurryLink).comp measurable_const)
        ((hΦ₂m.comp measurable_uncurryLink).comp measurable_const))
      (hKm.comp ((measurable_glueNF3_in_w u₁ d₂).comp measurable_extCut)))

/-- Step 12a lift. -/
private lemma glue_step12alift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
          ∂(cutAuxHaarMeasure N M)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
          ∫ d : CutBlock N M → GaugeGroup N,
            Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
              K (glueNF3 u₁ d₂ (extCut d))
          ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_curried2 (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (ν := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ q₂ : Lat4 (2 * M) → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ q₂)
        ∂(cutAuxHaarMeasure N M))
    (J₂ := fun (u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N)
        (d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N) =>
      ∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N))
    (fun u₁ d₂ => glue_step12a K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m u₁ d₂)

/-- Step 12b: the second flat variable collapses to the Q block, pointwise. -/
private lemma glue_step12b (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂)
    (hrel₂ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₂ u = Φ₂ v) :
    letI := borel (GaugeGroup N)
    ∀ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
      (∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ e : QBlock N M → GaugeGroup N, ∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ e)) *
          K (glueNF3 u₁ (extQ e) (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : QBlock N M => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  intro u₁
  exact marginal_transport
    (pull := fun u₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      fun e : QBlock N M => u₂ e.1)
    (mp_pi_comp_injective
      (θ := (Subtype.val : QBlock N M → Lat4 (2 * M) × Fin 4))
      (fun c c' h => Subtype.ext h))
    extQ
    (fun d₂ => by
      have h1 : Φ₂ (uncurryLink d₂)
          = Φ₂ (uncurryLink (extQ (fun e : QBlock N M => d₂ e.1))) := by
        refine hrel₂ _ _ (fun y ν hν hv => ?_)
        simp only [uncurryLink]
        have hQ : IsQCoord M (y, ν) := Or.inr ⟨hν, le_of_lt hv⟩
        rw [extQ_pull_agree d₂ (y, ν) hQ]
      have h2 : ∀ d : CutBlock N M → GaugeGroup N,
          glueNF3 u₁ d₂ (extCut d)
            = glueNF3 u₁ (extQ (fun e : QBlock N M => d₂ e.1)) (extCut d) :=
        fun d => glueNF3_congr_q u₁ d₂ (extQ (fun e : QBlock N M => d₂ e.1)) (extCut d)
          (fun c hc => (extQ_pull_agree d₂ c hc).symm)
      have hfunext : (fun d : CutBlock N M → GaugeGroup N =>
            Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ (extCut d)))
          = (fun d : CutBlock N M → GaugeGroup N =>
            Φ₁ (uncurryLink u₁) *
              Φ₂ (uncurryLink (extQ (fun e : QBlock N M => d₂ e.1))) *
              K (glueNF3 u₁ (extQ (fun e : QBlock N M => d₂ e.1)) (extCut d))) := by
        funext d
        rw [h1, h2 d]
      exact congrArg
        (fun J : (CutBlock N M → GaugeGroup N) → ℂ =>
          ∫ d : CutBlock N M → GaugeGroup N, J d
            ∂(Measure.pi fun _ : CutBlock N M => suHaar N))
        hfunext)
    (measurable_integral_prod_right
      (F := fun p : (QBlock N M → GaugeGroup N) × (CutBlock N M → GaugeGroup N) =>
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ p.1)) *
          K (glueNF3 u₁ (extQ p.1) (extCut p.2)))
      (Measurable.mul
        (Measurable.mul measurable_const
          (hΦ₂m.comp (measurable_uncurryLink.comp (measurable_extQ.comp measurable_fst))))
        (hKm.comp (measurable_glueNF3_ed u₁))))

/-- Step 12b lift. -/
private lemma glue_step12blift (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂)
    (hrel₂ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₂ u = Φ₂ v) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
          ∫ d : CutBlock N M → GaugeGroup N,
            Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) *
              K (glueNF3 u₁ d₂ (extCut d))
          ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N,
        ∫ e : QBlock N M → GaugeGroup N, ∫ d : CutBlock N M → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ e)) *
            K (glueNF3 u₁ (extQ e) (extCut d))
          ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
          ∂(Measure.pi fun _ : QBlock N M => suHaar N)
          ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact integral_congr_single (μ := Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N)
    (J₁ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ d₂ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink d₂) * K (glueNF3 u₁ d₂ (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
    (J₂ := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      ∫ e : QBlock N M → GaugeGroup N, ∫ d : CutBlock N M → GaugeGroup N,
        Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ e)) *
          K (glueNF3 u₁ (extQ e) (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : QBlock N M => suHaar N))
    (fun u₁ => glue_step12b K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m hrel₂ u₁)

/-- Step 12c: the first flat variable collapses to the positive block. -/
private lemma glue_step12c (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKm : letI := borel (GaugeGroup N); Measurable K)
    (hΦ₁m : letI := borel (GaugeGroup N); Measurable Φ₁)
    (hΦ₂m : letI := borel (GaugeGroup N); Measurable Φ₂)
    (hrel₁ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₁ u = Φ₁ v) :
      (∫ u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N, ∫ e : QBlock N M → GaugeGroup N,
        ∫ d : CutBlock N M → GaugeGroup N,
          Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ e)) *
            K (glueNF3 u₁ (extQ e) (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : QBlock N M => suHaar N)
        ∂(Measure.pi fun _ : Lat4 (2 * M) × Fin 4 => suHaar N))
      = (∫ a : PosBlock N M → GaugeGroup N, ∫ e : QBlock N M → GaugeGroup N,
        ∫ d : CutBlock N M → GaugeGroup N,
          Φ₁ (uncurryLink (extP a)) * Φ₂ (uncurryLink (extQ e)) *
            K (glueNF3 (extP a) (extQ e) (extCut d))
        ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
        ∂(Measure.pi fun _ : QBlock N M => suHaar N)
        ∂(Measure.pi fun _ : PosBlock N M => suHaar N)) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  exact marginal_transport
    (pull := fun u₁ : Lat4 (2 * M) × Fin 4 → GaugeGroup N =>
      fun a : PosBlock N M => u₁ a.1)
    (mp_pi_comp_injective
      (θ := (Subtype.val : PosBlock N M → Lat4 (2 * M) × Fin 4))
      (fun c c' h => Subtype.ext h))
    extP
    (fun u₁ => by
      have h1 : Φ₁ (uncurryLink u₁)
          = Φ₁ (uncurryLink (extP (fun a : PosBlock N M => u₁ a.1))) := by
        refine hrel₁ _ _ (fun y ν hν hv => ?_)
        simp only [uncurryLink]
        have hP : IsPosLink M y ν := ⟨hv, fun h₀ => absurd h₀ hν⟩
        rw [extP_pull_agree u₁ (y, ν) hP]
      have h2 : ∀ (e : QBlock N M → GaugeGroup N) (d : CutBlock N M → GaugeGroup N),
          glueNF3 u₁ (extQ e) (extCut d)
            = glueNF3 (extP (fun a : PosBlock N M => u₁ a.1)) (extQ e) (extCut d) :=
        fun e d => glueNF3_congr_pos u₁ (extP (fun a : PosBlock N M => u₁ a.1)) (extQ e)
          (extCut d) (fun c hc => (extP_pull_agree u₁ c hc).symm)
      exact integral_congr_curried2
        (J₁ := fun e d => Φ₁ (uncurryLink u₁) * Φ₂ (uncurryLink (extQ e)) *
          K (glueNF3 u₁ (extQ e) (extCut d)))
        (J₂ := fun e d => Φ₁ (uncurryLink (extP (fun a : PosBlock N M => u₁ a.1))) *
          Φ₂ (uncurryLink (extQ e)) *
          K (glueNF3 (extP (fun a : PosBlock N M => u₁ a.1)) (extQ e) (extCut d)))
        (fun e d => by dsimp only; rw [h1, h2 e d]))
    (measurable_integral_prod_right
      (measurable_integral_prod_right
        (Measurable.mul
          (Measurable.mul
            (hΦ₁m.comp (measurable_uncurryLink.comp (measurable_extP.comp
              (measurable_fst.comp measurable_fst))))
            (hΦ₂m.comp (measurable_uncurryLink.comp (measurable_extQ.comp
              (measurable_snd.comp measurable_fst)))))
          (hKm.comp
            (f := fun p : ((PosBlock N M → GaugeGroup N) × (QBlock N M → GaugeGroup N)) ×
              (CutBlock N M → GaugeGroup N) =>
              glueNF3 (extP p.1.1) (extQ p.1.2) (extCut p.2))
            measurable_glueNF3_full))))

/-- **Glue integral over blocks.** The double half-variable Haar integral of
`Φ₁ p.1 * Φ₂ q.1 * K (glueConfig p q)` equals the triple block integral over the
positive, Q, and cut blocks in the pointwise normal form `glueNF3`. -/
private theorem glue_integral_blocks (K Φ₁ Φ₂ : LinkConfig N (2 * M) → ℂ)
    (hKb : ∃ C : ℝ, ∀ U, ‖K U‖ ≤ C) (hΦ₁b : ∃ C : ℝ, ∀ U, ‖Φ₁ U‖ ≤ C)
    (hΦ₂b : ∃ C : ℝ, ∀ U, ‖Φ₂ U‖ ≤ C)
    (hrel₁ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₁ u = Φ₁ v)
    (hrel₂ : ∀ u v : LinkConfig N (2 * M),
      (∀ y : Lat4 (2 * M), ∀ ν : Fin 4, ν ≠ 0 → ((y 0).val < M → u y ν = v y ν)) → Φ₂ u = Φ₂ v)
    (hKΦ : letI := borel (GaugeGroup N); Measurable K ∧ Measurable Φ₁ ∧ Measurable Φ₂) :
    letI := borel (GaugeGroup N)
    (∫ p : HalfVar N M, ∫ q : HalfVar N M, Φ₁ p.1 * Φ₂ q.1 * K (glueConfig p q)
        ∂(halfVarHaarMeasure N M) ∂(halfVarHaarMeasure N M))
      = ∫ a : PosBlock N M → GaugeGroup N, ∫ e : QBlock N M → GaugeGroup N,
          ∫ d : CutBlock N M → GaugeGroup N,
            Φ₁ (uncurryLink (extP a)) * Φ₂ (uncurryLink (extQ e)) *
              K (glueNF3 (extP a) (extQ e) (extCut d))
          ∂(Measure.pi fun _ : CutBlock N M => suHaar N)
          ∂(Measure.pi fun _ : QBlock N M => suHaar N)
          ∂(Measure.pi fun _ : PosBlock N M => suHaar N) := by
  classical
  letI := borel (GaugeGroup N)
  haveI : BorelSpace (GaugeGroup N) := ⟨rfl⟩
  haveI : IsTopologicalGroup (GaugeGroup N) := gaugeGroupTopologicalGroup N
  haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : SecondCountableTopology (GaugeGroup N) :=
    (⟨rfl⟩ : Topology.IsInducing
      (fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ))).secondCountableTopology
  haveI : MeasurableMul₂ (GaugeGroup N) := ContinuousMul.measurableMul₂
  haveI : MeasurableInv (GaugeGroup N) := ContinuousInv.measurableInv
  haveI : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) := by
    unfold Matrix; infer_instance
  haveI : TopologicalSpace.PseudoMetrizableSpace (GaugeGroup N) :=
    Topology.IsInducing.pseudoMetrizableSpace
      (f := fun A : GaugeGroup N => (A : Matrix (Fin N) (Fin N) ℂ)) ⟨rfl⟩
  haveI : IsProbabilityMeasure (suHaar N) := suHaar_isProbability N
  haveI : IsProbabilityMeasure (cutAuxHaarMeasure N M) := cutAuxHaarMeasure_isProbability N M
  haveI : IsProbabilityMeasure (wilsonHaarLinkMeasure N (2 * M)) :=
    wilsonHaarLinkMeasure_isProbability N (2 * M)
  haveI : SFinite (wilsonHaarLinkMeasure N (2 * M)) := by
    unfold wilsonHaarLinkMeasure; infer_instance
  obtain ⟨hKm, hΦ₁m, hΦ₂m⟩ := hKΦ
  rw [show halfVarHaarMeasure N M
      = (wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M) from rfl]
  rw [MeasureTheory.integral_prod
    (f := fun p : HalfVar N M => ∫ q : HalfVar N M,
      Φ₁ p.1 * Φ₂ q.1 * K (glueConfig p q)
        ∂((wilsonHaarLinkMeasure N (2 * M)).prod (cutAuxHaarMeasure N M)))
    (Integrable.integral_prod_left
      (glue_integrable_joint K Φ₁ Φ₂ hKb hΦ₁b hΦ₂b hKm hΦ₁m hΦ₂m))]
  rw [glue_step5 K Φ₁ Φ₂ hKb hΦ₁b hΦ₂b hKm hΦ₁m hΦ₂m]
  rw [glue_step6 K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m]
  rw [glue_step7lift K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m]
  rw [glue_step8lift K Φ₁ Φ₂ hKm]
  rw [glue_step9 K Φ₁ Φ₂]
  rw [glue_step10lift K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m hrel₂]
  rw [glue_step11lift K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m]
  rw [glue_step12alift K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m]
  rw [glue_step12blift K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m hrel₂]
  exact glue_step12c K Φ₁ Φ₂ hKm hΦ₁m hΦ₂m hrel₁

end Part4Glue

end Imscribing.YangMills.BorchersCanonicalBridge
