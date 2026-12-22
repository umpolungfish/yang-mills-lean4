module

import Judge.DeepMindYangMills
import Imscribing.YangMills.YMFock

/-!
# fd12a: the Wightman/Fock Poincaré representation

`Judge.DeepMindYangMills` carries the Poincaré data (`DMYangMills.PoincareGroup`)
and `Imscribing.YangMills.YMFock` carries the Fock-space Lorentz representation
(`Ufock`). This module bridges them and lands the Wightman representation on the
Fock space:

* §0 coordinatization bridges between the two Poincaré encodings
  (`eta_eq_minkowskiMetric`, `toCoords_vec4_eq_timeVec`, `toCoords_dmSpatialVec`,
  `toCoords_euclideanTransform'`).
* §1 the row-growth bound `hamWeight_Pn_le` : sector weights transform with the
  explicit bound `lorGrowth Λ`.
* §2 generator-domain invariance: `eLpNorm_Ufock_le` and `genDomProp_Ufock` show
  the Fock generators' domain `genDomain` is invariant under every `Ufock`.
* §3 the representation `wightRep` : functoriality (`wightRep_id`, `wightRep_mul`),
  unitarity (`wightRep_unitary`), vacuum invariance (`wightRep_vacuum`), and
  time/spatial translation generators matching `ymHamiltonian`/`ymMomentum` (§4).
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000

open scoped Real ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory Set Filter Topology Matrix

namespace Judge.WightFockRep

open YM

/-! ## §0 Bridges between the DMYangMills Poincaré data and the YMFock Lorentz data. -/

private theorem dd_vec4 (i : Fin 4) : ![1, -1, -1, -1] i = dd i := by
  refine Fin.cases rfl (fun k => ?_) i
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  exact Fin.elim0 k

private theorem timeVec_apply (t : ℝ) (i : Fin 4) : ![t, 0, 0, 0] i = YM.timeVec t i := by
  refine Fin.cases rfl (fun k => ?_) i
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  exact Fin.elim0 k

private theorem zero_vec4 (i : Fin 4) : ![0, 0, 0, 0] i = (0 : Fin 4 → ℝ) i := by
  refine Fin.cases rfl (fun k => ?_) i
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  exact Fin.elim0 k

theorem toCoords_ofCoords' (v : Fin 4 → ℝ) :
    DMYangMills.toCoords (DMYangMills.ofCoords v) = v :=
  Equiv.apply_symm_apply _ v

theorem toCoords_vec4 (t x y z : ℝ) :
    DMYangMills.toCoords (DMYangMills.vec4 t x y z) = ![t, x, y, z] := by
  simp only [DMYangMills.vec4, DMYangMills.ofCoords, DMYangMills.toCoords]
  exact Equiv.apply_symm_apply _ _

theorem eta_eq_minkowskiMetric :
    eta = DMYangMills.minkowskiMetric := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.diagonal_apply, eta, DMYangMills.minkowskiMetric]
  by_cases h : i = j
  · subst h
    rw [toCoords_vec4, ← dd_vec4]
  · simp [h]

theorem toCoords_vec4_eq_timeVec (t : ℝ) :
    DMYangMills.toCoords (DMYangMills.vec4 t 0 0 0) = YM.timeVec t := by
  rw [toCoords_vec4]
  funext i
  exact timeVec_apply t i

theorem toCoords_dmSpatialVec (i : Fin 3) (s : ℝ) :
    DMYangMills.toCoords (DMYangMills.spatialVec i s) = YM.spatialVec i s := by
  have h : DMYangMills.spatialVec i s
      = DMYangMills.ofCoords (Pi.single (Fin.succ i) s) := rfl
  rw [h, toCoords_ofCoords']
  funext x
  refine Fin.cases ?_ (fun k => ?_) x
  · simp [YM.spatialVec, Fin.succ_ne_zero]
  · simp [Pi.single_apply, YM.spatialVec, Fin.succ_ne_zero, Fin.succ_inj]

theorem toCoords_euclideanTransform' (R : Matrix (Fin 4) (Fin 4) ℝ)
    (v x : DMYangMills.MinkowskiSpace) :
    DMYangMills.toCoords (DMYangMills.euclideanTransform R v x)
      = DMYangMills.toCoords v + R.mulVec (DMYangMills.toCoords x) := by
  have h : DMYangMills.euclideanTransform R v x
      = DMYangMills.ofCoords
        (fun μ : Fin 4 => DMYangMills.toCoords v μ + R.mulVec (DMYangMills.toCoords x) μ) := rfl
  rw [h, toCoords_ofCoords']
  rfl

/-! ## §1 Row-growth bound for the Fock sector weights under a Lorentz map. -/

noncomputable def lorGrowth (Λ : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Λ 0 0 + ∑ j : Fin 3, |Λ 0 j.succ|

theorem lorGrowth_nonneg {Λ : Matrix (Fin 4) (Fin 4) ℝ} (ht00 : 0 < Λ 0 0) :
    0 ≤ lorGrowth Λ := by
  have h : 0 ≤ ∑ j : Fin 3, |Λ 0 j.succ| :=
    Finset.sum_nonneg fun j _ => abs_nonneg (Λ 0 j.succ)
  unfold lorGrowth
  linarith

theorem abs_pi_le_omega (p : Fin 3 → ℝ) (i : Fin 3) : |p i| ≤ YM.omega p := by
  have hdot : p ⬝ᵥ p = ∑ j : Fin 3, p j * p j := rfl
  have hsq : (p i) ^ 2 ≤ p ⬝ᵥ p := by
    rw [hdot]
    calc (p i) ^ 2 = p i * p i := pow_two (p i)
      _ ≤ ∑ j : Fin 3, p j * p j :=
          Finset.single_le_sum (f := fun j : Fin 3 => p j * p j)
            (fun j _ => mul_self_nonneg (p j)) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [hsq])

theorem omega1_tvM_le {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (ht00 : 0 < Λ 0 0) (q : Mom3) :
    omega1 (TvM Λ q) ≤ lorGrowth Λ * omega1 q := by
  rw [omega1_eq_omega, ofLp_TvM, omega_Tv_eq_t0 hLor hu ht00]
  have habs : |r4 Λ ⬝ᵥ WithLp.ofLp q| ≤ ∑ j : Fin 3, |Λ 0 j.succ| * |WithLp.ofLp q j| := by
    have hd : r4 Λ ⬝ᵥ WithLp.ofLp q = ∑ j : Fin 3, r4 Λ j * WithLp.ofLp q j := rfl
    rw [hd]
    calc |∑ j : Fin 3, r4 Λ j * WithLp.ofLp q j|
        ≤ ∑ j : Fin 3, |r4 Λ j * WithLp.ofLp q j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |r4 Λ j| * |WithLp.ofLp q j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin 3, |Λ 0 j.succ| * |WithLp.ofLp q j| :=
          Finset.sum_le_sum fun j _ => by rw [show r4 Λ j = Λ 0 j.succ from rfl]
  calc Λ 0 0 * omega (WithLp.ofLp q) + r4 Λ ⬝ᵥ WithLp.ofLp q
      ≤ Λ 0 0 * omega (WithLp.ofLp q) + |r4 Λ ⬝ᵥ WithLp.ofLp q| :=
        add_le_add (le_refl _) (le_abs_self _)
    _ ≤ Λ 0 0 * omega (WithLp.ofLp q) + ∑ j : Fin 3, |Λ 0 j.succ| * |WithLp.ofLp q j| :=
        add_le_add (le_refl _) habs
    _ ≤ Λ 0 0 * omega (WithLp.ofLp q) + ∑ j : Fin 3, |Λ 0 j.succ| * omega (WithLp.ofLp q) :=
        add_le_add (le_refl _) (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (abs_pi_le_omega (WithLp.ofLp q) j)
            (abs_nonneg (Λ 0 j.succ)))
    _ = lorGrowth Λ * omega (WithLp.ofLp q) := by
        unfold lorGrowth
        rw [add_mul, Finset.sum_mul]
  rw [omega1_eq_omega]

theorem hamWeight_Pn_le {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (_hdet : Λ.det = 1)
    (ht00 : 0 < Λ 0 0) (n : ℕ) (p : Fin n → Mom3) :
    hamWeight n (Pn Λ n p) ≤ lorGrowth Λ * hamWeight n p := by
  calc ∑ j : Fin n, omega1 ((Pn Λ n p) j)
      = ∑ j : Fin n, omega1 (TvM Λ (p j)) := Finset.sum_congr rfl fun j _ => rfl
    _ ≤ ∑ j : Fin n, lorGrowth Λ * omega1 (p j) :=
        Finset.sum_le_sum fun j _ => omega1_tvM_le hLor hu ht00 (p j)
    _ = lorGrowth Λ * ∑ j : Fin n, omega1 (p j) := (Finset.mul_sum _ _ _).symm

/-! ## §2 The generator domain is invariant under the Fock representation. -/

section DomInv

variable {Λ : Matrix (Fin 4) (Fin 4) ℝ}

theorem eLpNorm_Ufock_le (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (a : Fin 4 → ℝ) (u : YMHilb)
    (_hgen : genDomProp u) (k n : ℕ) :
    eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
      ≤ ENNReal.ofReal (lorGrowth Λ ^ k) *
        eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) := by
  have hC0 : 0 ≤ lorGrowth Λ := lorGrowth_nonneg ht00
  have hCk : 0 ≤ lorGrowth Λ ^ k := pow_nonneg hC0 k
  set cC : ℂ := ↑(lorGrowth Λ ^ k) with hcC
  have hp1 : ∀ q : Fin n → Mom3,
      ‖(((hamWeight n (Pn Λ n q)) ^ k : ℂ) * (sectorPhaseExp a n (Pn Λ n q) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))‖
      ≤ ‖(cC * (((hamWeight n q) ^ k : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))‖ := by
    intro q
    have hhw : hamWeight n (Pn Λ n q) ≤ lorGrowth Λ * hamWeight n q :=
      hamWeight_Pn_le hLor hu hdet ht00 n q
    have hpow : (hamWeight n (Pn Λ n q)) ^ k ≤ (lorGrowth Λ * hamWeight n q) ^ k :=
      pow_le_pow_left₀ (hamWeight_nonneg n (Pn Λ n q)) hhw k
    have hnorm1 : ‖((hamWeight n (Pn Λ n q)) ^ k : ℂ)‖ = (hamWeight n (Pn Λ n q)) ^ k := by
      rw [norm_pow]
      exact congrArg (fun z => z ^ k)
        ((RCLike.norm_ofReal _).trans (abs_of_nonneg (hamWeight_nonneg n (Pn Λ n q))))
    have hnorm2 : ‖((hamWeight n q) ^ k : ℂ)‖ = (hamWeight n q) ^ k := by
      rw [norm_pow]
      exact congrArg (fun z => z ^ k)
        ((RCLike.norm_ofReal _).trans (abs_of_nonneg (hamWeight_nonneg n q)))
    have hnormC : ‖cC‖ = lorGrowth Λ ^ k := by
      rw [hcC]
      exact (RCLike.norm_ofReal _).trans (abs_of_nonneg hCk)
    calc ‖(((hamWeight n (Pn Λ n q)) ^ k : ℂ) * (sectorPhaseExp a n (Pn Λ n q) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))‖
        = (hamWeight n (Pn Λ n q)) ^ k *
            ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)‖ := by
          rw [norm_mul, hnorm1, norm_mul, norm_sectorPhaseExp, one_mul]
      _ ≤ (lorGrowth Λ * hamWeight n q) ^ k *
            ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = lorGrowth Λ ^ k * ((hamWeight n q) ^ k *
            ‖(((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)‖) := by
          rw [mul_pow]; ring
      _ = ‖(cC * (((hamWeight n q) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))‖ := by
          rw [norm_mul, hnormC, norm_mul, hnorm2]
  have hPninv : ∀ q : Fin n → Mom3, Pn Λ n (Pn Λ⁻¹ n q) = q := by
    intro q
    have hcomp := Pn_comp Λ Λ⁻¹ hLor hu ht00 (lorentz_inv_good hLor hu hdet ht00).1
      (lorentz_inv_good hLor hu hdet ht00).2.1 (lorentz_inv_good hLor hu hdet ht00).2.2.2 n
    have h2 := congrFun hcomp q
    rw [Matrix.mul_nonsing_inv Λ hu, Pn_one] at h2
    exact h2
  have hmeas : AEStronglyMeasurable
      (fun q => ((hamWeight n (Pn Λ n q)) ^ k : ℂ) * (sectorPhaseExp a n (Pn Λ n q) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q))) (sectorMeasure n) :=
    AEStronglyMeasurable.mul
      (((Complex.continuous_ofReal.measurable.comp
          ((measurable_hamWeight n).comp (measurable_Pn Λ n))).pow_const k).aestronglyMeasurable)
      (AEStronglyMeasurable.mul
        ((measurable_sectorPhaseExp a n).comp (measurable_Pn Λ n)).aestronglyMeasurable
        (Lp.memLp ((u : YMHilb) n)).aestronglyMeasurable)
  have hCov' : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (sectorPhaseExp a n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) (Pn Λ⁻¹ n p))))
      2 (sectorMeasure n)
      = eLpNorm (fun q => ((hamWeight n (Pn Λ n q)) ^ k : ℂ) *
          (sectorPhaseExp a n (Pn Λ n q) * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))
        2 (sectorMeasure n) := by
    have hcompfun : (fun p => ((hamWeight n p) ^ k : ℂ) *
          (sectorPhaseExp a n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) (Pn Λ⁻¹ n p))))
        = (fun q => ((hamWeight n (Pn Λ n q)) ^ k : ℂ) *
          (sectorPhaseExp a n (Pn Λ n q) * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q))) ∘
        (Pn Λ⁻¹ n) := by
      funext p
      simp only [Function.comp_apply, hPninv]
    rw [hcompfun]
    exact eLpNorm_comp_measurePreserving hmeas
      (measurePreserving_Pn (lorentz_inv_good hLor hu hdet ht00).1
        (lorentz_inv_good hLor hu hdet ht00).2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.1
        (lorentz_inv_good hLor hu hdet ht00).2.2.2 n)
  have hkey : eLpNorm (fun q => (cC * (((hamWeight n q) ^ k : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))) 2 (sectorMeasure n)
      ≤ ENNReal.ofReal (lorGrowth Λ ^ k) *
        eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) := by
    have hsm : eLpNorm (cC • (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p))) 2 (sectorMeasure n)
        ≤ ‖cC‖ₑ * eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) :=
      eLpNorm_const_smul_le
    have hfun : (cC • (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)))
        = fun q => (cC * (((hamWeight n q) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q))) := rfl
    have henn : ‖cC‖ₑ = ENNReal.ofReal (lorGrowth Λ ^ k) := by
      have hnormC' : ‖cC‖ = lorGrowth Λ ^ k := by
        rw [hcC]
        exact (RCLike.norm_ofReal _).trans (abs_of_nonneg hCk)
      rw [← ofReal_norm, hnormC']
    rw [hfun] at hsm
    rwa [henn] at hsm
  have hstep1 : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
      (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
      = eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (sectorPhaseExp a n p * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) (Pn Λ⁻¹ n p))))
        2 (sectorMeasure n) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_Usector a Λ hLor hu hdet ht00 n ((u : YMHilb) n)] with p hp
    show ((hamWeight n p) ^ k : ℂ) *
      (((Usector a Λ hLor hu hdet ht00 n ((u : YMHilb) n) : SectorL2 n) :
        (Fin n → Mom3) → ℂ) p) = _
    rw [hp]
  have hdom : eLpNorm (fun q => ((hamWeight n (Pn Λ n q)) ^ k : ℂ) *
      (sectorPhaseExp a n (Pn Λ n q) * (((u : YMHilb) n : (Fin n → Mom3) → ℂ) q)))
      2 (sectorMeasure n)
      ≤ ENNReal.ofReal (lorGrowth Λ ^ k) * eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) := by
    refine le_trans (eLpNorm_mono_ae (Filter.Eventually.of_forall hp1)) hkey
  rw [hstep1, hCov']
  exact hdom

theorem genDomProp_Ufock (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det)
    (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0) (a : Fin 4 → ℝ) (u : YMHilb)
    (hgen : genDomProp u) : genDomProp (Ufock a Λ hLor hu hdet ht00 u) := by
  intro k
  obtain ⟨htop, hsum⟩ := hgen k
  have hCk : 0 ≤ lorGrowth Λ ^ k := pow_nonneg (lorGrowth_nonneg ht00) k
  have hle := eLpNorm_Ufock_le hLor hu hdet ht00 a u hgen k
  refine ⟨?_, ?_⟩
  · intro n
    intro h
    have hCX : ENNReal.ofReal (lorGrowth Λ ^ k) *
        eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) = ⊤ :=
      le_antisymm le_top (by rw [← h]; exact hle n)
    rcases ENNReal.mul_eq_top.mp hCX with ⟨_, htopX⟩ | ⟨htopC, _⟩
    · exact htop n htopX
    · exact ENNReal.ofReal_ne_top htopC
  · refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_
      (hsum.mul_left ((lorGrowth Λ ^ k) ^ 2))
    intro n
    have hX : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) ≠ ⊤ := htop n
    have hne : eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)
        ≠ ⊤ := by
      intro h
      have hCX : ENNReal.ofReal (lorGrowth Λ ^ k) *
          eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) = ⊤ :=
        le_antisymm le_top (by rw [← h]; exact hle n)
      rcases ENNReal.mul_eq_top.mp hCX with ⟨_, htopX⟩ | ⟨htopC, _⟩
      · exact hX htopX
      · exact ENNReal.ofReal_ne_top htopC
    have hCXne : ENNReal.ofReal (lorGrowth Λ ^ k) *
        eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n) ≠ ⊤ := by
      intro hCX
      rcases ENNReal.mul_eq_top.mp hCX with ⟨_, htopX⟩ | ⟨htopC, _⟩
      · exact hX htopX
      · exact ENNReal.ofReal_ne_top htopC
    have h1 : (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p))
          2 (sectorMeasure n)).toReal
        ≤ (ENNReal.ofReal (lorGrowth Λ ^ k) * (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n))).toReal :=
      (ENNReal.toReal_le_toReal hne hCXne).2 (hle n)
    have h2 : (ENNReal.ofReal (lorGrowth Λ ^ k) *
          eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal
        = lorGrowth Λ ^ k * (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCk]
    have h3 : (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
        (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p))
          2 (sectorMeasure n)).toReal
        ≤ lorGrowth Λ ^ k * (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal := by
      rw [← h2]
      exact h1
    calc (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
          (((Ufock a Λ hLor hu hdet ht00 u) n : (Fin n → Mom3) → ℂ) p))
            2 (sectorMeasure n)).toReal ^ 2
        ≤ (lorGrowth Λ ^ k * (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
              (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
      _ = (lorGrowth Λ ^ k) ^ 2 * (eLpNorm (fun p => ((hamWeight n p) ^ k : ℂ) *
            (((u : YMHilb) n : (Fin n → Mom3) → ℂ) p)) 2 (sectorMeasure n)).toReal ^ 2 := by
          rw [mul_pow]

end DomInv

/-! ## §3 The Poincaré representation on the Fock space. -/

noncomputable def wightIso (g : DMYangMills.PoincareGroup) : YMHilb ≃ₗᵢ[ℂ] YMHilb :=
  Ufock (DMYangMills.toCoords g.translation) g.lorentz
    (by rw [eta_eq_minkowskiMetric]; exact g.preserves_metric)
    (by rw [g.is_proper]; exact isUnit_one)
    g.is_proper
    (lt_of_lt_of_le zero_lt_one g.is_orthochronous)

noncomputable def wightRep (g : DMYangMills.PoincareGroup) :
    ContinuousLinearMap (RingHom.id ℂ) YMHilb YMHilb :=
  (wightIso g).toLinearIsometry.toContinuousLinearMap

theorem wightRep_apply (g : DMYangMills.PoincareGroup) (ψ : YMHilb) :
    wightRep g ψ = wightIso g ψ := rfl

theorem Ufock_congr (a : Fin 4 → ℝ) {Λ Λ' : Matrix (Fin 4) (Fin 4) ℝ}
    (hLor : Λᵀ * eta * Λ = eta) (hu : IsUnit Λ.det) (hdet : Λ.det = 1) (ht00 : 0 < Λ 0 0)
    (hLor' : Λ'ᵀ * eta * Λ' = eta) (hu' : IsUnit Λ'.det) (hdet' : Λ'.det = 1)
    (ht00' : 0 < Λ' 0 0) (hΛ : Λ = Λ') (u : YMHilb) :
    Ufock a Λ hLor hu hdet ht00 u = Ufock a Λ' hLor' hu' hdet' ht00' u := by
  subst hΛ
  rfl

theorem lorentz_mul_good {Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ}
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hL2 : Λ2ᵀ * eta * Λ2 = eta) :
    (Λ1 * Λ2)ᵀ * eta * (Λ1 * Λ2) = eta := by
  rw [Matrix.transpose_mul]
  calc ((Λ2ᵀ * Λ1ᵀ) * eta) * (Λ1 * Λ2)
      = Λ2ᵀ * ((Λ1ᵀ * eta * Λ1) * Λ2) := by
        rw [mul_assoc, mul_assoc, ← mul_assoc Λ1ᵀ eta (Λ1 * Λ2),
          ← mul_assoc (Λ1ᵀ * eta) Λ1 Λ2]
    _ = Λ2ᵀ * (eta * Λ2) := by rw [hL1]
    _ = eta := by rw [← mul_assoc, hL2]

theorem lorentz_mul_det {Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ}
    (hu1 : IsUnit Λ1.det) (hu2 : IsUnit Λ2.det) : IsUnit (Λ1 * Λ2).det := by
  rw [Matrix.det_mul]
  exact hu1.mul hu2

theorem lorentz_mul_t00 {Λ1 Λ2 : Matrix (Fin 4) (Fin 4) ℝ}
    (hL1 : Λ1ᵀ * eta * Λ1 = eta) (hu1 : IsUnit Λ1.det) (ht1 : 0 < Λ1 0 0)
    (hL2 : Λ2ᵀ * eta * Λ2 = eta) (hu2 : IsUnit Λ2.det) (ht2 : 0 < Λ2 0 0) :
    0 < (Λ1 * Λ2) 0 0 := by
  have homega0 : omega 0 = 1 := by
    have h0 : omega 0 = Real.sqrt (1 + (0 : Fin 3 → ℝ) ⬝ᵥ (0 : Fin 3 → ℝ)) := rfl
    rw [h0]
    simp
  have hz : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4), (M *ᵥ shellVec 0) k = M k 0 := by
    intro M k
    rw [mulVec_shellVec]
    simp [homega0]
  have hTv0 : omega (Tv Λ2 0) = Λ2 0 0 := by
    rw [omega_Tv_eq_t0 hL2 hu2 ht2 0, homega0]
    simp
  have hshellL : Λ2 *ᵥ shellVec 0 = shellVec (Tv Λ2 0) := by
    funext m
    refine Fin.cases ?_ (fun i => ?_) m
    · rw [hz]
      simp only [shellVec, Fin.cons_zero]
      rw [hTv0]
    · rw [hz]
      simp only [shellVec, Fin.cons_succ]
      rw [show Tv Λ2 0 i = (Λ2 *ᵥ shellVec 0) i.succ from rfl, hz]
  have h1 : (Λ1 * Λ2) *ᵥ shellVec 0 = Λ1 *ᵥ (Λ2 *ᵥ shellVec 0) := by
    rw [Matrix.mulVec_mulVec]
  have h2 : (Λ1 * Λ2) 0 0 = ((Λ1 * Λ2) *ᵥ shellVec 0) 0 := (hz (Λ1 * Λ2) 0).symm
  have h3 : (Λ1 * Λ2) *ᵥ shellVec 0 = Λ1 *ᵥ shellVec (Tv Λ2 0) := by
    rw [h1, ← hshellL]
  rw [h2, h3, mulVec_shellVec]
  exact t0_pos hL1 hu1 ht1 (Tv Λ2 0)

theorem wightRep_id :
    wightRep DMYangMills.PoincareGroup.id = ContinuousLinearMap.id ℂ YMHilb := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [wightRep_apply]
  have htr : DMYangMills.toCoords DMYangMills.PoincareGroup.id.translation
      = (0 : Fin 4 → ℝ) := by
    show DMYangMills.toCoords (DMYangMills.vec4 0 0 0 0) = _
    rw [toCoords_vec4]
    funext i
    exact zero_vec4 i
  show Ufock (DMYangMills.toCoords DMYangMills.PoincareGroup.id.translation)
    DMYangMills.PoincareGroup.id.lorentz _ _ _ _ ψ = ψ
  rw [htr]
  exact Ufock_id ψ

theorem wightRep_mul (g1 g2 g3 : DMYangMills.PoincareGroup)
    (h : DMYangMills.PoincareGroup.IsProduct g1 g2 g3) :
    wightRep g3 = (wightRep g1).comp (wightRep g2) := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [ContinuousLinearMap.comp_apply]
  have hLm := lorentz_mul_good
    (by rw [eta_eq_minkowskiMetric]; exact g1.preserves_metric)
    (by rw [eta_eq_minkowskiMetric]; exact g2.preserves_metric)
  have hum := lorentz_mul_det
    (by rw [g1.is_proper]; exact isUnit_one)
    (by rw [g2.is_proper]; exact isUnit_one)
  have hdm : (g1.lorentz * g2.lorentz).det = 1 := by
    rw [Matrix.det_mul, g1.is_proper, g2.is_proper, mul_one]
  have htm := lorentz_mul_t00
    (by rw [eta_eq_minkowskiMetric]; exact g1.preserves_metric)
    (by rw [g1.is_proper]; exact isUnit_one)
    (lt_of_lt_of_le zero_lt_one g1.is_orthochronous)
    (by rw [eta_eq_minkowskiMetric]; exact g2.preserves_metric)
    (by rw [g2.is_proper]; exact isUnit_one)
    (lt_of_lt_of_le zero_lt_one g2.is_orthochronous)
  have htr3 : DMYangMills.toCoords g3.translation
      = DMYangMills.toCoords g1.translation
        + g1.lorentz *ᵥ DMYangMills.toCoords g2.translation := by
    rw [h.1, toCoords_euclideanTransform']
  have hstep := Ufock_congr (DMYangMills.toCoords g3.translation)
    (by rw [eta_eq_minkowskiMetric]; exact g3.preserves_metric)
    (by rw [g3.is_proper]; exact isUnit_one) g3.is_proper
    (lt_of_lt_of_le zero_lt_one g3.is_orthochronous)
    hLm hum hdm htm h.2 ψ
  rw [wightRep_apply, wightRep_apply, wightRep_apply]
  calc Ufock (DMYangMills.toCoords g3.translation) g3.lorentz
        (by rw [eta_eq_minkowskiMetric]; exact g3.preserves_metric)
        (by rw [g3.is_proper]; exact isUnit_one) g3.is_proper
        (lt_of_lt_of_le zero_lt_one g3.is_orthochronous) ψ
      = Ufock (DMYangMills.toCoords g3.translation) (g1.lorentz * g2.lorentz)
          hLm hum hdm htm ψ := hstep
    _ = Ufock (DMYangMills.toCoords g1.translation
          + g1.lorentz *ᵥ DMYangMills.toCoords g2.translation)
          (g1.lorentz * g2.lorentz) hLm hum hdm htm ψ := by rw [htr3]
    _ = Ufock (DMYangMills.toCoords g1.translation) g1.lorentz
          (by rw [eta_eq_minkowskiMetric]; exact g1.preserves_metric)
          (by rw [g1.is_proper]; exact isUnit_one) g1.is_proper
          (lt_of_lt_of_le zero_lt_one g1.is_orthochronous)
          (Ufock (DMYangMills.toCoords g2.translation) g2.lorentz
            (by rw [eta_eq_minkowskiMetric]; exact g2.preserves_metric)
            (by rw [g2.is_proper]; exact isUnit_one) g2.is_proper
            (lt_of_lt_of_le zero_lt_one g2.is_orthochronous) ψ) :=
          (Ufock_mul (DMYangMills.toCoords g1.translation)
            (DMYangMills.toCoords g2.translation) g1.lorentz g2.lorentz
            (by rw [eta_eq_minkowskiMetric]; exact g1.preserves_metric)
            (by rw [g1.is_proper]; exact isUnit_one) g1.is_proper
            (lt_of_lt_of_le zero_lt_one g1.is_orthochronous)
            (by rw [eta_eq_minkowskiMetric]; exact g2.preserves_metric)
            (by rw [g2.is_proper]; exact isUnit_one) g2.is_proper
            (lt_of_lt_of_le zero_lt_one g2.is_orthochronous)
            hLm hum hdm htm ψ).symm

theorem wightRep_unitary (g : DMYangMills.PoincareGroup) (ψ φ : YMHilb) :
    (inner ℂ (wightRep g ψ) (wightRep g φ) : ℂ) = (inner ℂ ψ φ : ℂ) := by
  rw [wightRep_apply, wightRep_apply]
  exact LinearIsometryEquiv.inner_map_map _ _ _

theorem wightRep_vacuum (g : DMYangMills.PoincareGroup) :
    wightRep g vacuumF = vacuumF := by
  rw [wightRep_apply]
  exact Ufock_vacuum (DMYangMills.toCoords g.translation) g.lorentz
    (by rw [eta_eq_minkowskiMetric]; exact g.preserves_metric)
    (by rw [g.is_proper]; exact isUnit_one) g.is_proper
    (lt_of_lt_of_le zero_lt_one g.is_orthochronous)

theorem wightRep_domain_invariant (g : DMYangMills.PoincareGroup) (ψ : genDomain) :
    wightRep g (ψ : YMHilb) ∈ genDomain := by
  show genDomProp (wightRep g (ψ : YMHilb))
  rw [wightRep_apply]
  exact genDomProp_Ufock
    (by rw [eta_eq_minkowskiMetric]; exact g.preserves_metric)
    (by rw [g.is_proper]; exact isUnit_one) g.is_proper
    (lt_of_lt_of_le zero_lt_one g.is_orthochronous)
    (DMYangMills.toCoords g.translation) ψ.1 ψ.2

/-! ## §4 Stone generator laws. -/

theorem wightRep_time_generator (ψ : genDomain) :
    HasDerivAt (fun t : ℝ => wightRep
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.vec4 t 0 0 0)) (ψ : YMHilb))
      ((-Complex.I : ℂ) • (ymHamiltonian ψ : YMHilb)) 0 := by
  have hfun : (fun t : ℝ => wightRep
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.vec4 t 0 0 0)) (ψ : YMHilb))
      = fun t : ℝ => (Ufock (YM.timeVec t) (1 : Matrix (Fin 4) (Fin 4) ℝ) oneLor oneUnit
          Matrix.det_one (by simp)) (ψ : YMHilb) := by
    funext t
    show wightRep (DMYangMills.PoincareGroup.ofTranslation
          (DMYangMills.vec4 t 0 0 0)) (ψ : YMHilb)
        = (Ufock (YM.timeVec t) (1 : Matrix (Fin 4) (Fin 4) ℝ) oneLor oneUnit
            Matrix.det_one (by simp)) (ψ : YMHilb)
    rw [wightRep_apply]
    show Ufock (DMYangMills.toCoords
          (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.vec4 t 0 0 0)).translation)
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.vec4 t 0 0 0)).lorentz _ _ _ _
        (ψ : YMHilb) = _
    rw [show (DMYangMills.PoincareGroup.ofTranslation
          (DMYangMills.vec4 t 0 0 0)).translation
        = DMYangMills.vec4 t 0 0 0 from rfl, toCoords_vec4_eq_timeVec]
    exact rfl
  rw [hfun]
  exact ymHamiltonian_hasDerivAt ψ

theorem wightRep_spatial_generator (i : Fin 3) (ψ : genDomain) :
    HasDerivAt (fun s : ℝ => wightRep
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.spatialVec i s)) (ψ : YMHilb))
      ((Complex.I : ℂ) • (ymMomentum i ψ : YMHilb)) 0 := by
  have hfun : (fun s : ℝ => wightRep
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.spatialVec i s)) (ψ : YMHilb))
      = fun s : ℝ => (Ufock (YM.spatialVec i s) (1 : Matrix (Fin 4) (Fin 4) ℝ) oneLor oneUnit
          Matrix.det_one (by simp)) (ψ : YMHilb) := by
    funext s
    show wightRep (DMYangMills.PoincareGroup.ofTranslation
          (DMYangMills.spatialVec i s)) (ψ : YMHilb)
        = (Ufock (YM.spatialVec i s) (1 : Matrix (Fin 4) (Fin 4) ℝ) oneLor oneUnit
            Matrix.det_one (by simp)) (ψ : YMHilb)
    rw [wightRep_apply]
    show Ufock (DMYangMills.toCoords
          (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.spatialVec i s)).translation)
        (DMYangMills.PoincareGroup.ofTranslation (DMYangMills.spatialVec i s)).lorentz _ _ _ _
        (ψ : YMHilb) = _
    rw [show (DMYangMills.PoincareGroup.ofTranslation
          (DMYangMills.spatialVec i s)).translation
        = DMYangMills.spatialVec i s from rfl, toCoords_dmSpatialVec]
    exact rfl
  rw [hfun]
  exact ymMomentum_hasDerivAt i ψ

end Judge.WightFockRep
