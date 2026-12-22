module

import Judge.DeepMindSUNLie

namespace Judge.DeepMindSUNONB

open Matrix BigOperators Judge.DeepMindSUNLie ComplexConjugate Complex
open scoped Topology InnerProductSpace

variable (N : ℕ) [DecidableEq (Fin N)] [Fact (2 ≤ N)]

/-- Type synonym for `su(N)` carrying the Frobenius-type inner product structure,
kept separate from the operator-norm structure on `su(N)`. -/
def suNIP (N : ℕ) [DecidableEq (Fin N)] : Type := suN N

namespace suNIP

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : AddCommGroup (suNIP N) :=
  inferInstanceAs (AddCommGroup (suN N))

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : Module ℝ (suNIP N) :=
  inferInstanceAs (Module ℝ (suN N))

instance (N : ℕ) [DecidableEq (Fin N)] : TopologicalSpace (suNIP N) :=
  inferInstanceAs (TopologicalSpace (suN N))

instance (N : ℕ) [DecidableEq (Fin N)] : IsTopologicalAddGroup (suNIP N) :=
  inferInstanceAs (IsTopologicalAddGroup (suN N))

instance (N : ℕ) [DecidableEq (Fin N)] : ContinuousConstSMul ℝ (suNIP N) :=
  inferInstanceAs (ContinuousConstSMul ℝ (suN N))

noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : FiniteDimensional ℝ (suNIP N) :=
  inferInstanceAs (FiniteDimensional ℝ (suN N))

/-- The real inner product space structure on the synonym induced by `suNInner`. -/
noncomputable def innerCore (N : ℕ) [DecidableEq (Fin N)] :
    InnerProductSpace.Core ℝ (suNIP N) where
  inner X Y := suNInner N X Y
  conj_inner_symm X Y := by
    show conj (suNInner N Y X) = suNInner N X Y
    rw [suNInner_symm]
    simp
  re_inner_nonneg X := by
    show 0 ≤ re (suNInner N X X)
    rw [suNInner_self N X]
    simp only [Complex.ofReal_re]
    exact mul_nonneg two_pos.le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg (X.1 i j))
  add_left X Y Z := by
    show suNInner N (X + Y) Z = suNInner N X Z + suNInner N Y Z
    exact DFunLike.congr_fun (map_add (suNInner N) X Y) Z
  smul_left X Y r := by
    simpa using DFunLike.congr_fun (map_smul (suNInner N) r X) Y
  definite X h := by
    rw [suNInner_self N X] at h
    have h2 : (∑ i, ∑ j, Complex.normSq (X.1 i j) : ℝ) = 0 := by linarith
    have hz : ∀ i j, Complex.normSq (X.1 i j) = 0 := by
      intro i j
      have h3 : Complex.normSq (X.1 i j) ≤ ∑ i', ∑ j', Complex.normSq (X.1 i' j') := by
        calc Complex.normSq (X.1 i j) ≤ ∑ j', Complex.normSq (X.1 i j') :=
              Finset.single_le_sum (f := fun j' : Fin N => Complex.normSq (X.1 i j'))
                (fun j' _ => Complex.normSq_nonneg (X.1 i j')) (Finset.mem_univ j)
          _ ≤ ∑ i', ∑ j', Complex.normSq (X.1 i' j') :=
              Finset.single_le_sum (f := fun i' : Fin N =>
                  ∑ j', Complex.normSq (X.1 i' j'))
                (fun i' _ => Finset.sum_nonneg fun j' _ =>
                  Complex.normSq_nonneg (X.1 i' j')) (Finset.mem_univ i)
      exact le_antisymm (le_trans h3 h2.le) (Complex.normSq_nonneg _)
    exact Subtype.ext (Matrix.ext fun i j => by
      simpa using (Complex.normSq_eq_zero).mp (hz i j))

theorem continuous_inner_self (N : ℕ) [DecidableEq (Fin N)] :
    Continuous (fun X : suNIP N => suNInner N X X) := by
  have hsub : Continuous (fun X : suNIP N => (X.1 : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_subtype_val
  have hentry : ∀ i j, Continuous (fun X : suNIP N => Complex.normSq (X.1 i j)) := fun i j =>
    Complex.continuous_normSq.comp ((continuous_apply j).comp ((continuous_apply i).comp hsub))
  have hsum : Continuous (fun X : suNIP N => ∑ i, ∑ j, Complex.normSq (X.1 i j)) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => hentry i j
  have hfun : (fun X : suNIP N => suNInner N X X)
      = fun X : suNIP N => (2 : ℝ) * ∑ i, ∑ j, Complex.normSq (X.1 i j) :=
    funext fun X => suNInner_self N X
  rw [hfun]
  exact continuous_const.mul hsum

theorem continuousAt_innerCore_self (N : ℕ) [DecidableEq (Fin N)] :
    ContinuousAt (fun v : suNIP N => (innerCore N).inner v v) 0 :=
  (continuous_inner_self N).continuousAt

/-- Every neighborhood of `0` in `su(N)` contains an entry box. -/
theorem exists_box_subset (N : ℕ) [DecidableEq (Fin N)] (V : Set (suNIP N))
    (hV : V ∈ nhds (0 : suNIP N)) :
    ∃ δ > 0, ∀ v : suNIP N, (∀ i j, dist (v.1 i j) (0 : ℂ) < δ) → v ∈ V := by
  obtain ⟨O, hOV, hOopen, h0⟩ := mem_nhds_iff.mp hV
  obtain ⟨W, hWopen, hWdef⟩ := isOpen_induced_iff.mp hOopen
  letI pm : PseudoMetricSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (PseudoMetricSpace (Fin N → Fin N → ℂ))
  have hWopen' : IsOpen[pm.toUniformSpace.toTopologicalSpace] W := hWopen
  have h0m : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ W := by
    have h0' : Subtype.val (0 : suNIP N) ∈ W := by
      rw [← hWdef] at h0
      exact h0
    exact h0'
  obtain ⟨δ, hδ, hball⟩ := (Metric.isOpen_iff.mp hWopen') 0 h0m
  refine ⟨δ, hδ, fun v hv => hOV ?_⟩
  have hvm : dist (v.1 : Matrix (Fin N) (Fin N) ℂ) 0 < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    exact hv i j
  have hvin : v.1 ∈ W := hball (Metric.mem_ball.mp hvm)
  have hO : v ∈ O := by rw [← hWdef]; simpa using hvin
  exact hO

theorem re_innerCore_self (N : ℕ) [DecidableEq (Fin N)] (v : suNIP N) :
    re ((innerCore N).inner v v) = 2 * ∑ i, ∑ j, Complex.normSq (v.1 i j) := by
  show re (suNInner N v v) = _
  rw [suNInner_self N v]
  simp

theorem isVonNBounded_unitBall (N : ℕ) [DecidableEq (Fin N)] :
    Bornology.IsVonNBounded ℝ {v : suNIP N | re ((innerCore N).inner v v) < 1} := by
  intro V hV
  obtain ⟨δ, hδ, hδV⟩ := exists_box_subset N V hV
  have hcpos : 0 < Real.sqrt (1 / 2) := by positivity
  have hRpos : (0 : ℝ) < Real.sqrt (1 / 2) / δ + 1 :=
    add_pos (div_pos hcpos hδ) one_pos
  refine (eventually_cobounded_le_norm (E := ℝ)
    (Real.sqrt (1 / 2) / δ + 1)).mono fun a ha => ?_
  have hanorm : Real.sqrt (1 / 2) / δ + 1 ≤ |a| := by
    simpa only [Real.norm_eq_abs] using ha
  have hane : (a : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < |a| := lt_of_lt_of_le hRpos hanorm
    intro h0
    rw [h0] at hpos
    simpa using hpos
  intro v hv
  have hv1 : 2 * ∑ i, ∑ j, Complex.normSq (v.1 i j) < 1 := by
    rw [← re_innerCore_self N v]
    exact hv
  have hsum : (∑ i, ∑ j, Complex.normSq (v.1 i j) : ℝ) < 1 / 2 := by linarith
  have hnb : ∀ i j, ‖v.1 i j‖ < Real.sqrt (1 / 2) := by
    intro i j
    have h1 : Complex.normSq (v.1 i j) ≤ ∑ i', ∑ j', Complex.normSq (v.1 i' j') := by
      calc Complex.normSq (v.1 i j) ≤ ∑ j', Complex.normSq (v.1 i j') :=
            Finset.single_le_sum (f := fun j' : Fin N => Complex.normSq (v.1 i j'))
              (fun j' _ => Complex.normSq_nonneg (v.1 i j')) (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', Complex.normSq (v.1 i' j') :=
            Finset.single_le_sum (f := fun i' : Fin N =>
                ∑ j', Complex.normSq (v.1 i' j'))
              (fun i' _ => Finset.sum_nonneg fun j' _ =>
                Complex.normSq_nonneg (v.1 i' j')) (Finset.mem_univ i)
    have h2 : ‖v.1 i j‖ ^ 2 < 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    have h3 : ‖v.1 i j‖ = Real.sqrt (‖v.1 i j‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h3]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
  refine Set.mem_smul_set.mpr ⟨a⁻¹ • v, ?_, smul_inv_smul₀ hane v⟩
  refine hδV (a⁻¹ • v) fun i j => ?_
  have h0d : ∀ z : ℂ, dist z (0 : ℂ) = ‖z‖ := fun z => by rw [dist_eq_norm, sub_zero]
  have hcoe : ((a⁻¹ : ℝ) • v : suNIP N).1 i j = (a⁻¹ : ℝ) • (v.1 i j) := by
    rw [Submodule.coe_smul]; rfl
  rw [h0d, hcoe, norm_smul, Real.norm_eq_abs, abs_inv]
  have h1 : |a|⁻¹ * ‖v.1 i j‖ < |a|⁻¹ * Real.sqrt (1 / 2) :=
    mul_lt_mul_of_pos_left (hnb i j) (inv_pos.mpr
      (lt_of_lt_of_le hRpos hanorm))
  have h2 : |a|⁻¹ * Real.sqrt (1 / 2) < δ := by
    rw [inv_mul_eq_div, div_lt_iff₀ (lt_of_lt_of_le hRpos hanorm)]
    have h3 : δ * (Real.sqrt (1 / 2) / δ + 1) ≤ δ * |a| :=
      mul_le_mul_of_nonneg_left hanorm hδ.le
    have h4 : Real.sqrt (1 / 2) < δ * (Real.sqrt (1 / 2) / δ + 1) := by
      field_simp
      linarith
    linarith
  exact lt_trans h1 h2

/-- The normed group structure on the synonym, induced by the inner form. -/
noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : NormedAddCommGroup (suNIP N) :=
  (innerCore N).toNormedAddCommGroupOfTopology
    (continuousAt_innerCore_self N) (isVonNBounded_unitBall N)

/-- The inner product space structure on the synonym. -/
noncomputable instance (N : ℕ) [DecidableEq (Fin N)] : InnerProductSpace ℝ (suNIP N) :=
  InnerProductSpace.ofCoreOfTopology (innerCore N)
    (continuousAt_innerCore_self N) (isVonNBounded_unitBall N)

/-- The inner form of the synonym structure is `suNInner`. -/
theorem inner_eq (N : ℕ) [DecidableEq (Fin N)] (x y : suNIP N) :
    ⟪x, y⟫_ℝ = suNInner N x y := rfl

/-- A standard orthonormal basis of the synonym, indexed by `Fin (finrank)`. -/
noncomputable def stdONB (N : ℕ) [DecidableEq (Fin N)] :
    OrthonormalBasis (Fin (Module.finrank ℝ (suNIP N))) ℝ (suNIP N) :=
  stdOrthonormalBasis ℝ (suNIP N)

/-- The orthonormal expansion in the `suNInner` form. -/
theorem expansion (N : ℕ) [DecidableEq (Fin N)] (X : suNIP N) :
    ∑ i, suNInner N (stdONB N i) X • stdONB N i = X := by
  have h := (stdONB N).sum_repr' X
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => by rw [inner_eq]

end suNIP

/-- The orthonormal expansion of any `X ∈ su(N)` in the `suNInner` form,
with basis vectors indexed by `Fin (finrank ℝ (su(N)))`. -/
theorem suN_expansion (N : ℕ) [DecidableEq (Fin N)] [Fact (2 ≤ N)] (X : suN N) :
    ∑ i, suNInner N (suNIP.stdONB N i) X • suNIP.stdONB N i = X :=
  suNIP.expansion N X

/-- The basis is orthonormal for `suNInner`. -/
theorem suNStdONB_orthonormal (N : ℕ) [DecidableEq (Fin N)] [Fact (2 ≤ N)] :
    Orthonormal ℝ (fun i : Fin (Module.finrank ℝ (suN N)) => (suNIP.stdONB N i : suN N)) :=
  (suNIP.stdONB N).orthonormal

end Judge.DeepMindSUNONB
