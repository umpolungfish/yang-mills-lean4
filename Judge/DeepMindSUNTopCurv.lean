module

/-
Copyright (c) 2026. All rights reserved.
-/
import Judge.DeepMindSUNCurv

/-!
# Top-homogeneous-block restriction of the SU(N) UV quadratic form

The separating quadratic form `suNQuadForm` sums squared coefficient norms over
the whole monomial support. The top-block variant `suNTopQuadForm` restricts the
sum to the monomials realizing the weighted degree `suNClassicalDimObs N P`.
For nonzero observables the top block is nonempty, so positivity and the
`‖c‖²`-homogeneity are preserved; on the homogeneous observable `suNTrFSq N`
(every monomial of which has weighted degree 4) the two forms agree exactly, so
the normalized UV coefficient keeps the perturbative value
`48 * dim_gauge / π⁴` on `tr_F_sq`.
-/

namespace Judge.SUNTopCurv

open MvPolynomial Judge.DeepMindSUNLie Judge.DeepMindSUNCurv Judge.DeepMindCurvCoord DMYangMills

variable (N : ℕ) [Fact (2 ≤ N)]

/-! ### Weight shells for the curvature components -/

/-- A coefficient vanishes off a weight shell. -/
private theorem coeff_eq_zero_of_wtE_ne {n : ℕ} (p : CoordPoly n) (k : ℕ)
    (h : ∀ j ∈ p.support, wtE j = k) {j : Jet n →₀ ℕ} (hj : wtE j ≠ k) :
    MvPolynomial.coeff j p = 0 := by
  by_contra hc
  exact hj (h j ((MvPolynomial.mem_support_iff).mpr hc))

/-- The coordinate monomial family of `A_ν Y` lives in the weight-1 shell. -/
private theorem wtE_shell_AcoordL (ν : Fin 4) (Y : suN N) (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ (AcoordL N ν Y).support) : wtE j = 1 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j (AcoordL N ν Y) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  rw [AcoordL_apply] at hcoeff
  simp only [coeff_sum' (suNGaugeRank N) j] at hcoeff
  obtain ⟨a, ha⟩ : ∃ a : Fin (suNGaugeRank N),
      MvPolynomial.coeff j ((((suNBasis N).repr Y a : ℝ) : ℂ) •
        (MvPolynomial.X (ν, a, (0 : Fin 4 → ℕ)) : CoordPoly (suNGaugeRank N))) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hcoeff (Finset.sum_eq_zero fun a _ => hz a)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X'] at ha
  split_ifs at ha with heq
  · exact hne (by rw [← heq]; exact wtE_single_zero N ν a)
  · exact absurd ha (by rw [mul_zero]; simp)

/-- The coordinate monomial family of `∂_μ A_ν (Y)` lives in the weight-2 shell. -/
private theorem wtE_shell_deriv (μ ν : Fin 4) (Y : suN N)
    (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ (suNDeriv N μ (AcoordL N ν) Y).support) : wtE j = 2 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j (suNDeriv N μ (AcoordL N ν) Y) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  have hexp : (suNDeriv N μ (AcoordL N ν) Y : CoordPoly (suNGaugeRank N))
      = ∑ a, (((suNBasis N).repr Y a : ℝ) : ℂ) •
        MvPolynomial.X (ν, a, shiftJet μ 0) := by
    show coordDeriv μ (AcoordL N ν Y) = _
    rw [AcoordL_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, coordDeriv_jet]
  rw [hexp] at hcoeff
  simp only [coeff_sum' (suNGaugeRank N) j] at hcoeff
  obtain ⟨a, ha⟩ : ∃ a : Fin (suNGaugeRank N),
      MvPolynomial.coeff j ((((suNBasis N).repr Y a : ℝ) : ℂ) •
        (MvPolynomial.X (ν, a, shiftJet μ 0) : CoordPoly (suNGaugeRank N))) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hcoeff (Finset.sum_eq_zero fun a _ => hz a)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X'] at ha
  split_ifs at ha with heq
  · exact hne (by rw [← heq]; exact wtE_shift_single N μ ν a)
  · exact absurd ha (by rw [mul_zero]; simp)

/-- The coordinate monomial family of the gauge bracket `[A_μ, A_ν] (Y)` lives in
the weight-2 shell. -/
private theorem wtE_shell_brk (μ ν : Fin 4) (Y : suN N)
    (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ ((suNBrk N (AcoordL N μ) (AcoordL N ν)) Y).support) : wtE j = 2 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j
      ((suNBrk N (AcoordL N μ) (AcoordL N ν)) Y) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  rw [suNBrk_apply N (AcoordL N μ) (AcoordL N ν) Y] at hcoeff
  simp only [coeff_sum' (suNGaugeRank N) j] at hcoeff
  obtain ⟨i, i', ha⟩ : ∃ i i' : Fin (suNGaugeRank N),
      MvPolynomial.coeff j ((((suNInner N Y ⁅suNE N i, suNE N i'⁆ : ℝ) : ℂ)) •
        ((AcoordL N μ (suNE N i)) * (AcoordL N ν (suNE N i')))) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hcoeff (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun i' _ => hz i i')
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_mul] at ha
  obtain ⟨x, hx, hterm⟩ : ∃ x ∈ Finset.antidiagonal j,
      MvPolynomial.coeff x.1 (AcoordL N μ (suNE N i)) *
        MvPolynomial.coeff x.2 (AcoordL N ν (suNE N i')) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact ha (by rw [Finset.sum_eq_zero hz, mul_zero])
  have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ∈ (AcoordL N μ (suNE N i)).support :=
    (MvPolynomial.mem_support_iff).mpr (fun h => hterm (by simp [h]))
  have hx2 : x.2 ∈ (AcoordL N ν (suNE N i')).support :=
    (MvPolynomial.mem_support_iff).mpr (fun h => hterm (by simp [h]))
  refine hne (by rw [← hxsum, wtE_add, wtE_shell_AcoordL N μ _ x.1 hx1,
    wtE_shell_AcoordL N ν _ x.2 hx2])

/-- The curvature components of `AcoordL` live in the weight-2 shell. -/
private theorem wtE_shell_F0 (μ ν : Fin 4) (Y : suN N) (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ ((suNF0 N (AcoordL N) μ ν) Y).support) : wtE j = 2 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j ((suNF0 N (AcoordL N) μ ν) Y) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  have hunfold : (suNF0 N (AcoordL N) μ ν) Y
      = (suNDeriv N μ (AcoordL N ν)) Y - (suNDeriv N ν (AcoordL N μ)) Y
        + (suNBrk N (AcoordL N μ) (AcoordL N ν)) Y := rfl
  rw [hunfold, MvPolynomial.coeff_add, MvPolynomial.coeff_sub] at hcoeff
  have e1 : MvPolynomial.coeff j ((suNDeriv N μ (AcoordL N ν)) Y) = 0 :=
    coeff_eq_zero_of_wtE_ne _ 2 (fun k hk => wtE_shell_deriv N μ ν Y k hk) hne
  have e2 : MvPolynomial.coeff j ((suNDeriv N ν (AcoordL N μ)) Y) = 0 :=
    coeff_eq_zero_of_wtE_ne _ 2 (fun k hk => wtE_shell_deriv N ν μ Y k hk) hne
  have e3 : MvPolynomial.coeff j ((suNBrk N (AcoordL N μ) (AcoordL N ν)) Y) = 0 :=
    coeff_eq_zero_of_wtE_ne _ 2 (fun k hk => wtE_shell_brk N μ ν Y k hk) hne
  rw [e1, e2, e3] at hcoeff
  simp at hcoeff

/-- The trace pairing of a curvature component with itself lives in the
weight-4 shell. -/
private theorem wtE_shell_tracePair (μ ν : Fin 4) (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ (suNTracePair N (suNF0 N (AcoordL N) μ ν)
      (suNF0 N (AcoordL N) μ ν)).support) : wtE j = 4 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j
      (suNTracePair N (suNF0 N (AcoordL N) μ ν) (suNF0 N (AcoordL N) μ ν)) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  rw [show (suNTracePair N (suNF0 N (AcoordL N) μ ν)
      (suNF0 N (AcoordL N) μ ν) : CoordPoly (suNGaugeRank N))
      = ∑ i : Fin (suNGaugeRank N),
        ((suNF0 N (AcoordL N) μ ν) (suNE N i)) *
          ((suNF0 N (AcoordL N) μ ν) (suNE N i)) from rfl] at hcoeff
  simp only [coeff_sum' (suNGaugeRank N) j] at hcoeff
  obtain ⟨i, ha⟩ : ∃ i : Fin (suNGaugeRank N),
      MvPolynomial.coeff j (((suNF0 N (AcoordL N) μ ν) (suNE N i)) *
        ((suNF0 N (AcoordL N) μ ν) (suNE N i))) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hcoeff (Finset.sum_eq_zero fun i _ => hz i)
  rw [MvPolynomial.coeff_mul] at ha
  obtain ⟨x, hx, hterm⟩ : ∃ x ∈ Finset.antidiagonal j,
      MvPolynomial.coeff x.1 ((suNF0 N (AcoordL N) μ ν) (suNE N i)) *
        MvPolynomial.coeff x.2 ((suNF0 N (AcoordL N) μ ν) (suNE N i)) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact ha (Finset.sum_eq_zero hz)
  have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ∈ ((suNF0 N (AcoordL N) μ ν) (suNE N i)).support :=
    (MvPolynomial.mem_support_iff).mpr (fun h => hterm (by simp [h]))
  have hx2 : x.2 ∈ ((suNF0 N (AcoordL N) μ ν) (suNE N i)).support :=
    (MvPolynomial.mem_support_iff).mpr (fun h => hterm (by simp [h]))
  refine hne (by rw [← hxsum, wtE_add, wtE_shell_F0 N μ ν _ x.1 hx1,
    wtE_shell_F0 N μ ν _ x.2 hx2])

/-- The squared trace pairing lives in the weight-4 shell. -/
private theorem wtE_shell_trFSq (j : Jet (suNGaugeRank N) →₀ ℕ)
    (hj : j ∈ (suNTrFSq N : suNPoly N).support) : wtE j = 4 := by
  by_contra hne
  have hcoeff : MvPolynomial.coeff j (suNTrFSq N : suNPoly N) ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp hj
  rw [suNTrFSq_val N] at hcoeff
  simp only [coeff_sum' (suNGaugeRank N) j] at hcoeff
  obtain ⟨μ, ν, ha⟩ : ∃ μ ν : Fin 4,
      MvPolynomial.coeff j ((((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) •
        suNTracePair N (suNF0 N (AcoordL N) μ ν)
          (suNF0 N (AcoordL N) μ ν)) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hcoeff (Finset.sum_eq_zero fun μ _ =>
      Finset.sum_eq_zero fun ν _ => hz μ ν)
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at ha
  by_cases hc : (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ)) = 0
  · exact absurd ha (by simp [hc])
  · have hpair : MvPolynomial.coeff j (suNTracePair N (suNF0 N (AcoordL N) μ ν)
        (suNF0 N (AcoordL N) μ ν)) ≠ 0 := by
      by_contra hz
      exact ha (by rw [hz, mul_zero])
    have hsup : j ∈ (suNTracePair N (suNF0 N (AcoordL N) μ ν)
        (suNF0 N (AcoordL N) μ ν)).support :=
      (MvPolynomial.mem_support_iff).mpr hpair
    exact hne (wtE_shell_tracePair N μ ν j hsup)

/-! ### The top-block quadratic form -/

/-- Every nonzero coordinate polynomial has a monomial realizing its weighted
degree. -/
private theorem exists_wtE_eq_classicalDim {n : ℕ} {p : CoordPoly n} (hp : p ≠ 0) :
    ∃ j ∈ p.support, wtE j = classicalDim n p := by
  have hsup : p.support.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr ?_
    intro hempty
    refine hp ?_
    rw [MvPolynomial.as_sum p, hempty]
    simp
  obtain ⟨j₀, hj₀mem, hj₀sup⟩ :=
    Finset.exists_mem_eq_sup p.support hsup (fun β => wtE β)
  exact ⟨j₀, hj₀mem, hj₀sup.symm⟩

/-- Top-degree restriction of the separating quadratic form on `suNObs N`. -/
noncomputable def suNTopQuadForm (P : suNObs N) : ℝ :=
  ∑ j ∈ (P.val.support).filter (fun j => wtE j = suNClassicalDimObs N P),
    ‖P.val.coeff j‖ ^ 2

theorem suNTopQuadForm_pos (P : suNObs N) (hP : P ≠ 0) : 0 < suNTopQuadForm N P := by
  have hval : P.val ≠ 0 := fun h => hP (Subtype.ext h)
  obtain ⟨j₀, hj₀s, hj₀w⟩ := exists_wtE_eq_classicalDim hval
  have hcoeff : P.val.coeff j₀ ≠ 0 := (MvPolynomial.mem_support_iff).mp hj₀s
  have hterm : 0 < ‖P.val.coeff j₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcoeff) 2
  have hmem : j₀ ∈ (P.val.support).filter (fun j => wtE j = suNClassicalDimObs N P) :=
    Finset.mem_filter.mpr ⟨hj₀s, hj₀w⟩
  have hle := Finset.single_le_sum
    (f := fun i : Jet (suNGaugeRank N) →₀ ℕ => ‖P.val.coeff i‖ ^ 2)
    (fun i _ => pow_nonneg (norm_nonneg _) 2) hmem
  unfold suNTopQuadForm
  exact lt_of_lt_of_le hterm hle

theorem suNTopQuadForm_trFSq : suNTopQuadForm N (suNTrFSq N) = suNQuadForm N (suNTrFSq N) := by
  have hdim : suNClassicalDimObs N (suNTrFSq N) = 4 := suNTrFSq_dim_obs N
  have hfilter : ((suNTrFSq N : suNPoly N).support).filter
      (fun j => wtE j = suNClassicalDimObs N (suNTrFSq N))
      = (suNTrFSq N : suNPoly N).support := by
    refine Finset.filter_eq_self.mpr fun j hj => ?_
    rw [hdim]
    exact wtE_shell_trFSq N j hj
  unfold suNTopQuadForm
  rw [hfilter]
  simp only [suNQuadForm]

theorem suNTopQuadForm_smul (c : ℂ) (P : suNObs N) :
    suNTopQuadForm N (c • P) = ‖c‖ ^ 2 * suNTopQuadForm N P := by
  by_cases hc : c = 0
  · subst hc
    have hval : (((0 : ℂ) • P : suNObs N) : suNPoly N) = (0 : suNPoly N) := by
      rw [Subalgebra.coe_smul, zero_smul]
    unfold suNTopQuadForm
    rw [hval, MvPolynomial.support_zero]
    simp
  · have hcoe : ((c • P : suNObs N) : suNPoly N) = c • P.val :=
      Subalgebra.coe_smul (suNObs N) c P
    have hdim : suNClassicalDimObs N (c • P) = suNClassicalDimObs N P := by
      show classicalDim (suNGaugeRank N) ((c • P : suNObs N) : suNPoly N)
        = classicalDim (suNGaugeRank N) (P.val : suNPoly N)
      rw [hcoe, classicalDim_smul (suNGaugeRank N) hc]
    unfold suNTopQuadForm
    rw [hcoe, MvPolynomial.support_smul_eq hc, hdim]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (Eq.symm (Finset.mul_sum _ _ _))
    rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul]
    ring

/-! ### The top-block UV coefficient and the record -/

/-- The homogeneity-fixed top-block UV coefficient: `48 * dim(g) / π⁴` times the
top-block quadratic form normalized by its value on `tr_F_sq`. Since every
monomial of `tr_F_sq` has weighted degree 4, the normalization agrees with the
full-form one, so the value on `tr_F_sq` is exactly the perturbative constant. -/
noncomputable def suNUvCoeffTop (P : suNObs N) : ℝ :=
  ((48 : ℝ) * (Module.finrank ℝ (suN N) : ℝ) / (Real.pi ^ 4)) *
    (suNTopQuadForm N P / suNTopQuadForm N (suNTrFSq N))

theorem suNUvCoeffTop_pos (P : suNObs N) (hP : P ≠ 0) : 0 < suNUvCoeffTop N P := by
  have hK : 0 < ((48 : ℝ) * (Module.finrank ℝ (suN N) : ℝ) / (Real.pi ^ 4)) := by
    refine div_pos (mul_pos (by norm_num) ?_) (pow_pos Real.pi_pos 4)
    have h1 := Judge.DeepMindSUNBundle.suN_finrank_pos N Fact.out
    have h2 : (0 : ℕ) < Module.finrank ℝ (suN N) := by linarith
    exact_mod_cast h2
  exact mul_pos hK (div_pos (suNTopQuadForm_pos N P hP)
    (suNTopQuadForm_pos N (suNTrFSq N) (suNTrFSq_ne_zero N)))

theorem suNUvCoeffTop_tr_F_sq_eq :
    suNUvCoeffTop N (suNTrFSq N)
      = ((48 : ℝ) * (Module.finrank ℝ (suN N) : ℝ)) / (Real.pi ^ 4) := by
  have hq : suNTopQuadForm N (suNTrFSq N) ≠ 0 :=
    ne_of_gt (suNTopQuadForm_pos N (suNTrFSq N) (suNTrFSq_ne_zero N))
  show ((48 : ℝ) * (Module.finrank ℝ (suN N) : ℝ) / (Real.pi ^ 4)) *
    (suNTopQuadForm N (suNTrFSq N) / suNTopQuadForm N (suNTrFSq N)) = _
  rw [div_self hq, mul_one]

/-- The DeepMind record for `SU(N)` with the top-block UV coefficient:
identical to `suNCurvRecordH` except `uv_two_point_coeff`, which is the
top-block-restricted quadratic form `suNUvCoeffTop`. -/
noncomputable def suNCurvRecordTop : CurvaturePolynomialAlgebra (SUN N) :=
  { suNCurvRecordH N with
    uv_two_point_coeff := suNUvCoeffTop N
    uv_two_point_coeff_pos := fun P hP => suNUvCoeffTop_pos N P hP
    uv_two_point_tr_F_sq_eq := suNUvCoeffTop_tr_F_sq_eq N }

end Judge.SUNTopCurv
