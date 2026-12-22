
import Mathlib
import Imscribing.TrilatticeYM.UnconditionalMassGap

/-!
# WeldedCellSeparator: the positive comparison kernel and the FP/EP separator

The sixteen-cell (four sheets of four vertices) rank-three association scheme
underlying the welded finite cell, with its positive comparison kernel
`T_* = (15I + 3A1 + 2A2) / 48`.

Formalizes, with corrections, the synthesis draft's Sections 2.1-2.2 and 3.3:

* Association identities: `A1^2 = 3I + 2A1`, `A1 A2 = 3A2`,
  `A2^2 = 12I + 12A1 + 8A2`.
* `T_*` is stochastic, fixes `1`, contracts within-sheet fluctuations by `1/4`
  and nontrivial sheet-constant modes by `1/3`, so the Dirichlet generator
  `D_* = I - T_*` is coercive on `1^⊥` with constant `separator = 2/3`, and the
  logarithmic single-cell gap is `deltaStar = log 3`.
* Corrected blocking depth (draft Corollary 3.8 states `n0 = 6`, contradicting
  the draft's own Theorem 3.7 sandwich): for the separator `2/3`,
  `n0 = ⌈kappa / separator⌉ + 1 = 3`.
* Corrected weld gap: `weldGap = kappa / 3 = (2/3) * log(52/27)`, and the
  Theorem 3.7 sandwich holds: `separator / (1 + 2 * separator / kappa) < weldGap < separator`.

Decompositions are stated pointwise (`fun s => ...`) rather than with
function-level scalar multiplication, so every rewrite is first-order.
-/

namespace Imscribing.TrilatticeYM.WeldedCell

open Imscribing.TrilatticeYM

noncomputable section

/-- The sixteen-cell index: four sheets of four vertices. -/
abbrev Cell := Fin 4 × Fin 4

/-- Sheet sum of `x` on sheet `p`. -/
def partSum (x : Cell → ℝ) (p : Fin 4) : ℝ := ∑ i, x (p, i)

/-- Total sum of `x`. -/
def totalSum (x : Cell → ℝ) : ℝ := ∑ s, x s

/-- `A1`: same sheet, distinct vertex. -/
def aOne (x : Cell → ℝ) (s : Cell) : ℝ := partSum x s.1 - x s

/-- `A2`: distinct sheet. -/
def aTwo (x : Cell → ℝ) (s : Cell) : ℝ := totalSum x - partSum x s.1

/-- Unscaled comparison kernel `15I + 3A1 + 2A2`. -/
def tkN (x : Cell → ℝ) (s : Cell) : ℝ := 15 * x s + 3 * aOne x s + 2 * aTwo x s

/-- The positive comparison kernel `T_* = (15I + 3A1 + 2A2) / 48`. -/
def tker (x : Cell → ℝ) (s : Cell) : ℝ := tkN x s / 48

/-- Inner product on the sixteen-cell. -/
def iprod (x y : Cell → ℝ) : ℝ := ∑ s, x s * y s

/-- Squared norm. -/
def nrm2 (x : Cell → ℝ) : ℝ := iprod x x

/-- The constant function `1`. -/
def ones : Cell → ℝ := fun _ => 1

/-- The FP/EP separator `Δ = 2/3` (infimum of `D_*` on `1^⊥`). -/
def separator : ℝ := 2 / 3

/-- The logarithmic single-cell gap `δ_* = -log(1/3)`. -/
def deltaStar : ℝ := -Real.log (1 / 3)

/-- The weld gap `Δ_weld = kappa / n0 = kappa / 3`. -/
def weldGap : ℝ := kappa / 3

/-- Sheet-constant projection: `cOf x` is constant on sheets with the sheet
averages of `x`. -/
def cOf (x : Cell → ℝ) (s : Cell) : ℝ := partSum x s.1 / 4

/-- Within-sheet fluctuation. -/
def wOf (x : Cell → ℝ) (s : Cell) : ℝ := x s - cOf x s

/-- Dirichlet generator `D_* = I - T_*`. -/
def dOp (x : Cell → ℝ) (s : Cell) : ℝ := x s - tker x s

/-- Graph Laplacian of `K_{4,4,4,4}`: `12I - A2` (each vertex has degree 12). -/
def lap (x : Cell → ℝ) (s : Cell) : ℝ := 12 * x s - aTwo x s

/-! ## Bookkeeping -/

theorem partSum_eq (x : Cell → ℝ) : totalSum x = ∑ p, partSum x p := by
  rw [totalSum, Fintype.sum_prod_type]
  rfl

theorem partSum_add (x y : Cell → ℝ) (p : Fin 4) :
    partSum (x + y) p = partSum x p + partSum y p := by
  simp only [partSum, Pi.add_apply, Finset.sum_add_distrib]

theorem totalSum_add (x y : Cell → ℝ) :
    totalSum (x + y) = totalSum x + totalSum y := by
  simp only [totalSum, Pi.add_apply, Finset.sum_add_distrib]

theorem partSum_smul (c : ℝ) (x : Cell → ℝ) (p : Fin 4) :
    partSum (c • x) p = c * partSum x p := by
  simp only [partSum, Pi.smul_apply, Finset.mul_sum, smul_eq_mul]

theorem totalSum_smul (c : ℝ) (x : Cell → ℝ) :
    totalSum (c • x) = c * totalSum x := by
  simp only [totalSum, Pi.smul_apply, Finset.mul_sum, smul_eq_mul]

theorem partSum_ones (p : Fin 4) : partSum ones p = 4 := by
  simp only [partSum, ones, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  norm_num

theorem totalSum_ones : totalSum ones = 16 := by
  simp only [totalSum, ones, Finset.sum_const, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  norm_num

theorem partSum_const (x : Cell → ℝ) (s : Cell) (h : ∀ j, x (s.1, j) = x s) :
    partSum x s.1 = 4 * x s := by
  simp only [partSum, Finset.sum_congr rfl (fun j _ => h j), Finset.sum_const,
    Finset.card_fin, smul_eq_mul]
  ring

/-! ## Association scheme identities -/

theorem partSum_aOne (x : Cell → ℝ) (p : Fin 4) :
    partSum (aOne x) p = 3 * partSum x p := by
  simp only [partSum, aOne, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  ring

theorem partSum_aTwo (x : Cell → ℝ) (p : Fin 4) :
    partSum (aTwo x) p = 4 * totalSum x - 4 * partSum x p := by
  simp only [partSum, aTwo, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  ring

theorem totalSum_aTwo (x : Cell → ℝ) : totalSum (aTwo x) = 12 * totalSum x := by
  rw [partSum_eq]
  simp only [partSum_aTwo]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, partSum_eq]
  ring

theorem aOne_sq (x : Cell → ℝ) (s : Cell) :
    aOne (aOne x) s = 2 * aOne x s + 3 * x s := by
  simp only [aOne, partSum_aOne]
  ring

theorem aOne_aTwo (x : Cell → ℝ) (s : Cell) :
    aOne (aTwo x) s = 3 * aTwo x s := by
  simp only [aOne, partSum_aTwo, aTwo]
  ring

theorem aTwo_sq (x : Cell → ℝ) (s : Cell) :
    aTwo (aTwo x) s = 12 * x s + 12 * aOne x s + 8 * aTwo x s := by
  simp only [aTwo, totalSum_aTwo, partSum_aTwo, aOne]
  ring

/-! ## The comparison kernel -/

theorem tkN_eq (x : Cell → ℝ) (s : Cell) :
    tkN x s = 12 * x s + partSum x s.1 + 2 * totalSum x := by
  simp only [tkN, aOne, aTwo]
  ring

theorem tker_add (x y : Cell → ℝ) : tker (x + y) = tker x + tker y := by
  funext s
  simp only [tker, tkN_eq, partSum_add, totalSum_add, Pi.add_apply]
  ring

theorem tker_smul (c : ℝ) (x : Cell → ℝ) : tker (c • x) = c • tker x := by
  funext s
  simp only [tker, tkN_eq, partSum_smul, totalSum_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem tker_one : tker ones = ones := by
  funext s
  simp only [tker, tkN_eq, partSum_ones, totalSum_ones]
  norm_num [ones]

theorem tker_within (x : Cell → ℝ) (h : ∀ p, partSum x p = 0) :
    tker x = fun s => x s / 4 := by
  funext s
  have h0 : totalSum x = 0 := by
    rw [partSum_eq]
    exact Finset.sum_eq_zero fun p _ => h p
  simp only [tker, tkN_eq, h s.1, h0]
  ring

theorem tker_partconst (x : Cell → ℝ) (hc : ∀ a b : Cell, a.1 = b.1 → x a = x b)
    (s : Cell) : tker x s = x s / 3 + totalSum x / 24 := by
  rw [tker, tkN_eq, partSum_const x s (fun j => hc (s.1, j) s rfl)]
  ring

/-! ## The sheet decomposition -/

theorem cOf_add_wOf (x : Cell → ℝ) : cOf x + wOf x = x := by
  funext s
  simp only [cOf, wOf, Pi.add_apply]
  ring

theorem partSum_cOf (x : Cell → ℝ) (p : Fin 4) : partSum (cOf x) p = partSum x p := by
  have hr : ∀ i : Fin 4, cOf x (p, i) = partSum x p / 4 := fun i => rfl
  simp only [partSum, Finset.sum_congr rfl (fun i _ => hr i), Finset.sum_const,
    Finset.card_fin, smul_eq_mul]
  ring

theorem partSum_wOf (x : Cell → ℝ) (p : Fin 4) : partSum (wOf x) p = 0 := by
  simp only [partSum, wOf, cOf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  ring

theorem totalSum_cOf (x : Cell → ℝ) : totalSum (cOf x) = totalSum x := by
  rw [partSum_eq]
  simp only [partSum_cOf]
  rw [← partSum_eq]

theorem iprod_partSum (x : Cell → ℝ) : ∑ s, x s * partSum x s.1 = ∑ p, partSum x p ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hr : ∀ i : Fin 4, x (p, i) * partSum x (p, i).1 = x (p, i) * partSum x p :=
    fun i => by simp
  have hf : ∑ i, x (p, i) = partSum x p := rfl
  rw [Finset.sum_congr rfl (fun i _ => hr i), ← Finset.sum_mul, hf]
  ring

theorem sumPartSum_sq (x : Cell → ℝ) :
    ∑ s : Cell, partSum x s.1 ^ 2 = 4 * ∑ p, partSum x p ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hred : ∀ p : Fin 4, ∑ i : Fin 4, partSum x (p, i).1 ^ 2 = 4 * partSum x p ^ 2 := by
    intro p
    have hr : ∀ i : Fin 4, partSum x (p, i).1 ^ 2 = partSum x p ^ 2 := fun i => by simp
    rw [Finset.sum_congr rfl (fun i _ => hr i)]
    simp
  rw [Finset.sum_congr rfl (fun p _ => hred p), ← Finset.mul_sum]

theorem nrm2_cOf_sq (x : Cell → ℝ) : 4 * nrm2 (cOf x) = ∑ p, partSum x p ^ 2 := by
  have hS4 := sumPartSum_sq x
  rw [nrm2, iprod]
  simp only [cOf]
  have hp : ∀ s : Cell, (partSum x s.1 / 4) * (partSum x s.1 / 4)
      = (1 / 16) * partSum x s.1 ^ 2 := fun s => by ring
  rw [Finset.sum_congr rfl (fun s _ => hp s), ← Finset.mul_sum, hS4]
  ring

/-! ## Inner product calculus -/

theorem iprod_add_left (x y z : Cell → ℝ) : iprod (x + y) z = iprod x z + iprod y z := by
  simp only [iprod, Pi.add_apply, Finset.sum_add_distrib, add_mul]

theorem iprod_add_right (x y z : Cell → ℝ) : iprod x (y + z) = iprod x y + iprod x z := by
  simp only [iprod, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem iprod_sub_right (x y z : Cell → ℝ) : iprod x (y - z) = iprod x y - iprod x z := by
  simp only [iprod, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem iprod_smul_left (c : ℝ) (x y : Cell → ℝ) : iprod (c • x) y = c * iprod x y := by
  simp only [iprod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem iprod_smul_right (c : ℝ) (x y : Cell → ℝ) : iprod x (c • y) = c * iprod x y := by
  simp only [iprod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem iprod_comm (x y : Cell → ℝ) : iprod x y = iprod y x := by
  simp only [iprod]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem nrm2_nonneg (x : Cell → ℝ) : 0 ≤ nrm2 x := by
  unfold nrm2 iprod
  exact Finset.sum_nonneg fun s _ => mul_self_nonneg _

theorem nrm2_add (x y : Cell → ℝ) :
    nrm2 (x + y) = nrm2 x + nrm2 y + 2 * iprod x y := by
  simp only [nrm2, iprod, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem nrm2_smul (c : ℝ) (x : Cell → ℝ) : nrm2 (c • x) = c * c * nrm2 x := by
  rw [nrm2, iprod_smul_left, iprod_smul_right, nrm2]
  ring

theorem iprod_ones (x : Cell → ℝ) : iprod x ones = totalSum x := by
  show ∑ s, x s * (1 : ℝ) = totalSum x
  simp only [mul_one]
  rfl

theorem iprod_cOf_wOf (x : Cell → ℝ) : iprod (cOf x) (wOf x) = 0 := by
  simp only [iprod, cOf, wOf]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hr : ∀ i : Fin 4,
      (partSum x (p, i).1 / 4) * (x (p, i) - partSum x (p, i).1 / 4)
        = x (p, i) * (partSum x p / 4) - (partSum x p / 4) * (partSum x p / 4) := by
    intro i
    show (partSum x p / 4) * (x (p, i) - partSum x p / 4)
        = x (p, i) * (partSum x p / 4) - (partSum x p / 4) * (partSum x p / 4)
    ring
  have hf : ∑ i, x (p, i) = partSum x p := rfl
  have hcc : ∑ i : Fin 4, (partSum x p / 4) * (partSum x p / 4)
      = 4 * ((partSum x p / 4) * (partSum x p / 4)) := by simp
  rw [Finset.sum_congr rfl (fun i _ => hr i), Finset.sum_sub_distrib, ← Finset.sum_mul, hf,
    hcc]
  ring

theorem nrm2_split (x : Cell → ℝ) : nrm2 x = nrm2 (cOf x) + nrm2 (wOf x) := by
  have h2 := nrm2_add (cOf x) (wOf x)
  rw [cOf_add_wOf x] at h2
  rw [h2, iprod_cOf_wOf]
  ring

/-! ## Separator coercivity and contraction -/

theorem tker_cOf (x : Cell → ℝ) (h0 : totalSum x = 0) :
    tker (cOf x) = fun s => cOf x s / 3 := by
  funext s
  rw [tker_partconst (cOf x) (fun a b hab => by simp only [cOf, hab]) s, totalSum_cOf, h0]
  ring

theorem tker_wOf (x : Cell → ℝ) : tker (wOf x) = fun s => wOf x s / 4 :=
  tker_within (wOf x) (fun p => partSum_wOf x p)

theorem tker_decomp (x : Cell → ℝ) (h0 : totalSum x = 0) :
    tker x = fun s => cOf x s / 3 + wOf x s / 4 := by
  have e1 : cOf x + wOf x = x := cOf_add_wOf x
  have hc := tker_cOf x h0
  have hw := tker_wOf x
  calc tker x = tker (cOf x + wOf x) := by rw [e1]
    _ = tker (cOf x) + tker (wOf x) := tker_add (cOf x) (wOf x)
    _ = fun s => cOf x s / 3 + wOf x s / 4 := by
          rw [hc, hw]
          funext s
          simp only [Pi.add_apply]

theorem iprod_x_tker (x : Cell → ℝ) (h0 : totalSum x = 0) :
    iprod x (tker x) = (1/3) * nrm2 (cOf x) + (1/4) * nrm2 (wOf x) := by
  have hkey : 48 * iprod x (tker x) = 12 * nrm2 x + ∑ p, partSum x p ^ 2 := by
    have hfold : ∑ s, x s * x s = nrm2 x := rfl
    have hp : ∀ s : Cell, 48 * (x s * tker x s)
        = 12 * (x s * x s) + x s * partSum x s.1 := by
      intro s
      rw [tker, tkN_eq, h0]
      ring
    rw [iprod, Finset.mul_sum, Finset.sum_congr rfl (fun s _ => hp s),
      Finset.sum_add_distrib, ← Finset.mul_sum, hfold, iprod_partSum]
  have hsplit := nrm2_split x
  have hc := nrm2_cOf_sq x
  linarith

/-- FP stability gap: on `1^⊥` the Dirichlet form of `D_* = I - T_*` dominates
`(2/3) * ‖x‖^2`, so `inf spec(D_* | 1^⊥) = separator = 2/3`. -/
theorem tker_separator_coercive (x : Cell → ℝ) (h0 : totalSum x = 0) :
    (2/3) * nrm2 x ≤ nrm2 x - iprod x (tker x) := by
  rw [nrm2_split x, iprod_x_tker x h0]
  linarith [nrm2_nonneg (wOf x), nrm2_nonneg (cOf x)]

/-- Same coercivity stated through the generator `dOp x = x - tker x`. -/
theorem dOp_separator_coercive (x : Cell → ℝ) (h0 : totalSum x = 0) :
    (2/3) * nrm2 x ≤ iprod x (dOp x) := by
  show (2/3) * nrm2 x ≤ iprod x (x - tker x)
  rw [iprod_sub_right]
  exact tker_separator_coercive x h0

/-- Per-step contraction of `T_*` on `1^⊥`: `‖T_* x‖^2 ≤ (1/9) * ‖x‖^2`, i.e.
`q_* = 1/3`. -/
theorem tker_separator_contract (x : Cell → ℝ) (h0 : totalSum x = 0) :
    nrm2 (tker x) ≤ (1/9) * nrm2 x := by
  have hS4 := sumPartSum_sq x
  have hSle : ∑ p, partSum x p ^ 2 ≤ 4 * nrm2 x := by
    have h1 := nrm2_split x
    have h2 := nrm2_nonneg (wOf x)
    have h3 := nrm2_cOf_sq x
    linarith
  have hmul : 576 * nrm2 (tker x) = 36 * nrm2 x + 7 * ∑ p, partSum x p ^ 2 := by
    have hfold : ∑ s, x s * x s = nrm2 x := rfl
    have hp : ∀ s : Cell, 576 * (tker x s * tker x s)
        = 36 * (x s * x s) + 6 * (x s * partSum x s.1) + (1 / 4) * partSum x s.1 ^ 2 := by
      intro s
      rw [tker, tkN_eq, h0]
      ring
    rw [nrm2, iprod, Finset.mul_sum, Finset.sum_congr rfl (fun s _ => hp s),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hfold, iprod_partSum, hS4]
    ring
  linarith

theorem deltaStar_eq : deltaStar = Real.log 3 := by
  unfold deltaStar
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

/-! ## Laplacian spectrum of K_{4,4,4,4} -/

theorem lap_one : lap ones = 0 := by
  funext s
  simp only [lap, aTwo, ones, partSum_ones, totalSum_ones]
  norm_num

theorem lap_partconst (x : Cell → ℝ) (hc : ∀ a b : Cell, a.1 = b.1 → x a = x b)
    (h0 : totalSum x = 0) : lap x = (16 : ℝ) • x := by
  funext s
  rw [lap, aTwo, partSum_const x s (fun j => hc (s.1, j) s rfl), h0]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem lap_within (x : Cell → ℝ) (h : ∀ p, partSum x p = 0) :
    lap x = (12 : ℝ) • x := by
  funext s
  have h0 : totalSum x = 0 := by
    rw [partSum_eq]
    exact Finset.sum_eq_zero fun p _ => h p
  rw [lap, aTwo, h s.1, h0]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Corrected blocking depth and weld gap -/

/-- Rational certificate for the upper side, in the form of the draft's `k = 4`
Taylor partial sum `L_4 = 1 + 1 + 1/2 + 1/6 + 1/24 = 65/24 < e` (the tail is a
sum of positive terms). The transcendental step is carried by the series-proved
`Real.exp_one_gt_d9`; every inequality below it is exact rational arithmetic. -/
theorem exp_one_gt_65_24 : (65 / 24 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

/-- Lower side closes at `k = 1`: the geometric-remainder bound `U_1 = 3` is the
upstream `Real.exp_one_lt_three`, and `3 < (52/27)^3` is exact rational
arithmetic (`59049 < 140608`). -/
theorem exp1_lt_cell_cube : Real.exp 1 < (52 / 27 : ℝ) ^ 3 :=
  lt_trans Real.exp_one_lt_three (by norm_num)

theorem cell_cube_lt_exp2 : (52 / 27 : ℝ) ^ 3 < Real.exp 2 := by
  have h : (65 / 24 : ℝ) < Real.exp 1 := exp_one_gt_65_24
  have hp : (0 : ℝ) < 65 / 24 := by norm_num
  have hsq : (65 / 24 : ℝ) ^ 2 < Real.exp 1 * Real.exp 1 := by
    nlinarith [h, hp]
  have h4 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  calc (52 / 27 : ℝ) ^ 3 < (65 / 24 : ℝ) ^ 2 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 := le_of_lt hsq
    _ = Real.exp 2 := h4

/-! ### The artanh certificate: one term at `u = 25/79`

The draft's fastest route to the log sandwich. With `u = 25/79`, so that
`52/27 = (1 + u)/(1 - u)`, the single artanh term `2u = 50/79` and the
geometric tail `2u^3/(3 * (1 - u^2)) = 195031250/8306721072` trap `log (52/27)`
between `50/79` and `2/3`. No series machinery is needed: the integral
identity `log (52/27) = ∫₀^u 2/(1 - s²) ds` with the pointwise bounds
`2 ≤ 2/(1 - s²) ≤ 2 + 2s²/(1 - u²)` and `∫₀^u s² ds = u³/3` reproduces exactly
the same two fractions. -/

/-- On `[0, 25/79]` the square stays below `1`. -/
theorem sq_le_sq_cell : ∀ s ∈ Set.Icc (0:ℝ) (25 / 79 : ℝ), s ^ 2 ≤ (25 / 79) ^ 2 := by
  rintro s ⟨hs0, hsu⟩
  have k1 : s ^ 2 ≤ s * (25 / 79 : ℝ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hsu hs0
  have k2 : s * (25 / 79 : ℝ) ≤ (25 / 79 : ℝ) * (25 / 79 : ℝ) :=
    mul_le_mul_of_nonneg_right hsu (by norm_num : (0:ℝ) ≤ (25 / 79 : ℝ))
  have k3 : (25 / 79) ^ 2 = (25 / 79 : ℝ) * (25 / 79 : ℝ) := pow_two _
  linarith

/-- The artanh denominator stays positive on the substitution interval. -/
theorem one_sub_sq_pos_cell :
    ∀ s ∈ Set.Icc (0:ℝ) (25 / 79 : ℝ), (0:ℝ) < 1 - s ^ 2 := by
  intro s hs
  have h3 : (25 / 79) ^ 2 < 1 := by norm_num
  linarith [sq_le_sq_cell s hs, h3]

/-- The artanh integrand is continuous on `[0, 25/79]`. -/
theorem cont_cell :
    ContinuousOn (fun s : ℝ => (2:ℝ) / (1 - s ^ 2)) (Set.Icc (0:ℝ) (25 / 79 : ℝ)) := by
  refine ContinuousOn.div continuous_const.continuousOn
    (Continuous.sub continuous_const (continuous_id.pow 2)).continuousOn ?_
  intro s hs
  exact ne_of_gt (one_sub_sq_pos_cell s hs)

/-- The integral form of the artanh substitution: `52/27 = (1+u)/(1-u)` at
`u = 25/79` gives `log (52/27) = ∫₀^u 2/(1-s²) ds`. -/
theorem log_cell_eq_integral :
    Real.log (52 / 27 : ℝ) = ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) / (1 - s ^ 2) := by
  have hu0 : (0:ℝ) ≤ 25 / 79 := by norm_num
  have hint : IntervalIntegrable (fun s : ℝ => (2:ℝ) / (1 - s ^ 2)) MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    cont_cell.intervalIntegrable_of_Icc hu0
  have hd : ∀ s ∈ Set.Ioo (0:ℝ) (25 / 79 : ℝ), HasDerivAt
      (fun t => Real.log (1 + t) - Real.log (1 - t)) ((2:ℝ) / (1 - s ^ 2)) s := by
    rintro s ⟨hs0, hsu⟩
    have hpos1 : (0:ℝ) < 1 + s := by linarith
    have hpos2 : (0:ℝ) < 1 - s := by linarith
    have h1 : HasDerivAt (fun t => Real.log (1 + t)) ((1:ℝ) / (1 + s)) s :=
      (HasDerivAt.const_add (1:ℝ) (hasDerivAt_id s)).log (ne_of_gt hpos1)
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) ((-(1:ℝ)) / (1 - s)) s :=
      (HasDerivAt.const_add (1:ℝ) ((hasDerivAt_id s).neg)).log (ne_of_gt hpos2)
    have hd0 : (0:ℝ) < 1 - s ^ 2 := one_sub_sq_pos_cell s ⟨by linarith, le_of_lt hsu⟩
    have heq : ((2:ℝ) / (1 - s ^ 2))
        = ((1:ℝ) / (1 + s) - (-(1:ℝ)) / (1 - s)) := by
      field_simp [hd0]
      all_goals ring
    rw [heq]
    exact h1.sub h2
  have hcontF : ContinuousOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t))
      (Set.Icc (0:ℝ) (25 / 79 : ℝ)) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (ContinuousOn.add continuousOn_const continuousOn_id)
        (fun x hx => by have := hx.1; linarith)
    · exact ContinuousOn.log (ContinuousOn.sub continuousOn_const continuousOn_id)
        (fun x hx => by
          have h79 : (25:ℝ) / 79 < 1 := by norm_num
          have := hx.2
          linarith)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hcontF hd hint
  have hF0 : Real.log ((1:ℝ) + 0) - Real.log ((1:ℝ) - 0) = 0 := by simp
  have hFu : Real.log ((1:ℝ) + 25 / 79) - Real.log ((1:ℝ) - 25 / 79)
      = Real.log (52 / 27 : ℝ) := by
    rw [← Real.log_div (by norm_num : ((1:ℝ) + 25 / 79) ≠ 0)
      (by norm_num : ((1:ℝ) - 25 / 79) ≠ 0)]
    norm_num
  calc Real.log (52 / 27 : ℝ)
      = ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) / (1 - s ^ 2) := by
        rw [hFTC, hFu, hF0, sub_zero]

/-- `∫₀^(25/79) s² ds = (25/79)³ / 3`. -/
theorem integral_sq_cell : ∫ s in (0:ℝ)..(25 / 79 : ℝ), s ^ 2 = (25 / 79) ^ 3 / 3 := by
  have hu0 : (0:ℝ) ≤ 25 / 79 := by norm_num
  have hint2 : IntervalIntegrable (fun s : ℝ => s ^ 2) MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    (continuous_id.pow 2).intervalIntegrable (0:ℝ) (25 / 79 : ℝ)
  have hd2 : ∀ s ∈ Set.Ioo (0:ℝ) (25 / 79 : ℝ), HasDerivAt (fun t : ℝ => t ^ 3 / 3) (s ^ 2) s := by
    rintro s ⟨hs0, hsu⟩
    rw [show (s ^ 2 : ℝ) = 3 * s ^ (3 - 1) / 3 from by field_simp]
    exact (hasDerivAt_pow 3 s).div_const 3
  have hcont2 : ContinuousOn (fun t : ℝ => t ^ 3 / 3) (Set.Icc (0:ℝ) (25 / 79 : ℝ)) :=
    (Continuous.div (continuous_id.pow 3) continuous_const
      (fun _ => (by norm_num : (3:ℝ) ≠ 0))).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hcont2 hd2 hint2
  simpa using hFTC

/-- One-term artanh lower certificate: `50/79 = 2u ≤ log (52/27)`. Stronger
than the exp-route bound: it gives `150/79 < 3 * log (52/27)`, not just
`1 < 3 * log (52/27)`. -/
theorem log_cell_ge_50_79 : (50 / 79 : ℝ) ≤ Real.log (52 / 27 : ℝ) := by
  rw [log_cell_eq_integral]
  have hu0 : (0:ℝ) ≤ 25 / 79 := by norm_num
  have hpt : ∀ s ∈ Set.Icc (0:ℝ) (25 / 79 : ℝ), (2:ℝ) ≤ (2:ℝ) / (1 - s ^ 2) := by
    intro s hs
    have hpos := one_sub_sq_pos_cell s hs
    field_simp
    linarith [sq_nonneg s]
  have hintA : IntervalIntegrable (fun s : ℝ => (2:ℝ) / (1 - s ^ 2)) MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    cont_cell.intervalIntegrable_of_Icc hu0
  have hintB : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    continuous_const.intervalIntegrable (0:ℝ) (25 / 79 : ℝ)
  calc (50 / 79 : ℝ) = ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        norm_num
    _ ≤ ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) / (1 - s ^ 2) :=
        intervalIntegral.integral_mono_on hu0 hintB hintA hpt

/-- One-term artanh upper certificate with the geometric tail:
`log (52/27) ≤ 2u + 2u³/(3(1-u²)) = 50/79 + 195031250/8306721072 ≤ 2/3`
(`46224406250 < 66453768576`). -/
theorem log_cell_le_two_thirds : Real.log (52 / 27 : ℝ) ≤ 2 / 3 := by
  rw [log_cell_eq_integral]
  have hu0 : (0:ℝ) ≤ 25 / 79 := by norm_num
  have hpt : ∀ s ∈ Set.Icc (0:ℝ) (25 / 79 : ℝ),
      (2:ℝ) / (1 - s ^ 2) ≤ (2:ℝ) + (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2 := by
    intro s hs
    have hpos := one_sub_sq_pos_cell s hs
    have hsq := sq_le_sq_cell s hs
    field_simp
    nlinarith [hsq, sq_nonneg s]
  have hintA : IntervalIntegrable (fun s : ℝ => (2:ℝ) / (1 - s ^ 2)) MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    cont_cell.intervalIntegrable_of_Icc hu0
  have hintC : IntervalIntegrable
      (fun s : ℝ => (2:ℝ) + (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2)
      MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu0
    refine ContinuousOn.add (continuous_const.continuousOn) ?_
    exact ContinuousOn.mul
      (Continuous.continuousOn continuous_const)
      (Continuous.continuousOn (continuous_id.pow 2))
  have hintC2 : IntervalIntegrable
      (fun s : ℝ => (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2)
      MeasureTheory.volume (0:ℝ) (25 / 79 : ℝ) :=
    (Continuous.mul continuous_const (continuous_id.pow 2)).intervalIntegrable (0:ℝ) (25 / 79 : ℝ)
  have hsplit : ∫ s in (0:ℝ)..(25 / 79 : ℝ),
      (2:ℝ) + (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2
      = (2:ℝ) * (25 / 79) + (2:ℝ) / (1 - (25 / 79) ^ 2) * ((25 / 79) ^ 3 / 3) := by
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ => (2:ℝ))
      (g := fun s : ℝ => (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2)
      (continuous_const.intervalIntegrable (0:ℝ) (25 / 79 : ℝ)) hintC2
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_sq_cell]
    simp only [smul_eq_mul]
    norm_num
  calc ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) / (1 - s ^ 2)
      ≤ ∫ s in (0:ℝ)..(25 / 79 : ℝ), (2:ℝ) + (2:ℝ) / (1 - (25 / 79) ^ 2) * s ^ 2 :=
        intervalIntegral.integral_mono_on hu0 hintA hintC hpt
    _ = (2:ℝ) * (25 / 79) + (2:ℝ) / (1 - (25 / 79) ^ 2) * ((25 / 79) ^ 3 / 3) := hsplit
    _ ≤ 2 / 3 := by norm_num

theorem three_log_cell_le_two : 3 * Real.log (52 / 27 : ℝ) ≤ 2 := by
  linarith [log_cell_le_two_thirds]

theorem one_lt_three_log_cell : 1 < 3 * Real.log (52 / 27 : ℝ) := by
  calc (1:ℝ) < 150 / 79 := by norm_num
    _ ≤ 3 * Real.log (52 / 27 : ℝ) := by linarith [log_cell_ge_50_79]

theorem kappa_gt_two_thirds : 2 / 3 < kappa := by
  have h := one_lt_three_log_cell
  unfold kappa
  linarith

theorem kappa_lt_two : kappa < 2 := by
  have h := three_log_cell_le_two
  unfold kappa
  linarith

/-- Row 3 of the blocking analysis: `kappa ≤ 4/3` is a free corollary of
`3 * log (52/27) ≤ 2`, since `kappa = (2/3) * 3 * log (52/27)`. -/
theorem kappa_le_four_thirds : kappa ≤ 4 / 3 := by
  have h := three_log_cell_le_two
  unfold kappa
  linarith

theorem ceil_three_log_eq_two : Nat.ceil (3 * Real.log (52 / 27 : ℝ)) = 2 := by
  have h1 := one_lt_three_log_cell
  have h2 := three_log_cell_le_two
  have hle : Nat.ceil (3 * Real.log (52 / 27 : ℝ)) ≤ 2 := Nat.ceil_le.mpr h2
  have hgt : ¬Nat.ceil (3 * Real.log (52 / 27 : ℝ)) ≤ 1 := by
    intro hc
    have hle1 := Nat.ceil_le.mp hc
    linarith
  omega

/-- Corrected Corollary 3.8: the blocking depth at the separator is `3`, not `6`. -/
theorem n0_separator : Nat.ceil (kappa / separator) + 1 = 3 := by
  have hks : kappa / separator = 3 * Real.log (52 / 27 : ℝ) := by
    unfold kappa separator
    field_simp
    all_goals ring
  rw [hks, ceil_three_log_eq_two]

theorem weldGap_eq : weldGap = (2/3) * Real.log (52 / 27 : ℝ) := by
  unfold weldGap kappa
  ring

/-- Corrected Theorem 4.2 pipeline: with `n0 = 3` the weld gap is `kappa / 3`
and the Theorem 3.7 sandwich holds. -/
theorem weld_gap_sandwich :
    separator / (1 + 2 * separator / kappa) < weldGap ∧ weldGap < separator := by
  have hk : (0:ℝ) < kappa := kappa_pos
  constructor
  · have hgt := kappa_gt_two_thirds
    unfold separator weldGap
    field_simp
    nlinarith [mul_pos (by linarith : (0:ℝ) < kappa - 2/3) hk]
  · have h2 := kappa_lt_two
    unfold weldGap separator
    field_simp
    linarith

/-- The tree's headline constant `kappa` (the 4D blocked log gap, witnessed as
`mass_gap` in `UnconditionalMassGap`) is exactly three weld gaps: the blocking
depth at the separator. -/
theorem mass_gap_weld_relation : kappa = 3 * weldGap := by
  unfold weldGap
  ring

end

#print axioms partSum_eq
#print axioms partSum_add
#print axioms totalSum_add
#print axioms partSum_smul
#print axioms totalSum_smul
#print axioms partSum_ones
#print axioms totalSum_ones
#print axioms partSum_const
#print axioms partSum_aOne
#print axioms partSum_aTwo
#print axioms totalSum_aTwo
#print axioms aOne_sq
#print axioms aOne_aTwo
#print axioms aTwo_sq
#print axioms tkN_eq
#print axioms tker_add
#print axioms tker_smul
#print axioms tker_one
#print axioms tker_within
#print axioms tker_partconst
#print axioms cOf_add_wOf
#print axioms partSum_cOf
#print axioms partSum_wOf
#print axioms totalSum_cOf
#print axioms iprod_partSum
#print axioms sumPartSum_sq
#print axioms nrm2_cOf_sq
#print axioms iprod_add_left
#print axioms iprod_add_right
#print axioms iprod_sub_right
#print axioms iprod_smul_left
#print axioms iprod_smul_right
#print axioms iprod_comm
#print axioms nrm2_nonneg
#print axioms nrm2_add
#print axioms nrm2_smul
#print axioms iprod_ones
#print axioms iprod_cOf_wOf
#print axioms nrm2_split
#print axioms tker_cOf
#print axioms tker_wOf
#print axioms tker_decomp
#print axioms iprod_x_tker
#print axioms tker_separator_coercive
#print axioms dOp_separator_coercive
#print axioms tker_separator_contract
#print axioms deltaStar_eq
#print axioms lap_one
#print axioms lap_partconst
#print axioms lap_within
#print axioms exp_one_gt_65_24
#print axioms exp1_lt_cell_cube
#print axioms cell_cube_lt_exp2
#print axioms sq_le_sq_cell
#print axioms one_sub_sq_pos_cell
#print axioms cont_cell
#print axioms log_cell_eq_integral
#print axioms integral_sq_cell
#print axioms log_cell_ge_50_79
#print axioms log_cell_le_two_thirds
#print axioms three_log_cell_le_two
#print axioms one_lt_three_log_cell
#print axioms kappa_gt_two_thirds
#print axioms kappa_lt_two
#print axioms kappa_le_four_thirds
#print axioms ceil_three_log_eq_two
#print axioms n0_separator
#print axioms weldGap_eq
#print axioms weld_gap_sandwich
#print axioms mass_gap_weld_relation

end Imscribing.TrilatticeYM.WeldedCell
