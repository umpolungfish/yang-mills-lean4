module


import Imscribing.YangMills.BorchersContinuumReconstruction
import Imscribing.YangMills.AsymptoticFreedomAndOSClosure

/-!
# Borchers Sesquilinear Pairing & Time-Shift Algebra from Continuum Schwinger Functionals
-/

noncomputable section

namespace Imscribing.YangMills.BorchersSchwinger

open Imscribing.YangMills.ContinuumInterfaces
open Imscribing.YangMills.OSBorchers
open Imscribing.YangMills.BorchersReconstruction

/-- Reflection-conjugation, tensor product, and positive-time shift data on
    `EuclideanSchwartz` / `PosSchwartzSubmodule`. -/
private noncomputable instance instDecidableEqPosSchwartz (n : ℕ) :
    DecidableEq (PosSchwartzSubmodule n) := Classical.decEq _
private noncomputable instance (priority := high) instSMulZeroClassPosSchwartz (n : ℕ) :
    SMulZeroClass ℂ (PosSchwartzSubmodule n) :=
  { smul := (· • ·), smul_zero := smul_zero }

structure ReflectTensorData where
  reflectConj : ∀ m : ℕ, EuclideanSchwartz m → EuclideanSchwartz m
  reflectConj_zero_one : reflectConj 0 vacTest0 = vacTest0
  reflectConj_add : ∀ m (f g : EuclideanSchwartz m),
    reflectConj m (f + g) = reflectConj m f + reflectConj m g
  reflectConj_smul : ∀ m (c : ℂ) (f : EuclideanSchwartz m),
    reflectConj m (c • f) = star c • reflectConj m f
  reflectConj_seminorm_le : ∀ m j (f : EuclideanSchwartz m),
    SchwartzMap.seminorm ℂ j 0 (reflectConj m f) ≤ SchwartzMap.seminorm ℂ j 0 f
  tensor : ∀ m n : ℕ, EuclideanSchwartz m → EuclideanSchwartz n → EuclideanSchwartz (m + n)
  tensor_zero_one : tensor 0 0 vacTest0 vacTest0 = vacTest0
  tensor_add_left : ∀ m n (f₁ f₂ : EuclideanSchwartz m) (g : EuclideanSchwartz n),
    tensor m n (f₁ + f₂) g = tensor m n f₁ g + tensor m n f₂ g
  tensor_smul_left : ∀ m n (c : ℂ) (f : EuclideanSchwartz m) (g : EuclideanSchwartz n),
    tensor m n (c • f) g = c • tensor m n f g
  tensor_add_right : ∀ m n (f : EuclideanSchwartz m) (g₁ g₂ : EuclideanSchwartz n),
    tensor m n f (g₁ + g₂) = tensor m n f g₁ + tensor m n f g₂
  tensor_smul_right : ∀ m n (c : ℂ) (f : EuclideanSchwartz m) (g : EuclideanSchwartz n),
    tensor m n f (c • g) = c • tensor m n f g
  tensor_seminorm_le : ∀ m n k : ℕ, ∀ (f : EuclideanSchwartz m) (g : EuclideanSchwartz n),
    SchwartzMap.seminorm ℂ k 0 (tensor m n f g) ≤
      ((2 : ℝ) ^ k) * (∑ j ∈ Finset.range (k + 1), SchwartzMap.seminorm ℂ j 0 f) *
        (∑ j ∈ Finset.range (k + 1), SchwartzMap.seminorm ℂ j 0 g)
  shiftPos : ℝ → ∀ n : ℕ, PosSchwartzSubmodule n →ₗ[ℂ] PosSchwartzSubmodule n
  shiftPos_vac : ∀ t : ℝ, 0 ≤ t →
    shiftPos t 0 ⟨vacTest0, Or.inl rfl⟩ = ⟨vacTest0, Or.inl rfl⟩
  shiftPos_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ n (f : PosSchwartzSubmodule n),
    shiftPos (s + t) n f = shiftPos s n (shiftPos t n f)
  shiftPos_seminorm_le : ∀ (n k : ℕ) (f : PosSchwartzSubmodule n),
    ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ t : ℝ, 0 ≤ t → ∀ j ≤ k,
      SchwartzMap.seminorm ℂ j 0 (shiftPos t n f).1 ≤ C_s * (1 + t) ^ k

private def termEval (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (fm : PosSchwartzSubmodule m) (gn : PosSchwartzSubmodule n) : ℂ :=
  C.S (m + n) (R.tensor m n (R.reflectConj m fm.1) gn.1)

private lemma termEval_zero_left (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (n : ℕ) (gn : PosSchwartzSubmodule n) : termEval C R 0 n 0 gn = 0 := by
  dsimp [termEval]
  have h1 : R.reflectConj 0 (0 : PosSchwartzSubmodule 0).1 = 0 := by
    have h0 : (0 : EuclideanSchwartz 0) = (0 : ℂ) • (0 : EuclideanSchwartz 0) := by simp
    rw [show (0 : PosSchwartzSubmodule 0).1 = 0 from rfl, h0, R.reflectConj_smul]
    simp
  have h2 : R.tensor 0 n 0 gn.1 = 0 := by
    have h0 : (0 : EuclideanSchwartz 0) = (0 : ℂ) • (0 : EuclideanSchwartz 0) := by simp
    rw [h0, R.tensor_smul_left]
    simp
  simp only [Submodule.coe_zero] at h1; rw [h1, h2, map_zero]

private lemma termEval_add_left (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (a b : PosSchwartzSubmodule m) (gn : PosSchwartzSubmodule n) :
    termEval C R m n (a + b) gn = termEval C R m n a gn + termEval C R m n b gn := by
  dsimp [termEval]
  rw [R.reflectConj_add, R.tensor_add_left, map_add]

private lemma termEval_smul_left (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (c : ℂ) (fm : PosSchwartzSubmodule m) (gn : PosSchwartzSubmodule n) :
    termEval C R m n (c • fm) gn = star c * termEval C R m n fm gn := by
  dsimp [termEval]
  rw [R.reflectConj_smul, R.tensor_smul_left, map_smul, smul_eq_mul]; rfl

private lemma termEval_add_right (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (fm : PosSchwartzSubmodule m) (a b : PosSchwartzSubmodule n) :
    termEval C R m n fm (a + b) = termEval C R m n fm a + termEval C R m n fm b := by
  dsimp [termEval]
  rw [R.tensor_add_right, map_add]

private lemma termEval_smul_right (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (c : ℂ) (fm : PosSchwartzSubmodule m) (gn : PosSchwartzSubmodule n) :
    termEval C R m n fm (c • gn) = c * termEval C R m n fm gn := by
  dsimp [termEval]
  rw [R.tensor_smul_right, map_smul, smul_eq_mul]

/-- Borchers sesquilinear pairing on `BorchersPos` induced by `C : ContinuumSchwingerOS`
    and `R : ReflectTensorData`. -/
noncomputable def borchersForm (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (F G : BorchersPos) : ℂ :=
  F.sum fun m fm => G.sum fun n gn => termEval C R m n fm gn

theorem borchersForm_add_left (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (F₁ F₂ G : BorchersPos) :
    borchersForm C R (F₁ + F₂) G = borchersForm C R F₁ G + borchersForm C R F₂ G := by
  unfold borchersForm
  rw [DFinsupp.sum_add_index]
  · intro m
    simp only [DFinsupp.sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    dsimp [termEval]
    have h1 : R.reflectConj m (0 : PosSchwartzSubmodule m).1 = 0 := by
      have h0 : (0 : EuclideanSchwartz m) = (0 : ℂ) • (0 : EuclideanSchwartz m) := by simp
      rw [show (0 : PosSchwartzSubmodule m).1 = 0 from rfl, h0, R.reflectConj_smul]
      simp
    have h2 : R.tensor m n 0 (G n).1 = 0 := by
      have h0 : (0 : EuclideanSchwartz m) = (0 : ℂ) • (0 : EuclideanSchwartz m) := by simp
      rw [h0, R.tensor_smul_left]; simp
    simp only [Submodule.coe_zero] at h1; rw [h1, h2, map_zero]
  · intro m a b
    simp only [DFinsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => termEval_add_left C R m n a b (G n)

theorem borchersForm_smul_left (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (c : ℂ) (F G : BorchersPos) :
    borchersForm C R (c • F) G = star c * borchersForm C R F G := by
  unfold borchersForm
  simp only [DFinsupp.sum]
  rw [Finset.mul_sum]
  have h_sub : (c • F).support ⊆ F.support := fun i hi => by
    simp only [DFinsupp.mem_support_iff, ne_eq] at hi ⊢
    exact fun h0 => hi (show (c • F) i = 0 from by change c • F i = 0; rw [h0, smul_zero])
  rw [← Finset.sum_subset h_sub]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact termEval_smul_left C R m n c (F m) (G n)
  · intro m hmF hm
    have hm0 : (c • F) m = 0 := DFinsupp.notMem_support_iff.mp hm
    rcases smul_eq_zero.mp (show c • F m = 0 from hm0) with rfl | hFm0
    · simp
    · exact absurd hFm0 (DFinsupp.mem_support_iff.mp hmF)

private lemma termEval_zero_left' (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (gn : PosSchwartzSubmodule n) : termEval C R m n 0 gn = 0 := by
  dsimp [termEval]
  have h1 : R.reflectConj m (0 : EuclideanSchwartz m) = 0 := by
    have h0 : (0 : EuclideanSchwartz m) = (0 : ℂ) • (0 : EuclideanSchwartz m) := by simp
    rw [h0, R.reflectConj_smul]
    simp
  have h2 : R.tensor m n 0 gn.1 = 0 := by
    have h0 : (0 : EuclideanSchwartz m) = (0 : ℂ) • (0 : EuclideanSchwartz m) := by simp
    rw [h0, R.tensor_smul_left]
    simp
  simp only [Submodule.coe_zero, h1, h2, map_zero]

private lemma termEval_zero_right' (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (m n : ℕ) (fm : PosSchwartzSubmodule m) : termEval C R m n fm 0 = 0 := by
  dsimp [termEval]
  have h2 : R.tensor m n (R.reflectConj m fm.1) (0 : EuclideanSchwartz n) = 0 := by
    have h0 : (0 : EuclideanSchwartz n) = (0 : ℂ) • (0 : EuclideanSchwartz n) := by simp
    rw [h0, R.tensor_smul_right]
    simp
  simp only [Submodule.coe_zero, h2, map_zero]

theorem borchersForm_mapRange_invariant (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (φ : ∀ k : ℕ, PosSchwartzSubmodule k →ₗ[ℂ] PosSchwartzSubmodule k)
    (h_inv : ∀ m n (fm : PosSchwartzSubmodule m) (gn : PosSchwartzSubmodule n),
      C.S (m + n) (R.tensor m n (R.reflectConj m (φ m fm).1) (φ n gn).1) =
        C.S (m + n) (R.tensor m n (R.reflectConj m fm.1) gn.1))
    (F G : BorchersPos) :
    borchersForm C R (DFinsupp.mapRange.linearMap φ F) (DFinsupp.mapRange.linearMap φ G) =
      borchersForm C R F G := by
  unfold borchersForm
  simp only [DFinsupp.sum]
  have h_subF : (DFinsupp.mapRange.linearMap φ F).support ⊆ F.support := by
    intro m hm
    simp only [DFinsupp.mem_support_iff, DFinsupp.mapRange.linearMap_apply,
      DFinsupp.mapRange_apply, ne_eq] at hm ⊢
    intro h0
    apply hm
    rw [h0, map_zero]
  have h_subG : (DFinsupp.mapRange.linearMap φ G).support ⊆ G.support := by
    intro n hn
    simp only [DFinsupp.mem_support_iff, DFinsupp.mapRange.linearMap_apply,
      DFinsupp.mapRange_apply, ne_eq] at hn ⊢
    intro h0
    apply hn
    rw [h0, map_zero]
  rw [Finset.sum_subset h_subF]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_subset h_subG]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
      exact h_inv m n (F m) (G n)
    · intro n _ hn
      have hn0 : (DFinsupp.mapRange.linearMap φ G) n = 0 :=
        DFinsupp.notMem_support_iff.mp hn
      rw [hn0]
      exact termEval_zero_right' C R m n ((DFinsupp.mapRange.linearMap φ F) m)
  · intro m _ hm
    have hm0 : (DFinsupp.mapRange.linearMap φ F) m = 0 :=
      DFinsupp.notMem_support_iff.mp hm
    rw [hm0]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact termEval_zero_left' C R m n ((DFinsupp.mapRange.linearMap φ G) n)

theorem borchersForm_add_right (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (F G₁ G₂ : BorchersPos) :
    borchersForm C R F (G₁ + G₂) = borchersForm C R F G₁ + borchersForm C R F G₂ := by
  unfold borchersForm
  simp only [DFinsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (G₁ + G₂).sum (fun n gn => termEval C R m n (F m) gn) = _
  rw [DFinsupp.sum_add_index]
  · rfl
  · intro n
    dsimp [termEval]
    have h2 : R.tensor m n (R.reflectConj m (F m).1) (0 : PosSchwartzSubmodule n).1 = 0 := by
      have h0 : (0 : EuclideanSchwartz n) = (0 : ℂ) • (0 : EuclideanSchwartz n) := by simp
      rw [show (0 : PosSchwartzSubmodule n).1 = 0 from rfl, h0, R.tensor_smul_right]; simp
    simp only [Submodule.coe_zero] at h2; rw [h2, map_zero]
  · intro n a b
    exact termEval_add_right C R m n (F m) a b

theorem borchersForm_smul_right (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (c : ℂ) (F G : BorchersPos) :
    borchersForm C R F (c • G) = c * borchersForm C R F G := by
  unfold borchersForm
  simp only [DFinsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  have h_sub : (c • G).support ⊆ G.support := fun i hi => by
    simp only [DFinsupp.mem_support_iff, ne_eq] at hi ⊢
    exact fun h0 => hi (show (c • G) i = 0 from by change c • G i = 0; rw [h0, smul_zero])
  rw [← Finset.sum_subset h_sub]
  · refine Finset.sum_congr rfl fun n _ => ?_
    exact termEval_smul_right C R m n c (F m) (G n)
  · intro n hnG hn
    have hn0 : (c • G) n = 0 := DFinsupp.notMem_support_iff.mp hn
    rcases smul_eq_zero.mp (show c • G n = 0 from hn0) with rfl | hGn0
    · simp
    · exact absurd hGn0 (DFinsupp.mem_support_iff.mp hnG)

theorem borchersForm_vac (C : ContinuumSchwingerOS) (R : ReflectTensorData) :
    borchersForm C R borchersVac borchersVac = 1 := by
  unfold borchersForm borchersVac
  rw [DFinsupp.sum_single_index]
  · rw [DFinsupp.sum_single_index]
    · dsimp [termEval]
      have h1 : (⟨(1 : EuclideanSchwartz 0), Or.inl rfl⟩ : PosSchwartzSubmodule 0).1 = vacTest0 := rfl
      simp only [Submodule.coe_mk] at h1; rw [h1, R.reflectConj_zero_one, R.tensor_zero_one]
      exact C.S_zero
    · dsimp [termEval]
      have h2 : R.tensor 0 0 (R.reflectConj 0 (⟨(1 : EuclideanSchwartz 0), Or.inl rfl⟩ :
          PosSchwartzSubmodule 0).1) (0 : PosSchwartzSubmodule 0).1 = 0 := by
        have h0 : (0 : EuclideanSchwartz 0) = (0 : ℂ) • (0 : EuclideanSchwartz 0) := by simp
        rw [show (0 : PosSchwartzSubmodule 0).1 = 0 from rfl, h0, R.tensor_smul_right]; simp
      simp only [Submodule.coe_zero, Submodule.coe_mk] at h2
      rw [h2, map_zero]
  · simp only [DFinsupp.sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact termEval_zero_left C R n _

/-- Positive Euclidean time-shift operator on `BorchersPos`. -/
noncomputable def borchersShift (R : ReflectTensorData) (t : ℝ) : BorchersPos →ₗ[ℂ] BorchersPos :=
  DFinsupp.mapRange.linearMap (R.shiftPos t)

theorem borchersShift_vac (R : ReflectTensorData) (t : ℝ) (ht : 0 ≤ t) :
    borchersShift R t borchersVac = borchersVac := by
  unfold borchersShift borchersVac
  ext n x
  by_cases hn : n = 0
  · subst hn
    simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.single_eq_same]
    have hvac := R.shiftPos_vac t ht
    have h1 : (⟨(1 : EuclideanSchwartz 0), Or.inl rfl⟩ : PosSchwartzSubmodule 0) =
        ⟨vacTest0, Or.inl rfl⟩ := rfl
    simp only [DFinsupp.mapRange_apply, DFinsupp.single_eq_same]
    rw [h1, hvac]; exact congrFun (congrArg DFunLike.coe (congrArg Subtype.val h1.symm)) x
  · simp [DFinsupp.mapRange.linearMap_apply, DFinsupp.single_eq_of_ne hn]

theorem borchersShift_add (R : ReflectTensorData) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (F : BorchersPos) :
    borchersShift R (s + t) F = borchersShift R s (borchersShift R t F) := by
  unfold borchersShift
  ext n x
  simp only [DFinsupp.mapRange.linearMap_apply]
  simp only [DFinsupp.mapRange_apply]
  rw [R.shiftPos_add s t hs ht n (F n)]

/-- Polynomial bound on `(borchersForm C R (borchersShift R t F) (borchersShift R t F)).re`
    derived directly from `C.linear_growth_E0`. -/
theorem borchers_E0_poly_bound (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (F : BorchersPos) :
    ∃ C₀ r : ℝ, 0 < C₀ ∧ 0 ≤ r ∧
      ∀ t ≥ 0, (borchersForm C R (borchersShift R t F) (borchersShift R t F)).re ≤
        C₀ ^ 2 * (1 + t) ^ (2 * r) := by
  obtain ⟨C_E0, hC_E0, h_E0⟩ := C.linear_growth_E0
  -- maximal degree appearing in the 8n-sums over the finite support of `F`
  let s : ℕ := F.support.sup id
  have hs : ∀ m ∈ F.support, m ≤ s := fun m hm => Finset.le_sup (f := id) hm
  let K : ℕ := 16 * s + 1
  have hK_big : ∀ m ∈ F.support, ∀ n ∈ F.support, 8 * (m + n) + 1 ≤ K := by
    intro m hm n hn
    have h1 := hs m hm
    have h2 := hs n hn
    omega
  choose C_s hC_s_nn hC_s_bd using fun m : ℕ => R.shiftPos_seminorm_le m K (F m)
  let P : ℝ := (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ K * (2 : ℝ) ^ K)
  let KK : ℝ := (K : ℝ) * P
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  let M_bd : ℝ := ∑ m ∈ F.support, ∑ n ∈ F.support,
    C_E0 ^ (m + n) * KK * C_s m * C_s n
  have hM_nn : 0 ≤ M_bd := by
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
    have h1 : 0 ≤ C_E0 ^ (m + n) := pow_nonneg hC_E0.le _
    have := hC_s_nn m; have := hC_s_nn n
    positivity
  let C₀ : ℝ := Real.sqrt M_bd + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hM_le_sq : M_bd ≤ C₀ ^ 2 := by
    dsimp [C₀]
    have hsq : Real.sqrt M_bd ^ 2 = M_bd := Real.sq_sqrt hM_nn
    nlinarith [Real.sqrt_nonneg M_bd]
  refine ⟨C₀, (K : ℝ), hC₀_pos, Nat.cast_nonneg K, fun t ht => ?_⟩
  have h_re_le : (borchersForm C R (borchersShift R t F) (borchersShift R t F)).re ≤
      ‖borchersForm C R (borchersShift R t F) (borchersShift R t F)‖ :=
    Complex.re_le_norm _
  have h_supp : (borchersShift R t F).support ⊆ F.support := DFinsupp.support_mapRange (hf := fun i => map_zero (R.shiftPos t i))
  have h_norm_le : ‖borchersForm C R (borchersShift R t F) (borchersShift R t F)‖ ≤
      M_bd * (1 + t) ^ (2 * (K : ℝ)) := by
    unfold borchersForm
    simp only [DFinsupp.sum]
    rw [Finset.sum_subset h_supp]
    · have h_inner_sub : ∀ m ∈ F.support,
          (∑ n ∈ (borchersShift R t F).support,
            termEval C R m n ((borchersShift R t F) m) ((borchersShift R t F) n)) =
          ∑ n ∈ F.support,
            termEval C R m n ((borchersShift R t F) m) ((borchersShift R t F) n) := by
        intro m _
        refine Finset.sum_subset h_supp fun n _ hn => ?_
        have hn0 : (borchersShift R t F) n = 0 := DFinsupp.notMem_support_iff.mp hn
        rw [hn0]
        dsimp [termEval]
        have h2 : R.tensor m n (R.reflectConj m ((borchersShift R t F) m).1)
            (0 : PosSchwartzSubmodule n).1 = 0 := by
          have h0 : (0 : EuclideanSchwartz n) = (0 : ℂ) • (0 : EuclideanSchwartz n) := by simp
          rw [show (0 : PosSchwartzSubmodule n).1 = 0 from rfl, h0, R.tensor_smul_right]; simp
        simp only [Submodule.coe_zero] at h2; rw [h2, map_zero]
      have h_sum_eq :
          (∑ m ∈ F.support, ∑ n ∈ (borchersShift R t F).support,
            termEval C R m n ((borchersShift R t F) m) ((borchersShift R t F) n)) =
          ∑ m ∈ F.support, ∑ n ∈ F.support,
            termEval C R m n ((borchersShift R t F) m) ((borchersShift R t F) n) :=
        Finset.sum_congr rfl h_inner_sub
      rw [h_sum_eq]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      dsimp [termEval, borchersShift]
      try simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
      have hj_le : ∀ j ∈ Finset.range (8 * (m + n) + 1), j ≤ K := by
        intro j hj
        have hkb := hK_big m hm n hn
        have hjlt : j < 8 * (m + n) + 1 := Finset.mem_range.mp hj
        omega
      have h_pow_r : (1 + t) ^ K * (1 + t) ^ K = (1 + t) ^ (2 * (K : ℝ)) := by
        have h1t : 0 ≤ 1 + t := by linarith
        rw [← pow_add, show K + K = 2 * K by ring, ← Real.rpow_natCast (1 + t) (2 * K)]
        push_cast; rfl
      have h_step : ∀ j ∈ Finset.range (8 * (m + n) + 1),
          ((8 * (m + n)).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0
            (R.tensor m n (R.reflectConj m (R.shiftPos t m (F m)).1)
              (R.shiftPos t n (F n)).1) ≤
          P * C_s m * C_s n * (1 + t) ^ (2 * (K : ℝ)) := by
        intro j hj
        have hjK : j ≤ K := hj_le j hj
        have hKnn : 0 ≤ (1 + t) ^ K := pow_nonneg (by linarith) K
        have h2 := R.tensor_seminorm_le m n j
          (R.reflectConj m (R.shiftPos t m (F m)).1) (R.shiftPos t n (F n)).1
        have h_2j : ((2 : ℝ) ^ j) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hjK
        have h_binom_le : ((8 * (m + n)).choose j : ℝ) ≤ (2 : ℝ) ^ K := by
          have hsum_eq := Nat.sum_range_choose (8 * (m + n))
          have h_single : ((8 * (m + n)).choose j : ℝ) ≤
              ∑ l ∈ Finset.range (8 * (m + n) + 1), ((8 * (m + n)).choose l : ℝ) :=
            Finset.single_le_sum (f := fun l => ((8 * (m + n)).choose l : ℝ))
              (fun _ _ => Nat.cast_nonneg _) hj
          calc ((8 * (m + n)).choose j : ℝ)
              ≤ ∑ l ∈ Finset.range (8 * (m + n) + 1), ((8 * (m + n)).choose l : ℝ) := h_single
            _ = ((2 ^ (8 * (m + n)) : ℕ) : ℝ) := by exact_mod_cast hsum_eq
            _ = (2 : ℝ) ^ (8 * (m + n)) := by push_cast; rfl
            _ ≤ (2 : ℝ) ^ K := by
                refine pow_le_pow_right₀ (by norm_num) ?_
                have hkb := hK_big m hm n hn
                omega
        have hA : (∑ a ∈ Finset.range (j + 1),
            SchwartzMap.seminorm ℂ a 0 (R.reflectConj m (R.shiftPos t m (F m)).1)) ≤
            ((K + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K := by
          calc (∑ a ∈ Finset.range (j + 1),
              SchwartzMap.seminorm ℂ a 0 (R.reflectConj m (R.shiftPos t m (F m)).1))
              ≤ ∑ a ∈ Finset.range (j + 1),
                  SchwartzMap.seminorm ℂ a 0 (R.shiftPos t m (F m)).1 :=
                Finset.sum_le_sum fun a _ => R.reflectConj_seminorm_le m a _
            _ ≤ ∑ _a ∈ Finset.range (j + 1), C_s m * (1 + t) ^ K :=
                Finset.sum_le_sum fun a ha => hC_s_bd m t ht a
                  (le_trans (by have := Finset.mem_range.mp ha; omega) hjK)
            _ = ((j + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K := by
                simp [Finset.sum_const]; ring
            _ ≤ ((K + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (by omega : j + 1 ≤ K + 1)) (hC_s_nn m)) hKnn
        have hB : (∑ b ∈ Finset.range (j + 1),
            SchwartzMap.seminorm ℂ b 0 (R.shiftPos t n (F n)).1) ≤
            ((K + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K := by
          calc (∑ b ∈ Finset.range (j + 1),
              SchwartzMap.seminorm ℂ b 0 (R.shiftPos t n (F n)).1)
              ≤ ∑ _b ∈ Finset.range (j + 1), C_s n * (1 + t) ^ K :=
                Finset.sum_le_sum fun b hb => hC_s_bd n t ht b
                  (le_trans (by have := Finset.mem_range.mp hb; omega) hjK)
            _ = ((j + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K := by
                simp [Finset.sum_const]; ring
            _ ≤ ((K + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (by omega : j + 1 ≤ K + 1)) (hC_s_nn n)) hKnn
        have hAB : (∑ a ∈ Finset.range (j + 1),
              SchwartzMap.seminorm ℂ a 0 (R.reflectConj m (R.shiftPos t m (F m)).1)) *
            (∑ b ∈ Finset.range (j + 1),
              SchwartzMap.seminorm ℂ b 0 (R.shiftPos t n (F n)).1) ≤
            (((K + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K) *
            (((K + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K) :=
          mul_le_mul hA hB
            (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_s_nn m)) hKnn)
        calc ((8 * (m + n)).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0
              (R.tensor m n (R.reflectConj m (R.shiftPos t m (F m)).1)
                (R.shiftPos t n (F n)).1)
            ≤ ((8 * (m + n)).choose j : ℝ) * (((2 : ℝ) ^ j) *
                ((∑ a ∈ Finset.range (j + 1),
                    SchwartzMap.seminorm ℂ a 0 (R.reflectConj m (R.shiftPos t m (F m)).1)) *
                  (∑ b ∈ Finset.range (j + 1),
                    SchwartzMap.seminorm ℂ b 0 (R.shiftPos t n (F n)).1))) :=
              mul_le_mul_of_nonneg_left
                (by rw [mul_assoc] at h2; exact h2) (Nat.cast_nonneg _)
          _ ≤ ((2 : ℝ) ^ K) * (((2 : ℝ) ^ K) *
                ((((K + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K) *
                 (((K + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K))) := by
              refine mul_le_mul h_binom_le
                (mul_le_mul h_2j hAB (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = P * C_s m * C_s n * (1 + t) ^ (2 * (K : ℝ)) := by
              dsimp [P]
              calc ((2 : ℝ) ^ K) * (((2 : ℝ) ^ K) *
                    ((((K + 1 : ℕ) : ℝ) * C_s m * (1 + t) ^ K) *
                     (((K + 1 : ℕ) : ℝ) * C_s n * (1 + t) ^ K)))
                  = (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)) *
                    ((2 : ℝ) ^ K * (2 : ℝ) ^ K) * C_s m * C_s n *
                    ((1 + t) ^ K * (1 + t) ^ K) := by ring
                _ = (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)) *
                    ((2 : ℝ) ^ K * (2 : ℝ) ^ K) * C_s m * C_s n *
                    (1 + t) ^ (2 * (K : ℝ)) := by rw [h_pow_r]
      have h_count : ((8 * (m + n) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        have hkb := hK_big m hm n hn
        exact_mod_cast hkb
      have h1 := h_E0 (m + n) (R.tensor m n (R.reflectConj m (R.shiftPos t m (F m)).1)
        (R.shiftPos t n (F n)).1)
      calc ‖C.S (m + n) (R.tensor m n (R.reflectConj m (R.shiftPos t m (F m)).1)
              (R.shiftPos t n (F n)).1)‖
          ≤ C_E0 ^ (m + n) * ∑ j ∈ Finset.range (8 * (m + n) + 1),
              ((8 * (m + n)).choose j : ℝ) * SchwartzMap.seminorm ℂ j 0
                (R.tensor m n (R.reflectConj m (R.shiftPos t m (F m)).1)
                  (R.shiftPos t n (F n)).1) := h1
        _ ≤ C_E0 ^ (m + n) * ∑ _j ∈ Finset.range (8 * (m + n) + 1),
              (P * C_s m * C_s n * (1 + t) ^ (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j hj => h_step j hj) (pow_nonneg hC_E0.le _)
        _ = C_E0 ^ (m + n) * (((8 * (m + n) + 1 : ℕ) : ℝ) *
              (P * C_s m * C_s n * (1 + t) ^ (2 * (K : ℝ)))) := by
            simp [Finset.sum_const]
        _ ≤ C_E0 ^ (m + n) * ((K : ℝ) *
              (P * C_s m * C_s n * (1 + t) ^ (2 * (K : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h_count
                (mul_nonneg (mul_nonneg (mul_nonneg hP_nn (hC_s_nn m)) (hC_s_nn n))
                  (Real.rpow_nonneg (by linarith) _)))
              (pow_nonneg hC_E0.le _)
        _ = (C_E0 ^ (m + n) * KK * C_s m * C_s n) * (1 + t) ^ (2 * (K : ℝ)) := by
            dsimp [KK]
            ring
    · intro m _ hm
      have hm0 : (borchersShift R t F) m = 0 := DFinsupp.notMem_support_iff.mp hm
      rw [hm0]
      refine Finset.sum_eq_zero fun n _ => ?_
      simpa using termEval_smul_left C R m n 0 0 ((borchersShift R t) F n)
  have h_final : M_bd * (1 + t) ^ (2 * (K : ℝ)) ≤ C₀ ^ 2 * (1 + t) ^ (2 * (K : ℝ)) :=
    mul_le_mul_of_nonneg_right hM_le_sq (Real.rpow_nonneg (by linarith) _)
  exact le_trans h_re_le (le_trans h_norm_le h_final)

/-- Package `(C, R)` and the RP/symmetry/clustering axioms into `OSBorchers.EuclideanPreData BorchersPos`. -/
noncomputable def buildBorchersPreData (C : ContinuumSchwingerOS) (R : ReflectTensorData)
    (h_herm : ∀ F G : BorchersPos, borchersForm C R G F = star (borchersForm C R F G))
    (h_rp : ∀ F : BorchersPos, 0 ≤ (borchersForm C R F F).re)
    (h_symm : ∀ t : ℝ, 0 ≤ t → ∀ F G : BorchersPos,
      borchersForm C R F (borchersShift R t G) = borchersForm C R (borchersShift R t F) G)
    (h_cluster : ∀ t : ℝ, 0 ≤ t → ∀ F : BorchersPos,
      borchersForm C R borchersVac F = 0 →
      (borchersForm C R (borchersShift R t F) (borchersShift R t F)).re ≤
        Real.exp (-2 * C.cluster_rate * t) * (borchersForm C R F F).re) :
    EuclideanPreData BorchersPos where
  B := borchersForm C R
  B_add_left := borchersForm_add_left C R
  B_smul_left := borchersForm_smul_left C R
  B_add_right := borchersForm_add_right C R
  B_smul_right := borchersForm_smul_right C R
  B_herm := h_herm
  B_nonneg := h_rp
  e₀ := borchersVac
  B_vac := borchersForm_vac C R
  θ := borchersShift R
  θ_vac := borchersShift_vac R
  θ_symm := h_symm
  θ_add := borchersShift_add R
  θ_poly := borchers_E0_poly_bound C R
  Δ := C.cluster_rate
  Δ_pos := C.cluster_rate_pos
  θ_decay := h_cluster

end Imscribing.YangMills.BorchersSchwinger

#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_zero_left
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_add_left
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_smul_left
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_add_right
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_smul_right
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_add_left
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_smul_left
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_zero_left'
#print axioms Imscribing.YangMills.BorchersSchwinger.termEval_zero_right'
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_mapRange_invariant
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_add_right
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_smul_right
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersForm_vac
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersShift_vac
#print axioms Imscribing.YangMills.BorchersSchwinger.borchersShift_add
#print axioms Imscribing.YangMills.BorchersSchwinger.borchers_E0_poly_bound
