module

import Mathlib
import Imscribing.EtaSpectralWeld

/-!
# Exact Constrained Choi Factorization for the η Spectral Weld

Formalizes the complete solution of the constrained positive spectral
factorization equation:
  C_η ≥ 0,   (E_ηᵀ ⊗ I) C_η (E_ηᵀ ⊗ I)ᴴ = (I ⊗ T_W) C_η (I ⊗ T_W),
corresponding to `S_η(E_η X E_ηᴴ) = T_W S_η(X) T_W` for `T_W = T_Wᴴ`.

Main results:
1. `choiCovConstraint_eq_zero_iff`: exact equivalence between the Choi linear
   constraint and superoperator covariance `IsCovariant T_W E_η Φ`.
2. `covariant_of_unitary_kraus` & `covariant_of_strong_intertwine`: sufficiency
   of Kraus unitary intertwining `T_W K_α = ∑_β U_{αβ} K_β E_η` and strong
   intertwining `U = I`.
3. `normal_ker_sq_eq_ker`, `jordan_absorption_unitary`,
   `jordan_absorption_strong`: automatic annihilation of all non-terminal
   vectors in any Jordan chain for every unitary channel matrix `U`.
4. `eigenchannel_modulus_condition`: for `T_W ≥ 0`, every surviving eigenchannel
   forces `λ c = ‖λ‖ ∈ σ_p(T_W)`.
5. `sylvester_outer_solution`, `sylvester_sum_solution`,
   `gramOp_block_orth`, `strong_intertwine_iff_shared_real_eigenvalue`:
   closed-form Sylvester parametrization, block-diagonal Gram metric `G_η`,
   exact kernel identity `ker G_η = ker J_η`, and sharp existence criterion.
6. `jordan2_strong_intertwine_iff`, `jordan2_minimal_kraus`: complete
   instantiation on the 2×2 non-Hermitian Jordan witness `[[λ, 1], [0, λ]]`,
   giving `G_η = Q₂`, `K P₂ = 0`, `K N₂ = 0`, `K J₂ = -K`, and
   `ker G_η = ran P₂ = ran N₂`, alongside `eta2_jordan2` showing raw
   `J₂`-conjugation leaves the Jordan block defective.
-/

namespace Imscribing.EtaChoiFactorization

open Matrix
open scoped ComplexOrder BigOperators

noncomputable section Definitions

variable {d h m : ℕ}

/-- Completely positive map in Kraus form `Φ(X) = ∑_α K_α X K_αᴴ`. -/
def krausChannel (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  ∑ α : Fin m, K α * X * (K α)ᴴ

/-- Choi matrix `C_{ia, jb} = Φ(|e_i⟩⟨e_j|)_{a, b}`. -/
def choiOfChannel (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin h) (Fin h) ℂ) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Choi matrix of a Kraus channel. -/
def choiOfKraus (K : Fin m → Matrix (Fin h) (Fin d) ℂ) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  choiOfChannel (krausChannel K)

/-- Gram operator `G_η = ∑_α K_αᴴ K_α`. -/
def gramOp (K : Fin m → Matrix (Fin h) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ α : Fin m, (K α)ᴴ * K α

/-- Stinespring column operator `J_η v = ⨁_α K_α v`. -/
def stinespringCol (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (v : Fin d → ℂ) : Fin m × Fin h → ℂ :=
  fun p => (K p.1 *ᵥ v) p.2

/-- Superoperator transfer covariance `Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W`. -/
def IsCovariant (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin h) (Fin h) ℂ) : Prop :=
  ∀ X : Matrix (Fin d) (Fin d) ℂ, Φ (Eη * X * Eηᴴ) = TW * Φ X * TW

/-- Linear Choi covariance residual:
    `(E_ηᵀ ⊗ I) C (E_ηᵀ ⊗ I)ᴴ - (I ⊗ T_W) C (I ⊗ T_W)ᴴ`. -/
def choiCovConstraint (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  let L := Matrix.kroneckerMap (· * ·) Eη.transpose (1 : Matrix (Fin h) (Fin h) ℂ)
  let R := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d) (Fin d) ℂ) TW
  L * C * Lᴴ - R * C * Rᴴ

end Definitions

section ChoiCovariance

variable {d h m : ℕ}

private lemma star_dot_self_eq_zero {n : Type*} [Fintype n] {x : n → ℂ} (h : star x ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have hre : ∑ k : n, ‖x k‖ ^ 2 = 0 := by
    have := congrArg Complex.re h
    simp only [dotProduct, Complex.re_sum, Complex.zero_re] at this
    convert this using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hre i (Finset.mem_univ i)))

private lemma star_dot_self_re_pos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hx (funext hall)
  have hrew : (star x ⬝ᵥ x).re = ∑ k : Fin n, ‖x k‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hrew]
  exact Finset.sum_pos' (fun k _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma star_dot_self_im_zero {n : ℕ} (x : Fin n → ℂ) : (star x ⬝ᵥ x).im = 0 := by
  simp only [dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

private lemma mat_eq_sum_single (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp_all [hj]
      <;>
      (try aesop)
      <;>
      (try simp_all [Matrix.single_apply])
      <;>
      (try ring_nf)
      <;>
      (try norm_num)
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by
      simp_all [hi]
      <;>
      (try aesop)
      <;>
      (try simp_all [Matrix.single_apply])
      <;>
      (try ring_nf)
      <;>
      (try norm_num)
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Explicit rank-sum form of the Choi matrix of a Kraus channel. -/
theorem choiOfKraus_apply (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (p q : Fin d × Fin h) :
    choiOfKraus K p q = ∑ α : Fin m, K α p.2 p.1 * star (K α q.2 q.1) := by
  unfold choiOfKraus choiOfChannel krausChannel
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  show ∑ l : Fin d, (∑ k : Fin d, K α p.2 k * Matrix.single p.1 q.1 (1 : ℂ) k l) *
      (K α)ᴴ l q.2 = K α p.2 p.1 * star (K α q.2 q.1)
  rw [Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single p.1]
    · simp [Matrix.single_apply, Matrix.conjTranspose_apply]
    · intro k _ hk; simp [Matrix.single_apply, Ne.symm hk]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  · intro l _ hl
    have h0 : ∑ k : Fin d, K α p.2 k * Matrix.single p.1 q.1 (1 : ℂ) k l = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [Matrix.single_apply, Ne.symm hl]
    rw [h0, zero_mul]
  · intro hq; exact absurd (Finset.mem_univ q.1) hq

/-- Every Kraus Choi matrix is positive semidefinite. -/
theorem choiOfKraus_posSemidef (K : Fin m → Matrix (Fin h) (Fin d) ℂ) :
    (choiOfKraus K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, choiOfKraus_apply, star_sum,
      StarMul.star_mul, star_star]
  · intro x
    have hsum :
        star x ⬝ᵥ (choiOfKraus K *ᵥ x) =
          ∑ α : Fin m, star (∑ p : Fin d × Fin h, star (K α p.2 p.1) * x p) *
            (∑ p : Fin d × Fin h, star (K α p.2 p.1) * x p) := by
      simp only [dotProduct, Matrix.mulVec, choiOfKraus_apply, Finset.mul_sum,
        Finset.sum_mul]
      calc ∑ p : Fin d × Fin h, ∑ q : Fin d × Fin h, ∑ α : Fin m,
              star (x p) * (K α p.2 p.1 * star (K α q.2 q.1) * x q)
          = ∑ p : Fin d × Fin h, ∑ α : Fin m, ∑ q : Fin d × Fin h,
              star (x p) * (K α p.2 p.1 * star (K α q.2 q.1) * x q) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ α : Fin m, ∑ p : Fin d × Fin h, ∑ q : Fin d × Fin h,
              star (x p) * (K α p.2 p.1 * star (K α q.2 q.1) * x q) := Finset.sum_comm
        _ = ∑ α : Fin m, ∑ p : Fin d × Fin h, ∑ q : Fin d × Fin h,
              star (star (K α p.2 p.1) * x p) * (star (K α q.2 q.1) * x q) :=
              Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun q _ => by
                  simp only [StarMul.star_mul, star_star]; ring
        _ = _ := by
              refine Finset.sum_congr rfl fun α _ => ?_
              simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
    rw [hsum]
    refine Finset.sum_nonneg fun α _ => ?_
    set z := ∑ p : Fin d × Fin h, star (K α p.2 p.1) * x p
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _,
      by rw [Complex.ofReal_im]⟩

/-- Channel reconstruction from its Choi matrix. -/
theorem channel_eq_from_choi (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin h) :
    Φ X a b = ∑ i : Fin d, ∑ j : Fin d, X i j * choiOfChannel Φ (i, a) (j, b) := by
  conv_lhs => rw [mat_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiOfChannel]

/-- Exact equivalence between the Choi linear covariance equation (1) and
    superoperator covariance `Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W` for Hermitian `T_W`. -/
theorem choiCovConstraint_eq_zero_iff
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ) :
    choiCovConstraint TW Eη (choiOfChannel Φ) = 0 ↔ IsCovariant TW Eη Φ := by
  set L := Matrix.kroneckerMap (· * ·) Eη.transpose (1 : Matrix (Fin h) (Fin h) ℂ)
  set R := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d) (Fin d) ℂ) TW
  have hLHS : ∀ (k l : Fin d) (a b : Fin h),
      (L * choiOfChannel Φ * Lᴴ) (k, a) (l, b) =
        Φ (Eη * Matrix.single k l (1 : ℂ) * Eηᴴ) a b := by
    intro k l a b
    rw [channel_eq_from_choi Φ (Eη * Matrix.single k l (1 : ℂ) * Eηᴴ) a b]
    have hE : ∀ i j : Fin d,
        (Eη * Matrix.single k l (1 : ℂ) * Eηᴴ) i j = Eη i k * star (Eη j l) := by
      intro i j
      show ∑ s : Fin d, (∑ r : Fin d, Eη i r * Matrix.single k l (1 : ℂ) r s) * Eηᴴ s j =
        Eη i k * star (Eη j l)
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single k]
        · simp [Matrix.single_apply, Matrix.conjTranspose_apply]
        · intro r _ hr; simp [Matrix.single_apply, Ne.symm hr]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro s _ hs
        have h0 : ∑ r : Fin d, Eη i r * Matrix.single k l (1 : ℂ) r s = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Matrix.single_apply, Ne.symm hs]
        rw [h0, zero_mul]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    simp_rw [hE]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hsumL :
        ∑ i : Fin d, ∑ a' : Fin h,
          (∑ i' : Fin d, ∑ a'' : Fin h,
            Eη i' k * (if a = a'' then 1 else 0) * choiOfChannel Φ (i', a'') (i, a')) *
          star (Eη i l * (if b = a' then 1 else 0)) =
        ∑ i : Fin d, ∑ i' : Fin d,
          Eη i' k * choiOfChannel Φ (i', a) (i, b) * star (Eη i l) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [if_true, mul_one]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a'' _ ha''; simp [Ne.symm ha'']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [Ne.symm ha']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsumL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hRHS : ∀ (k l : Fin d) (a b : Fin h),
      (R * choiOfChannel Φ * Rᴴ) (k, a) (l, b) =
        (TW * Φ (Matrix.single k l (1 : ℂ)) * TW) a b := by
    intro k l a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, choiOfChannel]
    have hT : ∀ r s : Fin h, star (TW s r) = TW r s := fun r s =>
      congrFun (congrFun hTW.eq r) s
    rw [Finset.sum_eq_single l]
    · simp only [if_true, one_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [hT b' b]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [Ne.symm hj']
    · intro hl; exact absurd (Finset.mem_univ l) hl
  constructor
  · intro hC X
    have hEq : ∀ (k l : Fin d) (a b : Fin h),
        Φ (Eη * Matrix.single k l (1 : ℂ) * Eηᴴ) a b =
          (TW * Φ (Matrix.single k l (1 : ℂ)) * TW) a b := by
      intro k l a b
      have h0 : choiCovConstraint TW Eη (choiOfChannel Φ) (k, a) (l, b) = 0 := by
        rw [hC]; rfl
      have hsub : (L * choiOfChannel Φ * Lᴴ) (k, a) (l, b) =
          (R * choiOfChannel Φ * Rᴴ) (k, a) (l, b) := sub_eq_zero.mp h0
      rw [hLHS, hRHS] at hsub
      exact hsub
    conv_lhs => rw [mat_eq_sum_single X]
    conv_rhs => rw [mat_eq_sum_single X]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ext a b
    exact hEq k l a b
  · intro hcov
    ext ⟨k, a⟩ ⟨l, b⟩
    change (L * choiOfChannel Φ * Lᴴ) (k, a) (l, b) -
      (R * choiOfChannel Φ * Rᴴ) (k, a) (l, b) = 0
    rw [hLHS, hRHS, hcov (Matrix.single k l 1), sub_self]

end ChoiCovariance

section KrausUnitaryAndJordan

variable {d h m : ℕ}

/-- Unitary Kraus intertwining `T_W K_α = ∑_β U_{αβ} K_β E_η` implies
    superoperator covariance `Φ(E_η X E_ηᴴ) = T_W Φ(X) T_W`. -/
theorem covariant_of_unitary_kraus
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1)
    (hInt : ∀ α : Fin m, TW * K α = ∑ β : Fin m, U α β • (K β * Eη)) :
    IsCovariant TW Eη (krausChannel K) := by
  intro X
  unfold krausChannel
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ α : Fin m,
      TW * (K α * X * (K α)ᴴ) * TW =
        ∑ β : Fin m, ∑ γ : Fin m, (U α β * star (U α γ)) •
          (K β * (Eη * X * Eηᴴ) * (K γ)ᴴ) := by
    intro α
    have hL : TW * (K α * X * (K α)ᴴ) * TW = (TW * K α) * X * (TW * K α)ᴴ := by
      rw [Matrix.conjTranspose_mul, hTW.eq]
      simp only [Matrix.mul_assoc]
    rw [hL, hInt α, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      mul_comm (star (U α γ)) (U α β)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  symm
  calc ∑ β : Fin m, ∑ α : Fin m, ∑ γ : Fin m, (U α β * star (U α γ)) •
          (K β * (Eη * X * Eηᴴ) * (K γ)ᴴ)
      = ∑ β : Fin m, ∑ γ : Fin m, (∑ α : Fin m, star (U α γ) * U α β) •
          (K β * (Eη * X * Eηᴴ) * (K γ)ᴴ) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_comm]
    _ = ∑ β : Fin m, ∑ γ : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) γ β •
          (K β * (Eη * X * Eηᴴ) * (K γ)ᴴ) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
          have h := congrFun (congrFun hU γ) β
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
          rw [h]
    _ = ∑ β : Fin m, K β * (Eη * X * Eηᴴ) * (K β)ᴴ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_eq_single β]
          · simp
          · intro γ _ hγ; simp [Matrix.one_apply, hγ]
          · intro hβ; exact absurd (Finset.mem_univ β) hβ

/-- Strong Kraus intertwining `T_W K_α = K_α E_η` implies superoperator covariance. -/
theorem covariant_of_strong_intertwine
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (hInt : ∀ α : Fin m, TW * K α = K α * Eη) :
    IsCovariant TW Eη (krausChannel K) := by
  refine covariant_of_unitary_kraus TW hTW Eη K 1 (by simp) fun α => ?_
  rw [Finset.sum_eq_single α]
  · simp [hInt α]
  · intro β _ hβ; simp [Matrix.one_apply, Ne.symm hβ]
  · intro hα; exact absurd (Finset.mem_univ α) hα

/-- For any normal matrix `M` (`Mᴴ M = M Mᴴ`), `M² x = 0` implies `M x = 0`. -/
theorem normal_ker_sq_eq_ker {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hNorm : Mᴴ * M = M * Mᴴ) (x : n → ℂ)
    (hsq : M *ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 := by
  have h1 : star (Mᴴ *ᵥ (M *ᵥ x)) ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ x)) = 0 := by
    have hnorm_eq :
        star (Mᴴ *ᵥ (M *ᵥ x)) ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ x)) =
          star (M *ᵥ (M *ᵥ x)) ⬝ᵥ (M *ᵥ (M *ᵥ x)) := by
      have hA : star (Mᴴ *ᵥ (M *ᵥ x)) ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ x)) =
          star (M *ᵥ x) ⬝ᵥ ((M * Mᴴ) *ᵥ (M *ᵥ x)) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      have hB : star (M *ᵥ (M *ᵥ x)) ⬝ᵥ (M *ᵥ (M *ᵥ x)) =
          star (M *ᵥ x) ⬝ᵥ ((Mᴴ * M) *ᵥ (M *ᵥ x)) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [hA, hB, hNorm]
    rw [hnorm_eq, hsq, dotProduct_zero]
  have hMh_zero : Mᴴ *ᵥ (M *ᵥ x) = 0 := star_dot_self_eq_zero h1
  have hMx2 : star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = 0 := by
    calc star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)
        = (star x ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ x) := by rw [Matrix.star_mulVec]
      _ = star x ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hMh_zero, dotProduct_zero]
  exact star_dot_self_eq_zero hMx2

private lemma stinespring_intertwine_mat
    (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ)
    (hInt : ∀ α : Fin m, TW * K α = ∑ β : Fin m, U α β • (K β * Eη))
    (v : Fin d → ℂ) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) TW *ᵥ stinespringCol K v =
      Matrix.kroneckerMap (· * ·) U (1 : Matrix (Fin h) (Fin h) ℂ) *ᵥ
        stinespringCol K (Eη *ᵥ v) := by
  funext ⟨α, a⟩
  have hL :
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) TW *ᵥ stinespringCol K v) (α, a) =
        ((TW * K α) *ᵥ v) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, stinespringCol, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_eq_single α]
    · simp only [if_true, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  have hR :
      ((∑ β : Fin m, U α β • (K β * Eη)) *ᵥ v) a =
        (Matrix.kroneckerMap (· * ·) U (1 : Matrix (Fin h) (Fin h) ℂ) *ᵥ
          stinespringCol K (Eη *ᵥ v)) (α, a) := by
    trans ∑ β : Fin m, U α β * (K β *ᵥ (Eη *ᵥ v)) a
    · simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, stinespringCol]
      rw [eq_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [if_true, one_mul, mul_one]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ a) h
  rw [hL, hInt α, hR]

/-- Unitary Jordan absorption: under `T_W K_α = ∑_β U_{αβ} K_β E_η` with
    Hermitian `T_W` and unitary `U`, every non-terminal vector of any Jordan
    chain lies in `ker J_η`, and the terminal vector maps into
    `ker (I ⊗ T_W - λ (U ⊗ I))`. -/
theorem jordan_absorption_unitary {r : ℕ}
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hInt : ∀ α : Fin m, TW * K α = ∑ β : Fin m, U α β • (K β * Eη))
    (lam : ℂ) (v : Fin (r + 1) → (Fin d → ℂ))
    (h0 : (Eη - lam • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v 0 = 0)
    (hstep : ∀ j : Fin r, (Eη - lam • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v j.succ = v j.castSucc) :
    let IT := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) TW
    let UI := Matrix.kroneckerMap (· * ·) U (1 : Matrix (Fin h) (Fin h) ℂ)
    let M := IT - lam • UI
    (∀ j : Fin r, stinespringCol K (v j.castSucc) = 0) ∧
    M *ᵥ stinespringCol K (v (Fin.last r)) = 0 := by
  intro IT UI M
  have hIT_h : ITᴴ = IT := by
    ext ⟨α, a⟩ ⟨β, b⟩
    simp only [IT, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      StarMul.star_mul]
    have hT : star (TW b a) = TW a b := congrFun (congrFun hTW.eq a) b
    rw [hT]
    by_cases hαβ : α = β <;> simp [hαβ, eq_comm]
  have hUI_h : UIᴴ = Matrix.kroneckerMap (· * ·) Uᴴ (1 : Matrix (Fin h) (Fin h) ℂ) := by
    ext ⟨α, a⟩ ⟨β, b⟩
    simp only [UI, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      StarMul.star_mul]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hcomm : IT * UI = UI * IT := by
    ext ⟨α, a⟩ ⟨β, b⟩
    simp only [IT, UI, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · simp only [if_true, one_mul]
      symm
      rw [Finset.sum_eq_single β]
      · simp only [if_true, mul_one]
        rw [Finset.sum_eq_single a]
        · simp only [if_true, mul_one]
          symm
          rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro b' _ hb'; simp [hb']
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro γ _ hγ; refine Finset.sum_eq_zero fun c _ => by simp [hγ]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
    · intro γ _ hγ; refine Finset.sum_eq_zero fun c _ => by simp [Ne.symm hγ]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  have hcomm_adj : IT * UIᴴ = UIᴴ * IT := by
    have h := congrArg Matrix.conjTranspose hcomm
    simp only [Matrix.conjTranspose_mul, hIT_h] at h
    exact h.symm
  have hUI_unit1 : UIᴴ * UI = 1 := by
    rw [hUI_h]
    ext ⟨α, a⟩ ⟨β, b⟩
    simp only [UI, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    have hsum :
        ∑ γ : Fin m, ∑ c : Fin h,
          Uᴴ α γ * (if a = c then 1 else 0) * (U γ β * (if c = b then 1 else 0)) =
        (Uᴴ * U) α β * (if a = b then 1 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [hab]
      · intro c _ hc; simp [Ne.symm hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum, hU1]
    simp [Matrix.one_apply]; by_cases hα : α = β <;> by_cases ha : a = b <;> simp [hα, ha]
  have hUI_unit2 : UI * UIᴴ = 1 := by
    rw [hUI_h]
    ext ⟨α, a⟩ ⟨β, b⟩
    simp only [UI, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    have hsum :
        ∑ γ : Fin m, ∑ c : Fin h,
          U α γ * (if a = c then 1 else 0) * (Uᴴ γ β * (if c = b then 1 else 0)) =
        (U * Uᴴ) α β * (if a = b then 1 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [hab]
      · intro c _ hc; simp [Ne.symm hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum, hU2]
    simp [Matrix.one_apply]; by_cases hα : α = β <;> by_cases ha : a = b <;> simp [hα, ha]
  have hM_norm : Mᴴ * M = M * Mᴴ := by
    have hMh : Mᴴ = IT - star lam • UIᴴ := by
      simp [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hIT_h]
    rw [hMh]
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hcomm, hcomm_adj, hUI_unit1, hUI_unit2, mul_comm (star lam) lam]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM_comm_UI : M * UI = UI * M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hcomm]
  have hUI_inj : ∀ x : Fin m × Fin h → ℂ, UI *ᵥ x = 0 → x = 0 := by
    intro x hx
    calc x = (1 : Matrix (Fin m × Fin h) (Fin m × Fin h) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (UIᴴ * UI) *ᵥ x := by rw [hUI_unit1]
      _ = UIᴴ *ᵥ (UI *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx, Matrix.mulVec_zero]
  have hJ_lin : ∀ w₁ w₂ : Fin d → ℂ,
      stinespringCol K (w₁ - lam • w₂) = stinespringCol K w₁ - lam • stinespringCol K w₂ := by
    intro w₁ w₂; funext ⟨α, a⟩
    simp [stinespringCol, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hM_rel : ∀ w : Fin d → ℂ,
      M *ᵥ stinespringCol K w = UI *ᵥ stinespringCol K ((Eη - lam • 1) *ᵥ w) := by
    intro w
    change (IT - lam • UI) *ᵥ stinespringCol K w = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
      stinespring_intertwine_mat TW Eη K U hInt w,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_lin,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
  -- Prove by induction on k : ℕ (k ≤ r) that M *ᵥ J(v k) = 0, and if k > 0 then J(v (k-1)) = 0
  have hind : ∀ k : ℕ, (hk : k ≤ r) →
      M *ᵥ stinespringCol K (v ⟨k, Nat.lt_succ_of_le hk⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hM_rel, show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)) = 0 from rfl, h0]
      have hsc0 : stinespringCol K 0 = 0 := by
        funext p; simp [stinespringCol]
      rw [hsc0, Matrix.mulVec_zero]
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep_k : (Eη - lam • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
          v ⟨k + 1, Nat.lt_succ_of_le hk⟩ = v ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
        hstep ⟨k, hk⟩
      have hsq : M *ᵥ (M *ᵥ stinespringCol K (v ⟨k + 1, Nat.lt_succ_of_le hk⟩)) = 0 := by
        rw [hM_rel, hstep_k, Matrix.mulVec_mulVec, hM_comm_UI, ← Matrix.mulVec_mulVec, hprev,
          Matrix.mulVec_zero]
      exact normal_ker_sq_eq_ker M hM_norm (stinespringCol K (v ⟨k + 1, Nat.lt_succ_of_le hk⟩)) hsq
  refine ⟨?_, ?_⟩
  · intro j
    have hnext := hind (j.val + 1) (Nat.succ_le_of_lt j.isLt)
    rw [hM_rel, show (⟨j.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt j.isLt)⟩ : Fin (r + 1)) =
      j.succ from rfl, hstep j] at hnext
    exact hUI_inj _ hnext
  · exact hind r (le_refl r)

/-- Strong intertwining Jordan absorption (`U = 1`). -/
theorem jordan_absorption_strong {r : ℕ}
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (hInt : ∀ α : Fin m, TW * K α = K α * Eη)
    (lam : ℂ) (v : Fin (r + 1) → (Fin d → ℂ))
    (h0 : (Eη - lam • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v 0 = 0)
    (hstep : ∀ j : Fin r, (Eη - lam • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v j.succ = v j.castSucc) :
    (∀ (j : Fin r) (α : Fin m), K α *ᵥ v j.castSucc = 0) ∧
    (∀ α : Fin m, TW *ᵥ (K α *ᵥ v (Fin.last r)) = lam • (K α *ᵥ v (Fin.last r))) := by
  have hU_int : ∀ α : Fin m, TW * K α =
      ∑ β : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) α β • (K β * Eη) := by
    intro α
    rw [Finset.sum_eq_single α]
    · simp [hInt α]
    · intro β _ hβ; simp [Matrix.one_apply, Ne.symm hβ]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  have h_jordan := jordan_absorption_unitary TW hTW Eη K 1 (by simp) (by simp) hU_int lam v h0 hstep
  dsimp only at h_jordan
  refine ⟨?_, ?_⟩
  · intro j α
    funext a
    exact congrFun (h_jordan.1 j) (α, a)
  · intro α
    funext a
    have hm := congrFun h_jordan.2 (α, a)
    have hL :
        ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) TW -
          lam • Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ)
            (1 : Matrix (Fin h) (Fin h) ℂ)) *ᵥ stinespringCol K (v (Fin.last r))) (α, a) =
        (TW *ᵥ (K α *ᵥ v (Fin.last r))) a - lam * (K α *ᵥ v (Fin.last r)) a := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hA :
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) TW *ᵥ
              stinespringCol K (v (Fin.last r))) (α, a) =
            (TW *ᵥ (K α *ᵥ v (Fin.last r))) a := by
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, stinespringCol]
        rw [Finset.sum_eq_single α]
        · simp only [if_true, one_mul]
        · intro β _ hβ; simp [Ne.symm hβ]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      have hB :
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ)
              (1 : Matrix (Fin h) (Fin h) ℂ) *ᵥ stinespringCol K (v (Fin.last r))) (α, a) =
            (K α *ᵥ v (Fin.last r)) a := by
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, stinespringCol]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single a]
          · simp only [if_true, one_mul]
          · intro b _ hb; simp [Ne.symm hb]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro β _ hβ; simp [Ne.symm hβ]
        · intro hα; exact absurd (Finset.mem_univ α) hα
      rw [hA, hB]
    rw [hL] at hm
    exact sub_eq_zero.mp hm

/-- For `T_W ≥ 0` and unit-modulus `c`, any nonzero eigenchannel eigenvector
    `T_W ψ = (λ c) ψ` forces `λ c = ‖λ‖`. -/
theorem eigenchannel_modulus_condition
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.PosSemidef)
    (lam c : ℂ) (hc : ‖c‖ = 1)
    (ψ : Fin h → ℂ) (hψ : ψ ≠ 0) (heig : TW *ᵥ ψ = (lam * c) • ψ) :
    lam * c = (‖lam‖ : ℂ) := by
  have hnorm_pos : 0 < (star ψ ⬝ᵥ ψ).re := star_dot_self_re_pos hψ
  have hq : 0 ≤ star ψ ⬝ᵥ (TW *ᵥ ψ) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hTW).2 ψ
  rw [heig, dotProduct_smul, smul_eq_mul] at hq
  have hdot_real : (star ψ ⬝ᵥ ψ).im = 0 := star_dot_self_im_zero ψ
  rw [Complex.nonneg_iff] at hq
  have hre : 0 ≤ (lam * c).re * (star ψ ⬝ᵥ ψ).re := by
    have := hq.1
    rw [Complex.mul_re, hdot_real, mul_zero, sub_zero] at this
    exact this
  have him : (lam * c).im * (star ψ ⬝ᵥ ψ).re = 0 := by
    have := hq.2.symm
    rw [Complex.mul_im, hdot_real, mul_zero, zero_add] at this
    exact this
  have hlc_re : 0 ≤ (lam * c).re := nonneg_of_mul_nonneg_left hre hnorm_pos
  have hlc_im : (lam * c).im = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hnorm_pos)
  have hlc_eq : lam * c = ((lam * c).re : ℂ) := Complex.ext (Complex.ofReal_re _).symm hlc_im
  have hnorm_eq : ‖lam * c‖ = ‖lam‖ := by rw [norm_mul, hc, mul_one]
  have hre_eq : (lam * c).re = ‖lam‖ := by
    rw [← hnorm_eq, hlc_eq, Complex.norm_real, Real.norm_of_nonneg hlc_re, Complex.ofReal_re]
  rw [hlc_eq, hre_eq]

end KrausUnitaryAndJordan

section SylvesterAndGram

variable {d h m : ℕ}

/-- Every rank-1 operator `|w⟩⟨φ|` with `T_W w = λ w` and `E_ηᴴ φ = conj(λ) φ`
    solves the Sylvester equation `T_W K = K E_η`. -/
theorem sylvester_outer_solution
    (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (lam : ℂ) (w : Fin h → ℂ) (φ : Fin d → ℂ)
    (hw : TW *ᵥ w = lam • w) (hφ : Eηᴴ *ᵥ φ = star lam • φ) :
    let K : Matrix (Fin h) (Fin d) ℂ := fun i j => w i * star (φ j)
    TW * K = K * Eη := by
  intro K
  ext i j
  have hL : (TW * K) i j = lam * w i * star (φ j) := by
    calc (TW * K) i j = ∑ k : Fin h, TW i k * (w k * star (φ j)) := rfl
      _ = (TW *ᵥ w) i * star (φ j) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      _ = lam * w i * star (φ j) := by rw [hw]; rfl
  have hR : (K * Eη) i j = w i * (lam * star (φ j)) := by
    calc (K * Eη) i j = w i * ∑ k : Fin d, star (φ k) * Eη k j := by
            simp only [Matrix.mul_apply, K, Finset.mul_sum, mul_assoc]
      _ = w i * star (∑ k : Fin d, Eηᴴ j k * φ k) := by
            congr 1
            simp only [star_sum, StarMul.star_mul, Matrix.conjTranspose_apply, star_star]
      _ = w i * star ((Eηᴴ *ᵥ φ) j) := rfl
      _ = w i * (lam * star (φ j)) := by
            rw [hφ]; simp only [Pi.smul_apply, smul_eq_mul, StarMul.star_mul, star_star]; ring
  rw [hL, hR]
  ring

/-- Arbitrary finite linear combinations of Sylvester rank-1 solutions solve
    `T_W K_α = K_α E_η`. -/
theorem sylvester_sum_solution {s : ℕ}
    (TW : Matrix (Fin h) (Fin h) ℂ) (Eη : Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin s → ℂ) (w : Fin s → Fin h → ℂ) (φ : Fin s → Fin d → ℂ)
    (hw : ∀ t : Fin s, TW *ᵥ w t = lam t • w t)
    (hφ : ∀ t : Fin s, Eηᴴ *ᵥ φ t = star (lam t) • φ t) :
    let K : Matrix (Fin h) (Fin d) ℂ := ∑ t : Fin s, (fun i j => w t i * star (φ t j))
    TW * K = K * Eη := by
  intro K
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun t _ =>
    sylvester_outer_solution TW Eη (lam t) (w t) (φ t) (hw t) (hφ t)

/-- The Gram metric relates directly to the Stinespring column inner product. -/
theorem gramOp_stinespring_inner (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (v w : Fin d → ℂ) :
    star (stinespringCol K v) ⬝ᵥ stinespringCol K w = star v ⬝ᵥ (gramOp K *ᵥ w) := by
  calc star (stinespringCol K v) ⬝ᵥ stinespringCol K w
      = ∑ α : Fin m, star (K α *ᵥ v) ⬝ᵥ (K α *ᵥ w) := by
          simp [dotProduct, stinespringCol, Fintype.sum_prod_type]
    _ = ∑ α : Fin m, star v ⬝ᵥ (((K α)ᴴ * K α) *ᵥ w) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star v ⬝ᵥ (gramOp K *ᵥ w) := by
          simp only [gramOp, Matrix.sum_mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]

/-- The Gram operator is always positive semidefinite. -/
theorem gramOp_posSemidef (K : Fin m → Matrix (Fin h) (Fin d) ℂ) :
    (gramOp K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · change (gramOp K)ᴴ = gramOp K
    simp [gramOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  · rw [← gramOp_stinespring_inner]
    simp only [dotProduct]
    refine Finset.sum_nonneg fun p _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _,
      by rw [Complex.ofReal_im]⟩

/-- `ker G_η = ker J_η`. -/
theorem ker_gramOp_eq_ker_stinespring (K : Fin m → Matrix (Fin h) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    gramOp K *ᵥ v = 0 ↔ stinespringCol K v = 0 := by
  constructor
  · intro hG
    have h0 : star (stinespringCol K v) ⬝ᵥ stinespringCol K v = 0 := by
      rw [gramOp_stinespring_inner, hG, dotProduct_zero]
    exact star_dot_self_eq_zero h0
  · intro hJ
    have hq : ∀ u : Fin d → ℂ, star u ⬝ᵥ (gramOp K *ᵥ v) = 0 := by
      intro u
      rw [← gramOp_stinespring_inner, hJ, dotProduct_zero]
    funext i
    have hi := hq (Pi.single i 1)
    rw [dotProduct, Finset.sum_eq_single i] at hi
    · simpa [Pi.single_apply] using hi
    · intro k _ hk; simp [Pi.single_apply, hk]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'

/-- Distinct eigenvalues of Hermitian `T_W` have orthogonal eigenvectors, so
    cross-eigenvalue terms vanish identically in the Gram operator `G_η`. -/
theorem gramOp_block_orth
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (lam₁ lam₂ : ℂ) (hne : lam₁ ≠ lam₂)
    (w₁ w₂ : Fin h → ℂ)
    (hw₁ : TW *ᵥ w₁ = lam₁ • w₁) (hw₂ : TW *ᵥ w₂ = lam₂ • w₂) :
    star w₁ ⬝ᵥ w₂ = 0 := by
  by_cases hz : w₁ = 0
  · simp [hz]
  · have h1 : star (TW *ᵥ w₁) ⬝ᵥ w₂ = star w₁ ⬝ᵥ (TW *ᵥ w₂) := by
      rw [Matrix.star_mulVec, hTW.eq, Matrix.dotProduct_mulVec]
    rw [hw₁, hw₂, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hpos : 0 < (star w₁ ⬝ᵥ w₁).re := star_dot_self_re_pos hz
    have hself : star (TW *ᵥ w₁) ⬝ᵥ w₁ = star w₁ ⬝ᵥ (TW *ᵥ w₁) := by
      rw [Matrix.star_mulVec, hTW.eq, Matrix.dotProduct_mulVec]
    rw [hw₁, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hself
    have hdot_ne : star w₁ ⬝ᵥ w₁ ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have hlam1_real : star lam₁ = lam₁ := mul_right_cancel₀ hdot_ne hself
    rw [hlam1_real] at h1
    have hsub : (lam₁ - lam₂) * (star w₁ ⬝ᵥ w₂) = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Sharp existence criterion for strong intertwining: for Hermitian `T_W`,
    there exists a nonzero `K` with `T_W K = K E_η` if and only if `T_W` and
    `E_ηᴴ` share a real eigenvalue `t`. -/
theorem strong_intertwine_iff_shared_real_eigenvalue
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (Eη : Matrix (Fin d) (Fin d) ℂ) :
    (∃ K : Matrix (Fin h) (Fin d) ℂ, K ≠ 0 ∧ TW * K = K * Eη) ↔
      ∃ t : ℝ,
        (∃ w : Fin h → ℂ, w ≠ 0 ∧ TW *ᵥ w = (t : ℂ) • w) ∧
        (∃ φ : Fin d → ℂ, φ ≠ 0 ∧ Eηᴴ *ᵥ φ = (t : ℂ) • φ) := by
  constructor
  · rintro ⟨K, hK_ne, hInt⟩
    set hbasis := hTW.eigenvectorBasis
    have hK_exists : ∃ k : Fin h, Kᴴ *ᵥ (hbasis k) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hK_ne
      ext i j
      -- Show `Kᴴ = 0` on the spanning eigenvector basis
      have hKh : Kᴴ = 0 := by
        ext a b
        have hv : ∀ v : EuclideanSpace ℂ (Fin h), Kᴴ *ᵥ v.ofLp = 0 := by
          intro v
          have hrep : v = ∑ k : Fin h, (@inner ℂ _ _ (hbasis k) v) • hbasis k :=
            (hbasis.sum_repr' v).symm
          have hof : v.ofLp = ∑ k : Fin h, (@inner ℂ _ _ (hbasis k) v) • (hbasis k).ofLp := by
            funext x
            have := congrArg (fun u : EuclideanSpace ℂ (Fin h) => u.ofLp x) hrep
            simpa using this
          rw [hof, Matrix.mulVec_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Matrix.mulVec_smul, hall k, smul_zero]
        have := congrFun (hv (EuclideanSpace.single b 1)) a
        simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply] using this
      have h := congrFun (congrFun hKh j) i
      simp only [Matrix.conjTranspose_apply, Matrix.zero_apply, star_eq_zero] at h
      exact h
    obtain ⟨k, hφ_ne⟩ := hK_exists
    set t := hTW.eigenvalues k
    set u : Fin h → ℂ := (hbasis k).ofLp
    have hu_ne : u ≠ 0 := by
      intro h0
      have hnorm : ‖hbasis k‖ = 1 := hbasis.orthonormal.1 k
      have hzero : hbasis k = 0 := by
        ext x; exact congrFun h0 x
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hu_eig : TW *ᵥ u = (t : ℂ) • u := by
      have hm := hTW.mulVec_eigenvectorBasis k
      change TW *ᵥ u = t • u at hm
      simpa [Complex.real_smul] using hm
    have hφ_eig : Eηᴴ *ᵥ (Kᴴ *ᵥ u) = (t : ℂ) • (Kᴴ *ᵥ u) := by
      have hconj : Kᴴ * TW = Eηᴴ * Kᴴ := by
        have h := congrArg Matrix.conjTranspose hInt
        simp only [Matrix.conjTranspose_mul, hTW.eq] at h
        exact h
      calc Eηᴴ *ᵥ (Kᴴ *ᵥ u)
          = (Eηᴴ * Kᴴ) *ᵥ u := Matrix.mulVec_mulVec _ _ _
        _ = (Kᴴ * TW) *ᵥ u := by rw [← hconj]
        _ = Kᴴ *ᵥ (TW *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Kᴴ *ᵥ ((t : ℂ) • u) := by rw [hu_eig]
        _ = (t : ℂ) • (Kᴴ *ᵥ u) := Matrix.mulVec_smul _ _ _
    exact ⟨t, ⟨u, hu_ne, hu_eig⟩, ⟨Kᴴ *ᵥ u, hφ_ne, hφ_eig⟩⟩
  · rintro ⟨t, ⟨w, hw_ne, hw_eig⟩, ⟨φ, hφ_ne, hφ_eig⟩⟩
    refine ⟨fun i j => w i * star (φ j), ?_, ?_⟩
    · intro h0
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hw_ne (funext hall)
      obtain ⟨j, hj⟩ : ∃ j, φ j ≠ 0 := by
        by_contra hall; push_neg at hall; exact hφ_ne (funext hall)
      have hij : w i * star (φ j) = 0 := congrFun (congrFun h0 i) j
      exact (mul_eq_zero.mp hij).elim hi (fun h => hj (star_eq_zero.mp h))
    · have hφ_star : Eηᴴ *ᵥ φ = star (t : ℂ) • φ := by
        simpa [Complex.star_def, Complex.conj_ofReal] using hφ_eig
      exact sylvester_outer_solution TW Eη (t : ℂ) w φ hw_eig hφ_star

end SylvesterAndGram

noncomputable section JordanWitness2x2

/-- 2×2 non-Hermitian Jordan witness `[[λ, 1], [0, λ]]` (`H_witness`). -/
def jordan2 (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![lam, 1], ![0, lam]]

/-- FP projector `P₂ = diag(1, 0)`. -/
def P2 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]

/-- EP complement projector `Q₂ = diag(0, 1)`. -/
def Q2 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![0, 1]]

/-- Nilpotent bridge `N₂ = [[0, 1], [0, 0]]`. -/
def N2 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]

/-- Fundamental symmetry `J₂ = diag(1, -1)`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]

/-- Complex matrix lift of `EtaSpectralWeld.eta`: `η₂(A) = J₂ A J₂`. -/
def eta2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := J2 * A * J2

theorem eta2_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) : eta2 (eta2 A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta2, J2, Matrix.mul_apply, Fin.sum_univ_two]

theorem N2_nilpotent : N2 * N2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N2, Matrix.mul_apply, Fin.sum_univ_two]

theorem bridge_comm2 : P2 * N2 - N2 * P2 = N2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P2, N2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Parity with `EtaSpectralWeld`: the 16-state algebraic invariants hold simultaneously
    with the complex matrix lift `eta2, P2, Q2, N2, J2`. -/
theorem etaSpectralWeld_parity :
    Imscribing.EtaSpectralWeld.matMul Imscribing.EtaSpectralWeld.J
      Imscribing.EtaSpectralWeld.J = Imscribing.EtaSpectralWeld.matOne ∧
    Imscribing.EtaSpectralWeld.comm Imscribing.EtaSpectralWeld.P
      Imscribing.EtaSpectralWeld.N = Imscribing.EtaSpectralWeld.N ∧
    Imscribing.EtaSpectralWeld.matMul Imscribing.EtaSpectralWeld.N
      Imscribing.EtaSpectralWeld.N = Imscribing.EtaSpectralWeld.matZero :=
  ⟨Imscribing.EtaSpectralWeld.J_sq_one,
   Imscribing.EtaSpectralWeld.bridge_commutator.1,
   Imscribing.EtaSpectralWeld.N_nilpotent⟩

/-- Raw `J₂`-conjugation flips the sign of `N₂` and leaves `jordan2 λ` defective. -/
theorem eta2_jordan2 (lam : ℂ) : eta2 (jordan2 lam) = ![![lam, -1], ![0, lam]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta2, J2, jordan2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Complete classification of strong intertwiners `T_W K = K (jordan2 λ)` for
    Hermitian `T_W` and real `λ`. -/
theorem jordan2_strong_intertwine_iff {h : ℕ}
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (lam : ℝ) (K : Matrix (Fin h) (Fin 2) ℂ) :
    TW * K = K * jordan2 (lam : ℂ) ↔
      (∀ i : Fin h, K i 0 = 0) ∧
      TW *ᵥ (fun i => K i 1) = (lam : ℂ) • (fun i => K i 1) := by
  constructor
  · intro hInt
    have hcol0 : TW *ᵥ (fun i => K i 0) = (lam : ℂ) • (fun i => K i 0) := by
      funext i
      have h0 := congrFun (congrFun hInt i) 0
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, jordan2, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.reduceFinMk, mul_zero, add_zero] at h0 ⊢
      linear_combination h0
    have hcol1 : TW *ᵥ (fun i => K i 1) = (fun i => K i 0) + (lam : ℂ) • (fun i => K i 1) := by
      funext i
      have h1 := congrFun (congrFun hInt i) 1
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, jordan2, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk] at h1 ⊢
      linear_combination h1
    set M := TW - (lam : ℂ) • (1 : Matrix (Fin h) (Fin h) ℂ)
    have hMh : Mᴴ = M := by
      ext i j
      have hT : star (TW j i) = TW i j := congrFun (congrFun hTW.eq i) j
      simp only [M, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_sub, StarMul.star_mul, hT,
        Complex.star_def, Complex.conj_ofReal]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hMnorm : Mᴴ * M = M * Mᴴ := by rw [hMh]
    have hM0 : M *ᵥ (fun i => K i 0) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hcol0, sub_self]
    have hM1 : M *ᵥ (fun i => K i 1) = (fun i => K i 0) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hcol1]; abel
    have hMsq : M *ᵥ (M *ᵥ (fun i => K i 1)) = 0 := by rw [hM1, hM0]
    have hK0 : (fun i => K i 0) = 0 := by
      rw [← hM1]
      exact normal_ker_sq_eq_ker M hMnorm _ hMsq
    refine ⟨fun i => congrFun hK0 i, ?_⟩
    rw [hcol1, hK0, zero_add]
  · rintro ⟨hK0, hK1⟩
    ext i j
    fin_cases j
    · change (TW * K) i 0 = (K * jordan2 (lam : ℂ)) i 0
      simp only [Matrix.mul_apply, jordan2, Fin.sum_univ_two, hK0, mul_zero,
        add_zero, Finset.sum_const_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul]
    · have := congrFun hK1 i
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, jordan2, Fin.sum_univ_two,
        hK0, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk] at this ⊢
      rw [this, mul_comm]

/-- Minimal single-Kraus spectral-weld instantiation on `jordan2 λ`:
    `K = |w⟩⟨e₂|`, `G_η = Q₂`, `K P₂ = 0`, `K N₂ = 0`, `K J₂ = -K`,
    and `ker G_η = span {e₁} = ran P₂ = ran N₂`. -/
theorem jordan2_minimal_kraus {h : ℕ}
    (TW : Matrix (Fin h) (Fin h) ℂ) (hTW : TW.IsHermitian)
    (lam : ℝ) (w : Fin h → ℂ)
    (hw_eig : TW *ᵥ w = (lam : ℂ) • w) (hw_unit : star w ⬝ᵥ w = 1) :
    let K : Matrix (Fin h) (Fin 2) ℂ := fun i j => if j = 1 then w i else 0
    TW * K = K * jordan2 (lam : ℂ) ∧
    IsCovariant TW (jordan2 (lam : ℂ)) (krausChannel ![K]) ∧
    choiCovConstraint TW (jordan2 (lam : ℂ)) (choiOfKraus ![K]) = 0 ∧
    (choiOfKraus ![K]).PosSemidef ∧
    gramOp ![K] = Q2 ∧
    K * P2 = 0 ∧
    K * N2 = 0 ∧
    K * J2 = -K ∧
    (∀ v : Fin 2 → ℂ, gramOp ![K] *ᵥ v = 0 ↔ v 1 = 0) := by
  intro K
  have hInt : TW * K = K * jordan2 (lam : ℂ) := by
    rw [jordan2_strong_intertwine_iff TW hTW lam K]
    refine ⟨fun i => by simp [K], ?_⟩
    simpa [K] using hw_eig
  have hCov : IsCovariant TW (jordan2 (lam : ℂ)) (krausChannel ![K]) :=
    covariant_of_strong_intertwine TW hTW (jordan2 (lam : ℂ)) ![K] (fun α => by
      fin_cases α; exact hInt)
  have hLin :
      let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin h) (Fin h) ℂ :=
        { toFun := krausChannel ![K]
          map_add' := fun X Y => by
            unfold krausChannel; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
          map_smul' := fun c X => by
            unfold krausChannel; simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] }
      choiCovConstraint TW (jordan2 (lam : ℂ)) (choiOfChannel Φ) = 0 :=
    (choiCovConstraint_eq_zero_iff TW hTW (jordan2 (lam : ℂ)) _).mpr hCov
  have hG : gramOp ![K] = Q2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramOp, Q2, K, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] at hw_unit ⊢
    exact hw_unit
  refine ⟨hInt, hCov, hLin, choiOfKraus_posSemidef ![K], hG, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases j <;> simp [K, P2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases j <;> simp [K, N2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases j <;> simp [K, J2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    rw [hG]
    constructor
    · intro hv
      have := congrFun hv 1
      simpa [Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · intro hv1
      funext i; fin_cases i <;> simp [Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]

end JordanWitness2x2

#print axioms choiOfKraus_apply
#print axioms choiOfKraus_posSemidef
#print axioms channel_eq_from_choi
#print axioms choiCovConstraint_eq_zero_iff
#print axioms covariant_of_unitary_kraus
#print axioms covariant_of_strong_intertwine
#print axioms normal_ker_sq_eq_ker
#print axioms jordan_absorption_unitary
#print axioms jordan_absorption_strong
#print axioms eigenchannel_modulus_condition
#print axioms sylvester_outer_solution
#print axioms sylvester_sum_solution
#print axioms gramOp_stinespring_inner
#print axioms gramOp_posSemidef
#print axioms ker_gramOp_eq_ker_stinespring
#print axioms gramOp_block_orth
#print axioms strong_intertwine_iff_shared_real_eigenvalue
#print axioms eta2_involutive
#print axioms N2_nilpotent
#print axioms bridge_comm2
#print axioms etaSpectralWeld_parity
#print axioms eta2_jordan2
#print axioms jordan2_strong_intertwine_iff
#print axioms jordan2_minimal_kraus

end Imscribing.EtaChoiFactorization
