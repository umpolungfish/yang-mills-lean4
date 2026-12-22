module

import Mathlib
import Imscribing.YangMills.NelsonStoneGeneratorDerivative

/-!
# DeepMind momentum and Hamiltonian fields from the Nelson machinery

Bridge 3 (part 1): DeepMind's `WightmanQuantumYangMills` (PR #7636) carries the
unbounded translation generators as linear maps on the dense domain,
`Momentum : Fin 3 → (domain →ₗ[ℂ] ℋ)` and `Hamiltonian : domain →ₗ[ℂ] ℋ`,
each required to be symmetric, to preserve the domain, to annihilate the
vacuum, and to satisfy the Stone generator law `HasDerivAt` for the unitary
translation group it generates. This file packages the existing Nelson
machinery (`nelson_global_unitary_group`, `nelson_unitary_hasDerivAt_all`)
into exactly those four shapes:

* `dmMomentumPackage`: for every family of symmetric spatial generators with
  a dense uniformly-analytic invariant core, the family itself satisfies
  DeepMind's `momentum_symmetric`, `momentum_generator` (derivative
  `Complex.I • Momentum i ψ` at `s = 0`), `momentum_vacuum` (derived from
  vacuum invariance of the generated unitaries by uniqueness of the
  derivative), and `momentum_domain_invariant`.
* `dmHamiltonianPackage`: for a single symmetric time-translation generator
  with the same Nelson data and vacuum invariance, the operator `-A` satisfies
  DeepMind's `hamiltonian_symmetric`, `hamiltonian_generator` (derivative
  `(-Complex.I) • H ψ` at `t = 0`), `hamiltonian_vacuum`, and
  `hamiltonian_domain_invariant`.

Sign convention: DeepMind's unitaries translate as `e^{i(P·x − Ht)}`, so the
spatial generator enters with `+i` and the Hamiltonian with `−i`; both signs
are reproduced here from the single Nelson sign `i • A ψ`.
-/

namespace Judge.DeepMindMomentum

open scoped InnerProductSpace
open Imscribing.YangMills.AnalyticVectorExp
open Imscribing.YangMills.PoincareUnitary
open Imscribing.YangMills.NelsonStoneDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Nelson global unitary group of a symmetric generator, as a plain
function `ℝ → H → H` for readable statements. -/
noncomputable def nelsonU (D : Submodule ℂ H) (h_dense : Dense (D : Set H))
    (A : D →ₗ[ℂ] H) (hA : ∀ ψ : D, A ψ ∈ D)
    (h_symm : ∀ ψ φ : D, ⟪(ψ : H), A φ⟫_ℂ = ⟪A ψ, (φ : H)⟫_ℂ)
    {r : ℝ} (hr : 0 < r) (h_unif : ∀ ψ : D, IsAnalyticVector D A hA ψ r) :
    ℝ → H → H :=
  fun s => ((nelson_global_unitary_group D h_dense A hA h_symm hr h_unif).1 s : H → H)

/-- The Nelson generator law at `0` in the `+i` convention:
`HasDerivAt (fun s => U s ψ) (i • A ψ) 0`. -/
theorem nelsonU_hasDerivAt_zero (D : Submodule ℂ H) (h_dense : Dense (D : Set H))
    (A : D →ₗ[ℂ] H) (hA : ∀ ψ : D, A ψ ∈ D)
    (h_symm : ∀ ψ φ : D, ⟪(ψ : H), A φ⟫_ℂ = ⟪A ψ, (φ : H)⟫_ℂ)
    {r : ℝ} (hr : 0 < r) (h_unif : ∀ ψ : D, IsAnalyticVector D A hA ψ r)
    (ψ : D) :
    HasDerivAt (fun s : ℝ => nelsonU D h_dense A hA h_symm hr h_unif s (ψ : H))
      (Complex.I • (A ψ : H)) 0 := by
  have h := nelson_unitary_hasDerivAt_all D h_dense A hA h_symm hr h_unif ψ 0
  have h0 : ((nelson_global_unitary_group D h_dense A hA h_symm hr h_unif).1 0 :
      H →ₗᵢ[ℂ] H) = LinearIsometry.id :=
    (nelson_global_unitary_group D h_dense A hA h_symm hr h_unif).2.1
  have h' : HasDerivAt
      (fun s : ℝ => ((nelson_global_unitary_group D h_dense A hA h_symm hr h_unif).1 s :
        H →ₗᵢ[ℂ] H) (ψ : H))
      ((nelson_global_unitary_group D h_dense A hA h_symm hr h_unif).1 0
        (Complex.I • (A ψ : H))) 0 := h
  rw [h0] at h'
  simpa using h'

/-- **DeepMind momentum fields (spatial, `+i` convention).** A family of
symmetric spatial generators on a dense uniformly-analytic invariant core,
whose Nelson unitaries fix the vacuum, satisfies DeepMind's four momentum
requirements: domain invariance, symmetry, the Stone generator law
`HasDerivAt (fun s => U i s ψ) (i • Momentum i ψ) 0`, and vacuum annihilation
(the last derived from invariance by uniqueness of the derivative). -/
theorem dmMomentumPackage (D : Submodule ℂ H) (h_dense : Dense (D : Set H))
    (A : Fin 3 → (D →ₗ[ℂ] H)) (hA : ∀ (i : Fin 3) (ψ : D), A i ψ ∈ D)
    (h_symm : ∀ (i : Fin 3) (ψ φ : D), ⟪(ψ : H), A i φ⟫_ℂ = ⟪A i ψ, (φ : H)⟫_ℂ)
    {r : ℝ} (hr : 0 < r)
    (h_unif : ∀ (i : Fin 3) (ψ : D), IsAnalyticVector D (A i) (hA i) ψ r)
    (Ω : D) (h_vacU : ∀ (i : Fin 3) (s : ℝ),
      nelsonU D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) s (Ω : H) = (Ω : H)) :
    ∃ Momentum : Fin 3 → (D →ₗ[ℂ] H),
      (∀ (i : Fin 3) (ψ : D), Momentum i ψ ∈ D) ∧
      (∀ (i : Fin 3) (ψ φ : D), ⟪(ψ : H), Momentum i φ⟫_ℂ = ⟪Momentum i ψ, (φ : H)⟫_ℂ) ∧
      (∀ (i : Fin 3) (ψ : D),
        HasDerivAt (fun s : ℝ => nelsonU D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) s (ψ : H))
          (Complex.I • (Momentum i ψ : H)) 0) ∧
      (∀ i : Fin 3, Momentum i Ω = 0) := by
  refine ⟨A, hA, h_symm, ?_, ?_⟩
  · intro i ψ
    exact nelsonU_hasDerivAt_zero D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) ψ
  · intro i
    have hconst : HasDerivAt
        (fun s : ℝ => nelsonU D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) s (Ω : H))
        (0 : H) 0 := by
      have heq : (fun s : ℝ => nelsonU D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) s (Ω : H))
          = fun _ : ℝ => (Ω : H) := by
        funext s
        exact h_vacU i s
      rw [heq]
      exact hasDerivAt_const (c := ((Ω : D) : H)) (x := (0 : ℝ))
    have hgen := nelsonU_hasDerivAt_zero D h_dense (A i) (hA i) (h_symm i) hr (h_unif i) Ω
    have hEq : Complex.I • ((A i Ω : H)) = (0 : H) := hgen.unique hconst
    have hne : (Complex.I : ℂ) ≠ 0 := by simp
    simpa using (smul_eq_zero.mp hEq).resolve_left hne

/-- **DeepMind Hamiltonian field (time, `-i` convention).** A symmetric
time-translation generator on a dense uniformly-analytic invariant core whose
Nelson unitaries fix the vacuum yields DeepMind's four Hamiltonian
requirements for the operator `-A`: domain invariance, symmetry, the Stone
generator law `HasDerivAt (fun t => U t ψ) ((-i) • H ψ) 0`, and vacuum
annihilation. -/
theorem dmHamiltonianPackage (D : Submodule ℂ H) (h_dense : Dense (D : Set H))
    (A : D →ₗ[ℂ] H) (hA : ∀ ψ : D, A ψ ∈ D)
    (h_symm : ∀ ψ φ : D, ⟪(ψ : H), A φ⟫_ℂ = ⟪A ψ, (φ : H)⟫_ℂ)
    {r : ℝ} (hr : 0 < r) (h_unif : ∀ ψ : D, IsAnalyticVector D A hA ψ r)
    (Ω : D) (h_vacU : ∀ s : ℝ, nelsonU D h_dense A hA h_symm hr h_unif s (Ω : H) = (Ω : H)) :
    ∃ Ham : D →ₗ[ℂ] H,
      (∀ ψ : D, Ham ψ ∈ D) ∧
      (∀ ψ φ : D, ⟪(ψ : H), Ham φ⟫_ℂ = ⟪Ham ψ, (φ : H)⟫_ℂ) ∧
      (∀ ψ : D,
        HasDerivAt (fun t : ℝ => nelsonU D h_dense A hA h_symm hr h_unif t (ψ : H))
          ((-Complex.I) • (Ham ψ : H)) 0) ∧
      (Ham Ω = 0) := by
  refine ⟨-A, fun ψ => by simpa using hA ψ, ?_, ?_, ?_⟩
  · intro ψ φ
    simp only [LinearMap.neg_apply, inner_neg_right, inner_neg_left, h_symm ψ φ]
  · intro ψ
    have hgen := nelsonU_hasDerivAt_zero D h_dense A hA h_symm hr h_unif ψ
    have hrw : (-Complex.I) • ((-A) ψ : H) = Complex.I • ((A) ψ : H) := by
      simp [neg_smul]
    rw [hrw]
    exact hgen
  · have hconst : HasDerivAt
        (fun t : ℝ => nelsonU D h_dense A hA h_symm hr h_unif t (Ω : H)) (0 : H) 0 := by
      have heq : (fun t : ℝ => nelsonU D h_dense A hA h_symm hr h_unif t (Ω : H))
          = fun _ : ℝ => (Ω : H) := by
        funext t
        exact h_vacU t
      rw [heq]
      exact hasDerivAt_const (c := ((Ω : D) : H)) (x := (0 : ℝ))
    have hgen := nelsonU_hasDerivAt_zero D h_dense A hA h_symm hr h_unif Ω
    have hEq : Complex.I • ((A Ω : H)) = (0 : H) := hgen.unique hconst
    have hne : (Complex.I : ℂ) ≠ 0 := by simp
    have hAΩ : (A Ω : H) = 0 := by
      simpa using (smul_eq_zero.mp hEq).resolve_left hne
    simp [hAΩ]

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The restriction of a bounded operator to the full-space core `⊤`. -/
noncomputable def restrictTop (A₀ : E →L[ℂ] E) : (⊤ : Submodule ℂ E) →ₗ[ℂ] E :=
  (A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype : (⊤ : Submodule ℂ E) →ₗ[ℂ] E)

theorem restrictTop_apply (A₀ : E →L[ℂ] E) (ψ : (⊤ : Submodule ℂ E)) :
    restrictTop A₀ ψ = A₀ (ψ : E) := rfl

/-- Symmetry of `restrictTop` for a symmetric bounded operator. -/
theorem symm_restrict_top (A₀ : E →L[ℂ] E)
    (h_symm : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (ψ φ : (⊤ : Submodule ℂ E)) :
    ⟪(ψ : E), restrictTop A₀ φ⟫_ℂ = ⟪restrictTop A₀ ψ, (φ : E)⟫_ℂ := by
  simp only [restrictTop, LinearMap.comp_apply]
  exact h_symm _ _

/-- **Bounded operators have uniformly analytic vectors.** On the core `⊤`,
every vector satisfies `‖A₀^n ψ‖ ≤ (‖ψ‖·e^{‖A₀‖})·1^n·n!`, so radius `1` works
uniformly. -/
theorem isAnalyticVector_of_bounded (A₀ : E →L[ℂ] E) (ψ : E) :
    IsAnalyticVector (⊤ : Submodule ℂ E) (restrictTop A₀)
      (fun _ => Submodule.mem_top) ⟨ψ, Submodule.mem_top⟩ 1 := by
  refine ⟨one_pos, ‖ψ‖ * Real.exp ‖A₀‖, by positivity, fun n => ?_⟩
  have hpow : ((iterA (⊤ : Submodule ℂ E) (restrictTop A₀)
      (fun _ => Submodule.mem_top) n ⟨ψ, Submodule.mem_top⟩ : E)) = (A₀ ^ n) ψ := by
    induction n with
    | zero => simp [iterA]
    | succ n ih =>
        rw [iterA_succ, restrictTop_apply, ih, pow_succ',
          ContinuousLinearMap.mul_apply]
  have hpowall : ∀ (m : ℕ) (x : E), ‖(A₀ ^ m) x‖ ≤ ‖A₀‖ ^ m * ‖x‖ := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        calc ‖(A₀ ^ (m + 1)) x‖ = ‖(A₀ ^ m) (A₀ x)‖ := by
              rw [pow_succ, ContinuousLinearMap.mul_apply]
        _ ≤ ‖A₀‖ ^ m * ‖A₀ x‖ := ih (A₀ x)
        _ ≤ ‖A₀‖ ^ m * (‖A₀‖ * ‖x‖) := by
              exact mul_le_mul_of_nonneg_left (A₀.le_opNorm x)
                (pow_nonneg (by positivity) m)
        _ = ‖A₀‖ ^ (m + 1) * ‖x‖ := by ring
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hbound : ‖A₀‖ ^ n ≤ Real.exp ‖A₀‖ * n.factorial := by
    have hexp := Real.pow_div_factorial_le_exp (x := ‖A₀‖) (by positivity) n
    rwa [div_le_iff₀ hfac] at hexp
  rw [hpow, one_pow, mul_one]
  have hψ : (0 : ℝ) ≤ ‖ψ‖ := norm_nonneg _
  calc ‖(A₀ ^ n) ψ‖ ≤ ‖A₀‖ ^ n * ‖ψ‖ := hpowall n ψ
  _ ≤ (Real.exp ‖A₀‖ * n.factorial) * ‖ψ‖ := by
        exact mul_le_mul_of_nonneg_right hbound hψ
  _ = ‖ψ‖ * Real.exp ‖A₀‖ * n.factorial := by ring

set_option maxHeartbeats 1000000 in
/-- Vacuum invariance of the Nelson unitaries of a bounded symmetric
generator that kills the vacuum. -/
theorem nelsonU_fixes_vac_top (A₀ : E →L[ℂ] E)
    (h_symm : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (Ω : E) (hΩ : A₀ Ω = 0) (s : ℝ) :
    nelsonU (⊤ : Submodule ℂ E) dense_univ (restrictTop A₀)
      (fun _ => Submodule.mem_top) (symm_restrict_top A₀ h_symm) one_pos
      (fun φ => isAnalyticVector_of_bounded A₀ φ) s
      ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E) = (Ω : E) := by
  have hAΩ : restrictTop A₀ ⟨Ω, Submodule.mem_top⟩ = (0 : E) := by
    simp [restrictTop_apply, hΩ]
  exact nelson_unitary_fixes_vacuum (⊤ : Submodule ℂ E) dense_univ (restrictTop A₀)
    (fun _ => Submodule.mem_top) (symm_restrict_top A₀ h_symm) one_pos
    (fun φ => isAnalyticVector_of_bounded A₀ φ) ⟨Ω, Submodule.mem_top⟩ hAΩ s

set_option maxHeartbeats 1000000 in
/-- **Concrete DeepMind momentum fields from bounded symmetric generators.**
A family of bounded symmetric operators annihilating `Ω` satisfies DeepMind's
four momentum requirements unconditionally, with `⊤` as the dense
uniformly-analytic invariant core and radius `1`. -/
theorem dmMomentumOfBounded (A : Fin 3 → (E →L[ℂ] E))
    (h_symm : ∀ (i : Fin 3) (x y : E), ⟪x, A i y⟫_ℂ = ⟪A i x, y⟫_ℂ)
    (Ω : E) (hΩ : ∀ i : Fin 3, A i Ω = 0) :
    ∃ Momentum : Fin 3 → ((⊤ : Submodule ℂ E) →ₗ[ℂ] E),
      (∀ (i : Fin 3) (ψ : (⊤ : Submodule ℂ E)), Momentum i ψ ∈ (⊤ : Submodule ℂ E)) ∧
      (∀ (i : Fin 3) (ψ φ : (⊤ : Submodule ℂ E)),
        ⟪(ψ : E), Momentum i φ⟫_ℂ = ⟪Momentum i ψ, (φ : E)⟫_ℂ) ∧
      (∀ (i : Fin 3) (ψ : (⊤ : Submodule ℂ E)),
        HasDerivAt (fun s : ℝ => nelsonU (⊤ : Submodule ℂ E) dense_univ
          (restrictTop (A i)) (fun _ => Submodule.mem_top)
          (symm_restrict_top (A i) (h_symm i)) one_pos
          (fun φ => isAnalyticVector_of_bounded (A i) φ) s (ψ : E))
          (Complex.I • (Momentum i ψ : E)) 0) ∧
      (∀ i : Fin 3, Momentum i ⟨Ω, Submodule.mem_top⟩ = 0) :=
  dmMomentumPackage (⊤ : Submodule ℂ E) dense_univ
    (fun i => restrictTop (A i)) (fun _ _ => Submodule.mem_top)
    (fun i ψ φ => symm_restrict_top (A i) (h_symm i) ψ φ)
    one_pos (fun i φ => isAnalyticVector_of_bounded (A i) (φ : E))
    ⟨Ω, Submodule.mem_top⟩
    (fun i s => nelsonU_fixes_vac_top (A i) (h_symm i) Ω (hΩ i) s)

set_option maxHeartbeats 1000000 in
/-- **Concrete DeepMind Hamiltonian field from a bounded symmetric generator.**
A bounded symmetric operator annihilating `Ω` yields DeepMind's four
Hamiltonian requirements for the operator `-A` unconditionally. -/
theorem dmHamiltonianOfBounded (A₀ : E →L[ℂ] E)
    (h_symm : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (Ω : E) (hΩ : A₀ Ω = 0) :
    ∃ Ham : (⊤ : Submodule ℂ E) →ₗ[ℂ] E,
      (∀ ψ : (⊤ : Submodule ℂ E), Ham ψ ∈ (⊤ : Submodule ℂ E)) ∧
      (∀ ψ φ : (⊤ : Submodule ℂ E), ⟪(ψ : E), Ham φ⟫_ℂ = ⟪Ham ψ, (φ : E)⟫_ℂ) ∧
      (∀ ψ : (⊤ : Submodule ℂ E),
        HasDerivAt (fun t : ℝ => nelsonU (⊤ : Submodule ℂ E) dense_univ
          (restrictTop A₀) (fun _ => Submodule.mem_top)
          (symm_restrict_top A₀ h_symm) one_pos
          (fun φ => isAnalyticVector_of_bounded A₀ φ) t (ψ : E))
          ((-Complex.I) • (Ham ψ : E)) 0) ∧
      (Ham ⟨Ω, Submodule.mem_top⟩ = 0) :=
  dmHamiltonianPackage (⊤ : Submodule ℂ E) dense_univ (restrictTop A₀)
    (fun _ => Submodule.mem_top) (symm_restrict_top A₀ h_symm) one_pos
    (fun φ => isAnalyticVector_of_bounded A₀ φ)
    ⟨Ω, Submodule.mem_top⟩
    (fun s => nelsonU_fixes_vac_top A₀ h_symm Ω hΩ s)

end Bounded

end Judge.DeepMindMomentum