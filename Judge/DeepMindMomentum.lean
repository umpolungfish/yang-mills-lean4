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

/-- Symmetry of the restriction of a symmetric bounded operator to `⊤`. -/
theorem symm_restrict_top (A₀ : E →L[ℂ] E)
    (h_symm : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (ψ φ : (⊤ : Submodule ℂ E)) :
    ⟪(ψ : E), ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
      (⊤ : Submodule ℂ E) →ₗ[ℂ] E)) φ⟫_ℂ =
      ⟪((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
      (⊤ : Submodule ℂ E) →ₗ[ℂ] E)) ψ, (φ : E)⟫_ℂ :=
  h_symm (ψ : E) (A₀ (φ : E))

/-- Every vector is an analytic vector for a bounded linear map on the whole
space: on the core `⊤` the iterates satisfy `‖A₀^n ψ‖ ≤ ‖A₀‖^n ‖ψ‖`, and
`‖A₀‖^n ≤ e^{‖A₀‖(‖A₀‖+1)}·n!/(‖A₀‖+1)^n` gives the analytic bound with radius
`1/(‖A₀‖+1)` and constant `‖ψ‖·e^{‖A₀‖(‖A₀‖+1)}`. -/
theorem isAnalyticVector_of_bounded (A₀ : E →L[ℂ] E) (ψ : E) :
    IsAnalyticVector (⊤ : Submodule ℂ E)
      ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
        (⊤ : Submodule ℂ E) →ₗ[ℂ] E))
      (fun _ => Submodule.mem_top) ⟨ψ, Submodule.mem_top⟩ (1 / (‖A₀‖ + 1)) := by
  refine ⟨by positivity, ‖ψ‖ * Real.exp (‖A₀‖ * (‖A₀‖ + 1)), by positivity, fun n => ?_⟩
  have hpow : ((iterA (⊤ : Submodule ℂ E)
      ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
        (⊤ : Submodule ℂ E) →ₗ[ℂ] E))
      (fun _ => Submodule.mem_top) n ⟨ψ, Submodule.mem_top⟩ : E)) = (A₀ ^ n) ψ := by
    induction n with
    | zero => simp [iterA]
    | succ n ih =>
        rw [iterA_succ]
        show A₀ _ = (A₀ ^ (n + 1)) ψ
        rw [ih, pow_succ, ContinuousLinearMap.mul_apply, pow_succ, mul_comm]
  have hnorm : ‖(A₀ ^ n) ψ‖ ≤ ‖A₀‖ ^ n * ‖ψ‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc ‖(A₀ ^ (n + 1)) ψ‖ = ‖(A₀ ^ n) (A₀ ψ)‖ := by
              rw [pow_succ, ContinuousLinearMap.mul_apply]
        _ ≤ ‖A₀‖ ^ n * ‖A₀ ψ‖ := ih
        _ ≤ ‖A₀‖ ^ n * (‖A₀‖ * ‖ψ‖) := by
              exact mul_le_mul_of_nonneg_left A₀.le_opNorm (pow_nonneg (by positivity) n)
        _ = ‖A₀‖ ^ (n + 1) * ‖ψ‖ := by ring
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have key : (‖A₀‖ * (‖A₀‖ + 1)) ^ n ≤ Real.exp (‖A₀‖ * (‖A₀‖ + 1)) * n.factorial := by
    have hexp := Real.pow_div_factorial_le_exp (x := ‖A₀‖ * (‖A₀‖ + 1)) (by positivity) n
    rwa [div_le_iff0 hfac] at hexp
  have hb : (0 : ℝ) < (‖A₀‖ + 1) ^ n := pow_pos (by positivity) n
  have hstep : ‖A₀‖ ^ n ≤ Real.exp (‖A₀‖ * (‖A₀‖ + 1)) * n.factorial / (‖A₀‖ + 1) ^ n := by
    rw [le_div_iff hb, mul_pow]
    exact key
  have hrn : (1 / (‖A₀‖ + 1)) ^ n = 1 / (‖A₀‖ + 1) ^ n := one_div_pow _ n
  calc ‖(iterA (⊤ : Submodule ℂ E)
      ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
        (⊤ : Submodule ℂ E) →ₗ[ℂ] E))
      (fun _ => Submodule.mem_top) n ⟨ψ, Submodule.mem_top⟩ : E)‖
      = ‖(A₀ ^ n) ψ‖ := by rw [hpow]
  _ ≤ ‖A₀‖ ^ n * ‖ψ‖ := hnorm
  _ ≤ (‖ψ‖ * Real.exp (‖A₀‖ * (‖A₀‖ + 1))) * (1 / (‖A₀‖ + 1) ^ n) * n.factorial := by
      rw [hrn]
      have hψ : (0 : ℝ) ≤ ‖ψ‖ := norm_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hstep hψ
      calc ‖A₀‖ ^ n * ‖ψ‖
          ≤ (Real.exp (‖A₀‖ * (‖A₀‖ + 1)) * n.factorial / (‖A₀‖ + 1) ^ n) * ‖ψ‖ := h1
        _ = (‖ψ‖ * Real.exp (‖A₀‖ * (‖A₀‖ + 1))) * (1 / (‖A₀‖ + 1) ^ n) * n.factorial := by
              field_simp; ring

/-- Vacuum invariance of the Nelson unitaries of a bounded symmetric
generator that kills the vacuum. -/
theorem nelsonU_fixes_vac_top (A₀ : E →L[ℂ] E)
    (h_symm : ∀ x y : E, ⟪x, A₀ y⟫_ℂ = ⟪A₀ x, y⟫_ℂ)
    (Ω : E) (hΩ : A₀ Ω = 0) (s : ℝ) :
    nelsonU (⊤ : Submodule ℂ E) dense_univ
      ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
        (⊤ : Submodule ℂ E) →ₗ[ℂ] E))
      (fun _ => Submodule.mem_top) (symm_restrict_top A₀ h_symm) (by positivity)
      (fun φ => isAnalyticVector_of_bounded A₀ φ) s
      ((⟨Ω, Submodule.mem_top⟩ : (⊤ : Submodule ℂ E)) : E) = (Ω : E) := by
  have hAΩ : ((A₀ : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
      (⊤ : Submodule ℂ E) →ₗ[ℂ] E)) ⟨Ω, Submodule.mem_top⟩ = (0 : (⊤ : Submodule ℂ E)) := by
    apply Subtype.ext
    simpa [LinearMap.comp_apply, hΩ] using rfl
  exact nelson_unitary_fixes_vacuum (⊤ : Submodule ℂ E) dense_univ
    (A₀.comp (⊤ : Submodule ℂ E).subtype) (fun _ => Submodule.mem_top)
    (symm_restrict_top A₀ h_symm) (by positivity)
    (fun φ => isAnalyticVector_of_bounded A₀ φ) ⟨Ω, Submodule.mem_top⟩ hAΩ s

/-- **Concrete DeepMind momentum fields from bounded symmetric generators.**
A family of bounded symmetric operators annihilating `Ω` satisfies DeepMind's
four momentum requirements unconditionally, with `⊤` as the dense
uniformly-analytic invariant core. -/
theorem dmMomentumOfBounded (A : Fin 3 → (E →L[ℂ] E))
    (h_symm : ∀ (i : Fin 3) (x y : E), ⟪x, A i y⟫_ℂ = ⟪A i x, y⟫_ℂ)
    (Ω : E) (hΩ : ∀ i : Fin 3, A i Ω = 0) :
    ∃ Momentum : Fin 3 → ((⊤ : Submodule ℂ E) →ₗ[ℂ] E),
      (∀ (i : Fin 3) (ψ : (⊤ : Submodule ℂ E)), Momentum i ψ ∈ (⊤ : Submodule ℂ E)) ∧
      (∀ (i : Fin 3) (ψ φ : (⊤ : Submodule ℂ E)),
        ⟪(ψ : E), Momentum i φ⟫_ℂ = ⟪Momentum i ψ, (φ : E)⟫_ℂ) ∧
      (∀ (i : Fin 3) (ψ : (⊤ : Submodule ℂ E)),
        HasDerivAt (fun s : ℝ => nelsonU (⊤ : Submodule ℂ E) dense_univ
          (A i).comp (⊤ : Submodule ℂ E).subtype (fun _ => Submodule.mem_top)
          (symm_restrict_top (A i) (h_symm i)) (by positivity)
          (fun φ => isAnalyticVector_of_bounded (A i) φ) s (ψ : E))
          (Complex.I • (Momentum i ψ : E)) 0) ∧
      (∀ i : Fin 3, Momentum i ⟨Ω, Submodule.mem_top⟩ = 0) :=
  dmMomentumPackage (⊤ : Submodule ℂ E) dense_univ
    (fun i => (A i : E →ₗ[ℂ] E).comp ((⊤ : Submodule ℂ E).subtype :
      (⊤ : Submodule ℂ E) →ₗ[ℂ] E))
    (fun i φ => Submodule.mem_top _)
    (fun i ψ φ => symm_restrict_top (A i) (h_symm i) ψ φ)
    (by positivity) (fun i φ => isAnalyticVector_of_bounded (A i) (φ : E))
    ⟨Ω, Submodule.mem_top⟩
    (fun i s => nelsonU_fixes_vac_top (A i) (h_symm i) Ω (hΩ i) s)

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
          A₀.comp (⊤ : Submodule ℂ E).subtype (fun _ => Submodule.mem_top)
          (symm_restrict_top A₀ h_symm) (by positivity)
          (fun φ => isAnalyticVector_of_bounded A₀ φ) t (ψ : E))
          ((-Complex.I) • (Ham ψ : E)) 0) ∧
      (Ham ⟨Ω, Submodule.mem_top⟩ = 0) :=
  dmHamiltonianPackage (⊤ : Submodule ℂ E) dense_univ
    (A₀.comp (⊤ : Submodule ℂ E).subtype) (fun _ => Submodule.mem_top)
    (symm_restrict_top A₀ h_symm) (by positivity)
    (fun φ => isAnalyticVector_of_bounded A₀ φ)
    ⟨Ω, Submodule.mem_top⟩
    (fun s => nelsonU_fixes_vac_top A₀ h_symm Ω hΩ s)

end Bounded

end Judge.DeepMindMomentum