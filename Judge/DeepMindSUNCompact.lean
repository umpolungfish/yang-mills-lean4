import Mathlib
import Judge.DeepMindYangMills
import Judge.DeepMindSUNLie
import Judge.DeepMindSUNBundle
import Judge.LieGroupPresentation

/-!
# Capstone: the compact simple Lie group structure on `SU(N)`

Assembles the judge's `CompactSimpleLieGroup (SUN N)` instantiation from the
concrete `su(N)` layer (`Judge.DeepMindSUNLie`, `Judge.DeepMindSUNBundle`):

* `sun_has_lie_algebra`: the full `has_lie_algebra` conjunction for `G = SUN N`,
  discharged conjunct-by-conjunct from `suNLieBundle` (carrier `su(N)`, adjoint
  action `suNconjMap`, exponential `expSU`, logarithm `suNLog`);
* the `SU(N)`/`SU(2)`/`SU(3)` mass-gap specializations, which require the
  `CompactSimpleLieGroup (SUN N)` instance and therefore live here rather than
  in `Judge.DeepMindYangMills`.

The remaining fields of `sun_compactSimpleLieGroup`
(`normal_subgroups_central`, `admits_lie_group`) are developed in later chunks;
until then the specialization theorems rest on the interim instance in
`Judge.DeepMindYangMills`.
-/

open scoped Real InnerProductSpace Topology Matrix BigOperators
open scoped SchwartzMap
open MeasureTheory
open TopologicalSpace

namespace DMYangMills

/-! ### `has_lie_algebra` for `SU(N)` -/

/-- The judge's `has_lie_algebra` conjunction realized concretely for
`G = SUN N`: carrier `su(N)` (skew-Hermitian traceless matrices), adjoint
action by conjugation, matrix exponential and its local logarithm. -/
theorem sun_has_lie_algebra (N : ℕ) (hN : 2 ≤ N) :
    ∃ (Lie : Type) (_ : LieRing Lie) (_ : LieAlgebra ℝ Lie) (_ : FiniteDimensional ℝ Lie)
      (_ : NormedAddCommGroup Lie) (_ : NormedSpace ℝ Lie) (_ : ContinuousSMul ℝ Lie)
      (adjoint_action : SUN N → Lie →ₗ[ℝ] Lie)
      (exp : Lie → SUN N) (log : SUN N → Lie),
      1 < Module.finrank ℝ Lie ∧
      Continuous exp ∧ exp 0 = 1 ∧
      (∀ (x : Lie) (s t : ℝ), exp ((s + t) • x) = exp (s • x) * exp (t • x)) ∧
      adjoint_action 1 = LinearMap.id ∧
      (∀ (g h : SUN N) (X : Lie), adjoint_action (g * h) X = adjoint_action g (adjoint_action h X)) ∧
      (∀ (g : SUN N) (X Y : Lie), adjoint_action g ⁅X, Y⁆ = ⁅adjoint_action g X, adjoint_action g Y⁆) ∧
      (∀ (g : SUN N) (X : Lie), exp (adjoint_action g X) = g * exp X * g⁻¹) ∧
      (∀ X Y : Lie, HasDerivAt (fun t : ℝ => adjoint_action (exp (t • X)) Y) ⁅X, Y⁆ 0) ∧
      ∃ (U : Set Lie) (V : Set (SUN N)),
        IsOpen U ∧ (0 : Lie) ∈ U ∧ IsOpen V ∧ (1 : SUN N) ∈ V ∧
        Set.BijOn exp U V ∧ ContinuousOn log V ∧
        (∀ x ∈ U, log (exp x) = x) ∧ (∀ g ∈ V, exp (log g) = g) ∧
        ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set Lie⦄, IsOpen O → x ∈ O →
          exp '' (U ∩ O) ∈ nhds (exp x) := by
  have B := Judge.DeepMindSUNBundle.suNLieBundle (N := N) hN
  exact ⟨B.carrier, B.lieRing, B.lieAlgebra, B.finiteDim, B.normed, B.normedSpace,
    B.contSmul, B.adj, B.exp, B.log, B.props⟩

/-- Canonical Specialization to $\mathrm{SU}(N)$ for any $N \ge 2$ -/
theorem yang_mills_sun_mass_gap (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      Curv.casimir_adjoint = N ∧
      HasMassGap (SUN N) ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(2)$ Pure Yang–Mills Gauge Theory -/
theorem yang_mills_su2_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU2)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU2 ℋ Curv),
      Curv.casimir_adjoint = 2 ∧
      HasMassGap SU2 ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(3)$ (Quantum Chromodynamics Gluon Sector) -/
theorem yang_mills_su3_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU3)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU3 ℋ Curv),
      Curv.casimir_adjoint = 3 ∧
      HasMassGap SU3 ℋ theory := by
  sorry

/-- Derivation of Canonical Specialization to $\mathrm{SU}(N)$ from Universal Existence -/
theorem yang_mills_sun_mass_gap_of_universal.{u} (N : ℕ) [Fact (2 ≤ N)]
    (h_univ : ∀ (G : Type) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G],
      ∃ (Curv : CurvaturePolynomialAlgebra G)
        (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
        (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
        (theory : WightmanQuantumYangMills G ℋ Curv),
        HasMassGap G ℋ theory) :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      HasMassGap (SUN N) ℋ theory :=
  h_univ (SUN N)

end DMYangMills
