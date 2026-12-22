module

import Judge.DeepMindYangMills
import Judge.DeepMindSUNCompact

open scoped Real InnerProductSpace Topology Matrix BigOperators
open scoped SchwartzMap
open MeasureTheory
open TopologicalSpace

/-!
# Candidate solution judged against DeepMind's Yang-Mills statement

Statements are verbatim copies of `Judge/Challenge.lean` (both conjectures from
google-deepmind/formal-conjectures PR #7636). The proofs below are `sorry`
because the conjectures are open; any claimed proof replaces them and is then
checked by comparator: `lake env comparator judge.json` from this directory.
-/

open DMYangMills

theorem yang_mills_existence_and_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (Curv : CurvaturePolynomialAlgebra G)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills G ℋ Curv),
      HasMassGap G ℋ theory := by
  sorry

theorem yang_mills_sun_mass_gap (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      Curv.casimir_adjoint = N ∧
      HasMassGap (SUN N) ℋ theory := by
  sorry
