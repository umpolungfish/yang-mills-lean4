module

import Judge.DeepMindYangMills
import Judge.DeepMindSUNCompact

open scoped Real InnerProductSpace Topology Matrix BigOperators
open scoped SchwartzMap
open MeasureTheory
open TopologicalSpace

/-!
# Judging challenge: DeepMind's 4D Yang-Mills Existence and Mass Gap

The two `@[category research open]` conjectures from
`google-deepmind/formal-conjectures` PR #7636, restated verbatim (statement
text identical to `Judge/DeepMindYangMills.lean`). This file is the contract a
candidate solution is judged against. Both statements are open: each carries
`sorry` here, which the judge rejects.
-/

open DMYangMills

/-- **Clay Millennium Prize Problem: 4D Yang-Mills Existence and Mass Gap**
(Arthur Jaffe & Edward Witten, 2000, Section 4, p. 6)

For any compact simple Lie group $G$, there exists a classical gauge-invariant curvature
polynomial algebra `Curv : CurvaturePolynomialAlgebra G` and a non-trivial four-dimensional
quantum Yang-Mills theory on $\mathbb{R}^{1,3}$ satisfying the Wightman axioms, admitting
local quantum field operators in correspondence with gauge-invariant polynomials in the
curvature $F$ and its covariant derivatives with short-distance correlations governed by
asymptotic freedom ($b_0 = \frac{11 C_2(G)}{48\pi^2} > 0$) and perturbative renormalization,
and possessing a strictly positive mass gap $\Delta > 0$. -/
theorem yang_mills_existence_and_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (Curv : CurvaturePolynomialAlgebra G)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills G ℋ Curv),
      HasMassGap G ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(N)$ for any $N \ge 2$ (PR #7636, verbatim). -/
theorem yang_mills_sun_mass_gap (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      Curv.casimir_adjoint = N ∧
      HasMassGap (SUN N) ℋ theory := by
  sorry
