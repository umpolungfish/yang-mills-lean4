import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

open Metric Set TopologicalSpace

noncomputable section

variable {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [PseudoMetricSpace Y]

example (F G : C(K, Y)) :
    dist F G = sInf {C : ℝ | 0 ≤ C ∧ ∀ x, dist (F x) (G x) ≤ C} := by
  rw [show dist F G = dist (ContinuousMap.equivBoundedOfCompact K Y F)
    (ContinuousMap.equivBoundedOfCompact K Y G) from rfl,
    BoundedContinuousFunction.dist_eq]
  rfl

#check @le_csInf
#check @dist_pi_lt_iff
#check @Metric.tendsto_nhds
#check @abs_norm_sub_norm_le
#check @SchwartzMap.seminorm_nonneg
#check @ContinuousAt.inv
#check @Complex.norm_eq_abs

example (s : Set ℝ) (hs : s.Nonempty) (x : ℝ) (h : ∀ b ∈ s, x ≤ b) : x ≤ sInf s :=
  le_csInf hs h

end
