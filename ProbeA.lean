import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open scoped SchwartzMap Topology

namespace ProbeA

example (n : ℕ) (f : SchwartzMap (Fin n → EuclideanSpace ℝ (Fin 4)) ℂ) (j : ℕ) : True := by
  obtain ⟨C, hCpos, hC⟩ := f.decay (j + 1) 0
  rw [norm_iteratedFDeriv_zero] at hC
  trivial

example {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [PseudoMetricSpace Y]
    (F G : C(K, Y)) (u : K) : dist (F u) (G u) ≤ dist F G :=
  (ContinuousMap.dist_le (by positivity)).mp le_rfl u

end ProbeA
