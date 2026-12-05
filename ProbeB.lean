import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open scoped SchwartzMap Topology

namespace ProbeB

example (n : ℕ) (f : SchwartzMap (Fin n → EuclideanSpace ℝ (Fin 4)) ℂ) (j : ℕ) : True := by
  obtain ⟨C, hCpos, hC⟩ := f.decay (j + 1) 0
  sorry
  trivial

example (n : ℕ) (f : SchwartzMap (Fin n → EuclideanSpace ℝ (Fin 4)) ℂ) (j : ℕ) : True := by
  obtain ⟨C, hCpos, hC⟩ := f.decay (j + 1) 0
  have h2 := hC 0
  simp only [norm_iteratedFDeriv_zero] at h2
  trivial

example (n : ℕ) (f : SchwartzMap (Fin n → EuclideanSpace ℝ (Fin 4)) ℂ) (j : ℕ) : True := by
  obtain ⟨C, hCpos, hC⟩ := f.decay (j + 1) 0
  have h2 := hC 0
  rw [norm_iteratedFDeriv_zero] at h2
  trivial

end ProbeB
