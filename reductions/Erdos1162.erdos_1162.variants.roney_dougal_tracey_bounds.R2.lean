import FormalConjectures.ErdosProblems.«1162»

-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R2 of Erdős Problem 1162 — roney dougal tracey bounds
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Roney-Dougal–Tracey sandwich = two independent exponent estimates

The target asks for two positive constants `α` and `β` giving a lower and an upper estimate for
the number of subgroups of a symmetric group. These are proved by different arguments: a
construction gives the lower bound, and a counting/growth argument gives the upper bound. The
reduction isolates the two constants instead of leaving them entangled in one existential.

* `H1` is the lower estimate: some `α > 0` works for every `n > 1`.
* `H2` is the upper estimate: some `β` works for every `n > 1`.

Neither hypothesis mentions the other or the target. `main` chooses the two constants and
assembles the two inequalities pointwise.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R2

open Erdos1162

/-- Lower Roney-Dougal–Tracey estimate: a positive exponent coefficient `α` valid for all
`n > 1`. -/
def H1 : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 < n →
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + α * (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ f n

/-- Upper Roney-Dougal–Tracey estimate: an exponent coefficient `β` valid for all `n > 1`. -/
def H2 : Prop :=
  ∃ β : ℝ, ∀ n : ℕ, 1 < n →
    (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2))

theorem main : H1 → H2 → type_of% @Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds := by
  intro h1 h2
  obtain ⟨α, hα, hlow⟩ := h1
  obtain ⟨β, hup⟩ := h2
  exact ⟨α, hα, β, fun n hn => ⟨hlow n hn, hup n hn⟩⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R2
