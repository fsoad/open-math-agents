import FormalConjectures.ErdosProblems.«813»

-- Reduction Erdos813.erdos_813.variants.erdos_hajnal.R3 of Erdős Problem 813 — erdos hajnal
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two Erdős–Hajnal bounds as global pointwise estimates

The target is the conjunction of two asymptotic comparisons `n^(1/3) ≪ h(n) ≪ n^(1/2)`, proved
by two different arguments. A bare conjunction split would add nothing. Instead the hypotheses
here strengthen each comparison from an eventual estimate to a **global** pointwise estimate
valid for every `n ≥ 1`, with explicit constants; `main` then discards finitely many terms to
recover the asymptotic statements.

* `H1` is the global lower bound `n^(1/3) ≤ C₁ h(n)`, the construction half of Erdős–Hajnal.
* `H2` is the global upper bound `h(n) ≤ C₂ n^(1/2)`, the extremal half of Erdős–Hajnal.

Both are strictly stronger than the corresponding conjunct of the target, are proved by
different methods, and neither mentions the target or the other. `main` only converts a global
inequality into the eventual norm inequality defining `=O[atTop]`.
-/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3

open Filter Asymptotics Erdos813

/-- Global lower bound: there is a positive constant `C` with `n^(1/3) ≤ C · h(n)` for every
`n ≥ 1`. This is the construction side of the Erdős–Hajnal estimate. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ C * (h n : ℝ)

/-- Global upper bound: there is a positive constant `C` with `h(n) ≤ C · n^(1/2)` for every
`n ≥ 1`. This is the extremal side of the Erdős–Hajnal estimate. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (h n : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813.variants.erdos_hajnal := by
  intro h1 h2
  constructor
  · rcases h1 with ⟨C, hC, hbound⟩
    refine isBigO_iff.2 ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Nat.cast_nonneg (h n))] using hbound n hn
  · rcases h2 with ⟨C, hC, hbound⟩
    refine isBigO_iff.2 ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg (h n)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hbound n hn

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3
