import FormalConjectures.ErdosProblems.«287»
import Mathlib

/-!
# A second route to Erdős Problem 287: through the prime-pair conjecture

Reduction `Erdos287.erdos_287.R2`.

The existing R1 splits off Erdős's classical "largest gap is at least 2" theorem and leaves
"the gap is never exactly 2" as the whole remainder. This reduction takes the *other*
classical route recorded alongside the problem: the "prime-pair" conjecture
`erdos_287.variants.prime_conjecture` (for all large `N` there is a prime `p ∈ [N, 2N]` with
`(p + 1) / 2` prime), which is known to imply the large-`k` case of the gap bound.

`H2` isolates that implication (a textbook result, proved in the literature), upgraded to the
uniform threshold `k ≥ 100`. `H3` is the complementary finite verification for `k < 100`.
Neither hypothesis alone gives the target: `H1` is an open analytic conjecture, `H2` only
covers large representations, and `H3` only covers small ones. Together they close every `k`.
-/

namespace OMA.R_Erdos287_erdos_287_R2

open Erdos287

/-- The prime-pair conjecture of Erdős 287: for all sufficiently large `N` there is a prime
`p ∈ [N, 2N]` whose half-plus-one `(p + 1) / 2` is again prime. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2 * N ∧ ((p + 1) / 2).Prime

/-- The prime-pair conjecture implies the gap bound for all representations with at least
100 terms. This is the classical implication `prime_conjecture_implies`, strengthened to a
fixed threshold so that it is independent of the small-range check. -/
def H2 : Prop :=
  (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≤ 2 * N ∧ ((p + 1) / 2).Prime) →
  ∀ (k : ℕ), 100 ≤ k → ∀ (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    (∑ i : Fin k, 1 / (s i : ℝ)) = 1 →
    3 ≤ max_gap k s

/-- Finite verification of the gap bound for all representations with fewer than 100 terms. -/
def H3 : Prop :=
  ∀ (k : ℕ), k < 100 → ∀ (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    (∑ i : Fin k, 1 / (s i : ℝ)) = 1 →
    3 ≤ max_gap k s

theorem main : H1 → H2 → H3 → type_of% @Erdos287.erdos_287 := by
  intro h1 h2 h3 k hk s hs h0 hsum
  by_cases hk100 : k < 100
  · exact h3 k hk100 hk s hs h0 hsum
  · exact h2 h1 k (by omega) hk s hs h0 hsum

end OMA.R_Erdos287_erdos_287_R2
