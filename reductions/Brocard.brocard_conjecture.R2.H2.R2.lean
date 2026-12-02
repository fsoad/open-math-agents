import OMAReductions.R_Brocard_brocard_conjecture_R2

-- Reduction Brocard.brocard_conjecture.R2.H2.R2 of step Brocard.brocard_conjecture.R2.H2
-- Credit: @fsoad
--
-- Novelty: the step asserts at least four primes between consecutive prime squares for every
-- n >= 40.  It splits into a finite initial range (a bounded, machine-checkable verification) and
-- an unbounded asymptotic core.  The finite range is isolated as H1; H2 is the genuine
-- distribution-of-primes statement for all larger n.

open Finset

namespace OMA.R_Brocard_brocard_conjecture_R2_H2_R2

/-- Finite initial range: the four-prime bound holds for 40 <= n <= 1000 (checkable by computation). -/
def H1 : Prop := ∀ n : ℕ, 40 ≤ n → n ≤ 1000 →
  letI prev := n.nth Nat.Prime
  letI next := (n + 1).nth Nat.Prime
  4 ≤ ((Ioo (prev ^ 2) (next ^ 2)).filter Nat.Prime).card

/-- Asymptotic core: the four-prime bound holds for every n > 1000. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  letI prev := n.nth Nat.Prime
  letI next := (n + 1).nth Nat.Prime
  4 ≤ ((Ioo (prev ^ 2) (next ^ 2)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R2.H2 := by
  intro h1 h2
  intro n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Brocard_brocard_conjecture_R2_H2_R2
