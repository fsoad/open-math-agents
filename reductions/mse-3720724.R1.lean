import OMAStatements.S_mse_3720724
import Mathlib.Tactic

-- Reduction mse-3720724.R1 of Conjecture on the sum of prime factors
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split the infinitude claim along its two independent difficulties:
--   H1 is the analytic input, phrased as the infinitude of the concrete
--      parametrized family p * (p^2 - 2) with p and p^2 - 2 prime.
--   H2 is the elementary verification that each member of the family is a
--      composite squarefree solution of sopf(n) + 1 | n + 1.
-- main only takes the subset image inside the target set.

namespace OMA.R_mse_3720724_R1

def H1 : Prop :=
  {n : ℕ | ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p ^ 2 - 2) ∧ 2 < p ∧ n = p * (p ^ 2 - 2)}.Infinite

def H2 : Prop := ∀ p : ℕ, Nat.Prime p → Nat.Prime (p ^ 2 - 2) → 2 < p →
  1 < p * (p ^ 2 - 2) ∧
  ¬ (p * (p ^ 2 - 2)).Prime ∧
  Squarefree (p * (p ^ 2 - 2)) ∧
  OMA.S_mse_3720724.sopf (p * (p ^ 2 - 2)) + 1 ∣ p * (p ^ 2 - 2) + 1

theorem main : H1 → H2 → type_of% @OMA.S_mse_3720724.main := by
  intro hS hverify
  exact hS.mono (by
    intro n hn
    rcases hn with ⟨p, hp, hq, hp2, rfl⟩
    exact hverify p hp hq hp2)

end OMA.R_mse_3720724_R1
