import OMAStatements.S_oeis_a329415
import Mathlib.Tactic

-- Reduction oeis-a329415.R1 of A329415
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split the permutation conjecture by the two distinct jobs:
--   H1 is the constructive prime-pattern core: a missing m can be inserted at some
--      later position, replacing a larger term, while keeping the window rule valid.
--   H2 is the elementary greedy/comparison step: such an insertion at the least
--      possible position yields a lexicographically smaller valid competitor.
-- main derives a contradiction with lexicographic minimality.

namespace OMA.R_oeis_a329415_R1

def H1 : Prop := ∀ s : ℕ → ℕ, OMA.S_oeis_a329415.IsLexEarliest s →
  ∀ m : ℕ, 0 < m → (∀ n, s n ≠ m) →
  ∃ n : ℕ, m < s n ∧
    OMA.S_oeis_a329415.IsValid (fun k => if k = n then m else s k)

def H2 : Prop := ∀ (s : ℕ → ℕ) (m : ℕ), (∀ n, s n ≠ m) →
  (∃ n : ℕ, m < s n ∧ OMA.S_oeis_a329415.IsValid (fun k => if k = n then m else s k)) →
  ∃ t : ℕ → ℕ, OMA.S_oeis_a329415.IsValid t ∧ OMA.S_oeis_a329415.LexLt t s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329415.main := by
  intro hinsert hlex
  intro s hs m hm
  by_contra hnot
  have hmiss : ∀ n, s n ≠ m := by
    intro n hn
    exact hnot ⟨n, hn⟩
  rcases hlex s m hmiss (hinsert s hs m hm hmiss) with ⟨t, htvalid, htlt⟩
  exact hs.2 t htvalid htlt

end OMA.R_oeis_a329415_R1
