import OMAStatements.S_oeis_a212990
import Mathlib.Tactic

-- Reduction oeis-a212990.R1 of A212990 (generalized Gilbreath / lizard effect)
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is the conjunction of two independent open conjectures:
--   H1 = Gilbreath existence: some iterated difference row begins with 1.
--   H2 = lizard persistence: once a row begins with 1, every later row does too.
-- Neither implies the other, so proving them separately is the natural split.

namespace OMA.R_oeis_a212990_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ i, OMA.S_oeis_a212990.row n i 0 = 1

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ i, OMA.S_oeis_a212990.row n i 0 = 1 →
  ∀ i', i ≤ i' → OMA.S_oeis_a212990.row n i' 0 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212990.main := by
  intro hex hpersist
  intro n hn
  exact ⟨hex n hn, hpersist n hn⟩

end OMA.R_oeis_a212990_R1
