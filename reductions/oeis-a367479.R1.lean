import OMAStatements.S_oeis_a367479
import Mathlib.Tactic

-- Reduction oeis-a367479.R1 of A367479 (prime hailstone map)
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split the termination claim into its two independent parts:
--   H1 is the open uniform-descent core: there is a global bound K on how long an
--      orbit can go without dropping below its starting prime.
--   H2 is the proved implication: such a uniform bound reduces termination to a
--      finite base range (Bertrand gives step P <= 4P).
-- main applies the implication to the bound.

namespace OMA.R_oeis_a367479_R1

def H1 : Prop := ∃ K : ℕ, ∀ P : ℕ, P.Prime →
  ∃ k : ℕ, k ≤ K ∧ (OMA.S_oeis_a367479.step^[k]) P < P

def H2 : Prop :=
  (∃ K : ℕ, ∀ P : ℕ, P.Prime → ∃ k : ℕ, k ≤ K ∧ (OMA.S_oeis_a367479.step^[k]) P < P) →
  ∀ P : ℕ, P.Prime → ∃ k : ℕ, (OMA.S_oeis_a367479.step^[k]) P = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367479.main := by
  intro hdescent himplication
  exact himplication hdescent

end OMA.R_oeis_a367479_R1
