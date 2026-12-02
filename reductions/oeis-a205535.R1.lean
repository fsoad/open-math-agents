import OMAStatements.S_oeis_a205535
import Mathlib.Tactic

-- Reduction oeis-a205535.R1 of A205535
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The equivalence has two directions of completely different difficulty:
--   H1 is the elementary prime direction: a prime n never gives the value -1
--      (finite-field algebra with x^2 - yx + 1 irreducible).
--   H2 is the open Selfridge/Underwood pseudoprime direction: every composite
--      n >= 2 gives -1, i.e. this Frobenius-type test has no pseudoprimes.
-- main just splits the biconditional.

namespace OMA.R_oeis_a205535_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n.Prime → OMA.S_oeis_a205535.a n ≠ -1

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → OMA.S_oeis_a205535.a n = -1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205535.main := by
  intro hprime hcomp
  intro n hn
  constructor
  · intro ha hnp
    exact hprime n hn hnp ha
  · intro hnp
    exact hcomp n hn hnp

end OMA.R_oeis_a205535_R1
