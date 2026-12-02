import OMAStatements.S_oeis_a179795
import Mathlib

-- Reduction of A179795 separating the ELEMENTARY isqrt minimization bound
-- (H1, independently provable) from the hard Diophantine record bound (H2).
-- Credit: @fsoad

namespace OMA.R_oeis_a179795_R1

-- H1: the distance x^11 - y^2 is minimized at y = isqrt(x^11).
def H1 : Prop :=
  ∀ (x y : ℕ), y ^ 2 < x ^ 11 →
    x ^ 11 - y ^ 2 ≥ x ^ 11 - (Nat.sqrt (x ^ 11)) ^ 2

-- H2: each record distance is a lower bound for the isqrt-minimized
-- distance at every later nonsquare x. This is the open Diophantine core.
def H2 : Prop :=
  ∀ p ∈ OMA.S_oeis_a179795.records, ∀ x : ℕ, p.1 ≤ x → ¬ IsSquare x →
    p.2 ≤ x ^ 11 - (Nat.sqrt (x ^ 11)) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179795.main := by
  intro h1 h2 p hp x y hx hnsq hy
  exact le_trans (h2 p hp x hx hnsq) (h1 x y hy)

end OMA.R_oeis_a179795_R1
