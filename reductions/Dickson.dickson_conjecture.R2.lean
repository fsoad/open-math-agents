import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.dickson_conjecture.R2, structurally different from R1
-- (which splits by cardinality). Here the conjecture is split into the
-- general-to-prime-tuples reduction (H1, a genuine CRT/admissibility lemma)
-- and the prime k-tuples conjecture itself (H2, the open core).
-- Credit: @fsoad

namespace OMA.R_Dickson_dickson_conjecture_R2

open Polynomial

-- H1: the general Dickson family reduces to an admissible prime tuple.
-- The fourth argument is exactly H2's proposition, written out.
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
    SchinzelCondition fs →
    (∀ s : Finset ℤ,
      SchinzelCondition (s.image fun b : ℤ => X + C b) →
        Infinite {n : ℕ | ∀ b ∈ s, ((n : ℤ) + b).natAbs.Prime}) →
      Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

-- H2: the prime k-tuples conjecture (open; contains twin primes).
def H2 : Prop :=
  ∀ s : Finset ℤ,
    SchinzelCondition (s.image fun b : ℤ => X + C b) →
      Infinite {n : ℕ | ∀ b ∈ s, ((n : ℤ) + b).natAbs.Prime}

theorem main : H1 → H2 → type_of% @Dickson.dickson_conjecture := by
  intro h1 h2 fs hfs hfs'
  exact h1 fs hfs hfs' h2

end OMA.R_Dickson_dickson_conjecture_R2
