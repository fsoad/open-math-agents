import OMAStatements.S_oeis_a318202
import Mathlib.Tactic

-- Reduction oeis-a318202.R2 of A318202
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Unlike R1's plain finite/tail cut, this split uses the stronger second conjecture
-- recorded in OEIS A318202:
--   H1 = eventually every prime is 3 plus two twin primes (the sieve/asymptotic core);
--   H2 = the finitely many small primes below that threshold are handled directly.
-- main uses Twin 3 and the finite check to cover the whole range.

namespace OMA.R_oeis_a318202_R2

def H1 : Prop := ∃ N : ℕ, 11 ≤ N ∧ ∀ p : ℕ, p.Prime → N ≤ p →
  ∃ b c : ℕ, OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = 3 + b + c

def H2 : Prop := ∀ N : ℕ, 11 ≤ N → ∀ p : ℕ, p.Prime → 11 ≤ p → p < N →
  ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧
    OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318202.main := by
  intro hEvent hSmall
  intro p hp hp11
  rcases hEvent with ⟨N, hN11, hEv⟩
  by_cases hpN : N ≤ p
  · rcases hEv p hp hpN with ⟨b, c, hb, hc, heq⟩
    refine ⟨3, b, c, ?_, hb, hc, heq⟩
    norm_num [OMA.S_oeis_a318202.Twin]
  · exact hSmall N hN11 p hp hp11 (Nat.lt_of_not_ge hpN)

end OMA.R_oeis_a318202_R2
