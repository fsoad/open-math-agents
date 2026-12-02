import OMAStatements.S_oeis_a257926
import Mathlib.Tactic

-- Reduction oeis-a257926.R1 of A257926
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split Sun's conjecture into its two distinct difficulties:
--   H1 is the Chen-type prime-pattern input: a semiprime of two primes at indices
--      divisible by n whose value minus two is prime.
--   H2 is the independent index-divisibility statement: any such prime sits at an
--      index divisible by n in the prime sequence.
-- main glues the two witnesses together.

namespace OMA.R_oeis_a257926_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  ∃ i j p : ℕ, 0 < i ∧ i < j ∧ p.Prime ∧
    p + 2 = OMA.S_oeis_a257926.prime (i * n) * OMA.S_oeis_a257926.prime (j * n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime →
  (∃ i j : ℕ, 0 < i ∧ i < j ∧
    p + 2 = OMA.S_oeis_a257926.prime (i * n) * OMA.S_oeis_a257926.prime (j * n)) →
  ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a257926.prime (k * n) = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257926.main := by
  intro hchen hindex
  intro n hn
  rcases hchen n hn with ⟨i, j, p, hi, hij, hp, heq⟩
  rcases hindex n hn p hp ⟨i, j, hi, hij, heq⟩ with ⟨k, hk, hkp⟩
  exact ⟨k, i, j, hk, hi, hij, by simpa [hkp] using heq⟩

end OMA.R_oeis_a257926_R1
