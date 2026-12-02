import OMAStatements.S_oeis_a178815

-- Reduction oeis-a178815.R1 of A178815: First base of a nonzero Fermat quotient mod the n-th prime.
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture splits into a genuine number-theoretic claim and a definitional one:
--   H1 is the hard arithmetic input: no prime is a Wieferich prime for BOTH bases 2 and 3.
--   H2 is the elementary sInf characterisation: once base 3 also has nonzero Fermat
--     quotient while base 2 has zero quotient, the first qualifying base is 3.
-- Neither is a restatement of the target: H1 says nothing about a(n), H2 is a
-- property of the defining set that holds independently of whether H1 is true.

namespace OMA.R_oeis_a178815_R1

/-- No prime is simultaneously Wieferich to bases 2 and 3: if p_n^2 divides
    2^(p_n-1)-1 then it does not divide 3^(p_n-1)-1. This is the open
    transcendence-free arithmetic core of the conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a178815.p n) ^ 2 ∣ 2 ^ (OMA.S_oeis_a178815.p n - 1) - 1 →
      ¬ (OMA.S_oeis_a178815.p n) ^ 2 ∣ 3 ^ (OMA.S_oeis_a178815.p n - 1) - 1

/-- The defining set of A178815 starts at 3 under the two hypotheses that base 2
    qualifies (Wieferich) and base 3 does not: the candidates 1 and 2 are ruled
    out and 3 is admitted, so the infimum is 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a178815.p n) ^ 2 ∣ 2 ^ (OMA.S_oeis_a178815.p n - 1) - 1 →
      ¬ (OMA.S_oeis_a178815.p n) ^ 2 ∣ 3 ^ (OMA.S_oeis_a178815.p n - 1) - 1 →
        OMA.S_oeis_a178815.a n = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178815.main := by
  intro h1 h2 n hn hw
  exact h2 n hn hw (h1 n hn hw)

end OMA.R_oeis_a178815_R1
