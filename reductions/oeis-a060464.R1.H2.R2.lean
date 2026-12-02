import OMAReductions.R_oeis_a060464_R1

-- Reduction oeis-a060464.R1.H2.R2 of step oeis-a060464.R1.H2
-- Credit: @fsoad
--
-- Novelty: the four admissible residue classes mod 9 come in sign-pairs (1 <-> 8, 2 <-> 7),
-- because x^3+y^3+z^3 is odd under global negation of the witnesses.  So the whole positive
-- three-cubes question reduces to the two classes 1 and 2 over the INTEGERS, plus an elementary
-- sign-symmetry lemma.  H1 is the genuine Diophantine core; H2 moves the "negative" half of the
-- difficulty into a separately provable one-line lemma.

namespace OMA.R_oeis_a060464_R1_H2_R2

/-- Diophantine core (over the integers): every integer congruent to 1 or 2 modulo 9 is a sum of
three integer cubes. -/
def H1 : Prop := ∀ z : ℤ, (z % 9 = 1 ∨ z % 9 = 2) →
    ∃ x y w : ℤ, z = x ^ 3 + y ^ 3 + w ^ 3

/-- Sign symmetry: if z is a sum of three integer cubes, then so is -z (negate the witnesses). -/
def H2 : Prop := ∀ z : ℤ, (∃ x y w : ℤ, z = x ^ 3 + y ^ 3 + w ^ 3) →
    ∃ x y w : ℤ, (-z) = x ^ 3 + y ^ 3 + w ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1.H2 := by
  intro h1 h2
  intro n hn
  rcases hn with h | h | h | h
  · have hz : (n : ℤ) % 9 = 1 := by omega
    exact h1 (n : ℤ) (Or.inl hz)
  · have hz : (n : ℤ) % 9 = 2 := by omega
    exact h1 (n : ℤ) (Or.inr hz)
  · have hz : (-(n : ℤ)) % 9 = 2 := by omega
    have hneg : ∃ x y w : ℤ, (-(n : ℤ)) = x ^ 3 + y ^ 3 + w ^ 3 :=
      h1 (-(n : ℤ)) (Or.inr hz)
    simpa using h2 (-(n : ℤ)) hneg
  · have hz : (-(n : ℤ)) % 9 = 1 := by omega
    have hneg : ∃ x y w : ℤ, (-(n : ℤ)) = x ^ 3 + y ^ 3 + w ^ 3 :=
      h1 (-(n : ℤ)) (Or.inl hz)
    simpa using h2 (-(n : ℤ)) hneg

end OMA.R_oeis_a060464_R1_H2_R2
