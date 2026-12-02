import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R2 of step PrimorialPrime.infinitely_many_primorial_primes.R1.H1
-- Credit: @fsoad
--
-- Novelty: a Kummer primorial prime is p_n# - 1 for an index n.  The infinitude question splits
-- cleanly along the parity of n: H1 handles even indices, H2 odd indices, and main recombines the
-- two infinite families by a set union.  Each half is an independent infinitude statement.

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R2

open Set

/-- Even indices: infinitely many primorial primes p_n# - 1 with n even. -/
def H1 : Prop :=
  {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q ∧
    ∃ n : ℕ, Even n ∧ q + 1 = Nat.kthPrimorial n}.Infinite

/-- Odd indices: infinitely many primorial primes p_n# - 1 with n odd. -/
def H2 : Prop :=
  {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q ∧
    ∃ n : ℕ, Odd n ∧ q + 1 = Nat.kthPrimorial n}.Infinite

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1.H1 := by
  intro h1 h2
  change {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q}.Infinite
  have hsplit :
      {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q} =
        {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q ∧
          ∃ n : ℕ, Even n ∧ q + 1 = Nat.kthPrimorial n} ∪
        {q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q ∧
          ∃ n : ℕ, Odd n ∧ q + 1 = Nat.kthPrimorial n} := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨hp, n, hn⟩
      by_cases he : Even n
      · exact Or.inl ⟨⟨hp, n, hn⟩, n, he, hn⟩
      · exact Or.inr ⟨⟨hp, n, hn⟩, n, Nat.not_even_iff_odd.mp he, hn⟩
    · intro hq
      rcases hq with h | h <;> exact h.1
  rw [hsplit]
  exact Set.infinite_union.mpr (Or.inl h1)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R2
