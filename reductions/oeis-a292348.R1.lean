import OMAStatements.S_oeis_a292348
import Mathlib

-- Reduction of OEIS A292348 (infinite many pri-most numbers) by a
-- Euclid-style construction: split off the known infinitude of the primes
-- (H1) from the hard injective construction of a pri-most number from a
-- prime (H2). The glue is a genuine image-of-infinite-set argument.
-- Credit: @fsoad

namespace OMA.R_oeis_a292348_R1

-- H1: Euclid's theorem — there are infinitely many primes (known).
def H1 : Prop := Set.Infinite {p : ℕ | Nat.Prime p}

-- H2: an injective family of pri-most numbers indexed by the primes —
-- the genuinely hard constructive content of the conjecture.
def H2 : Prop :=
  ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ p : ℕ, Nat.Prime p → OMA.S_oeis_a292348.IsPriMost (f p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292348.main := by
  intro h1 h2
  rcases h2 with ⟨f, hf, hpri⟩
  have himage : (f '' {p : ℕ | Nat.Prime p}).Infinite :=
    h1.image (fun a _ b _ hab => hf hab)
  have hsub : f '' {p : ℕ | Nat.Prime p} ⊆ {n : ℕ | OMA.S_oeis_a292348.IsPriMost n} := by
    rintro n ⟨p, hp, rfl⟩
    exact hpri p hp
  exact himage.mono hsub

end OMA.R_oeis_a292348_R1
