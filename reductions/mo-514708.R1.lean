import OMAStatements.S_mo_514708

/-!
Reduction of the permutable-prime question to repunit primes.

A repunit (all digits equal to 1) is automatically permutable, since every
rearrangement of its digit list is the same list. So the affirmative answer
follows from the classical open conjecture that infinitely many repunit primes
exist. The split makes that implication explicit rather than restating the
target:

* H1: the set of prime repunits is infinite (the deep open input).
* H2: every prime repunit is permutable (a purely structural fact about
  digit lists, proved once for all repunits).

main applies Set.Infinite.mono to the inclusion given by H2.
-/

namespace OMA.R_mo_514708_R1

def H1 : Prop := {p : ℕ | ∃ n : ℕ, 0 < n ∧
    p = Nat.ofDigits 10 (List.replicate n 1) ∧ p.Prime}.Infinite

def H2 : Prop := ∀ p : ℕ,
    (∃ n : ℕ, 0 < n ∧ p = Nat.ofDigits 10 (List.replicate n 1) ∧ p.Prime) →
      OMA.S_mo_514708.Permutable p

theorem main : H1 → H2 → type_of% @OMA.S_mo_514708.main := by
  intro hInf hrep
  exact Set.Infinite.mono (fun p hp => hrep p hp) hInf

end OMA.R_mo_514708_R1
