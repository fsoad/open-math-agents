import OMAStatements.S_oeis_a323590
import Mathlib

open Filter

-- Reduction of A323590 by separating an ELEMENTARY characterization from
-- the deep Artin/Chebotarev density input. H1 is the group-theoretic fact
-- "2 primitive root but 2^13 not  <=>  2 primitive root and p = 1 mod 13";
-- H2 is the analytic density of that congruence-defined set.
-- Credit: @fsoad

namespace OMA.R_oeis_a323590_R1

def H1 : Prop :=
  {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ orderOf (8192 : ZMod p) ≠ p - 1} =
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ p % 13 = 1}

def H2 : Prop :=
  Tendsto
    (fun N : ℕ =>
      (Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ p % 13 = 1} : ℝ) /
        (Nat.primeCounting N : ℝ))
    atTop (nhds ((12 / 155) * OMA.S_oeis_a323590.artin))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323590.main := by
  intro h1 h2
  have hcount : ∀ N : ℕ, OMA.S_oeis_a323590.count N =
      Set.ncard {p : ℕ | p ≤ N ∧ p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ p % 13 = 1} := by
    intro N
    unfold OMA.S_oeis_a323590.count
    congr 1
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hle, hprime, hord, hnot⟩
      have hs : p ∈ ({p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧
          orderOf (8192 : ZMod p) ≠ p - 1} : Set ℕ) := ⟨hprime, hord, hnot⟩
      rw [h1] at hs
      exact ⟨hle, hs.1, hs.2.1, hs.2.2⟩
    · rintro ⟨hle, hprime, hord, hmod⟩
      have hs : p ∈ ({p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧
          p % 13 = 1} : Set ℕ) := ⟨hprime, hord, hmod⟩
      rw [← h1] at hs
      exact ⟨hle, hs.1, hs.2.1, hs.2.2⟩
  simpa [H2, hcount] using h2

end OMA.R_oeis_a323590_R1
