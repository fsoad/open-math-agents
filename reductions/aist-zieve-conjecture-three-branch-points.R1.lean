import OMAStatements.S_aist_zieve_conjecture_three_branch_points

/-!
Reduction of Zieve's three-branch-point realizability conjecture.

The conjecture asks for a transitive triple of permutations of prescribed
cycle types with product one, subject to a genus condition and a numerical
non-exceptionality condition. The novelty is the split into two mathematically
different statements rather than a cut along the conclusion's conjunction:

* H1 is the purely group-theoretic existence of a factorization of the identity
  into permutations of the three prescribed cycle types (the genus condition is
  its inputs). This is the known-but-deep combinatorial side of the problem.
* H2 is a transitivity criterion: once the numerical non-exceptionality
  condition holds, ANY such factorization is automatically transitive. This
  isolates the genuinely open side of the conjecture.

The assembly in main is short but real: it takes the factorization from H1 and
feeds it, together with the non-exceptionality hypothesis, into H2.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1

def H2 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∀ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 →
      Transitive x y z

theorem main : H1 → H2 → type_of% @OMA.S_aist_zieve_conjecture_three_branch_points.main := by
  intro h1 h2
  intro d hd a b c ha hb hc hnum hneq
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h1 d hd a b c ha hb hc hnum
  exact ⟨x, y, z, hx, hy, hz, hxyz, h2 d hd a b c ha hb hc hneq x y z ⟨hx, hy, hz, hxyz⟩⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1
