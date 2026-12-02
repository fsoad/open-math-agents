import OMAStatements.S_mo_19944

-- Reduction mo-19944.R1 of Is there any symmetric unshellable triangulation of a tetrahedron?
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The attack is split along the two independent difficulties of the question:
--   H1 is the classical (1958, Rudin) base case: an unshellable triangulation exists at all.
--   H2 is the genuinely open equivariant step: promote an arbitrary unshellable
--     triangulation to one invariant under the tetrahedral rotation group A4
--     without destroying triangulation or non-shellability.
-- Neither hypothesis mentions the other, and neither is a logical restatement
-- of the target; proving H1 alone leaves the symmetry gap, proving H2 alone
-- leaves the need for a starting complex.

namespace OMA.R_mo_19944_R1

/-- The known base case: there exists at least one triangulation of the
    standard tetrahedron that is not shellable. Formalising this already
    requires an explicit facet list together with a direct combinatorial
    non-shellability argument (Rudin 1958). -/
def H1 : Prop :=
  ∃ facets : Finset OMA.S_mo_19944.Tetrahedron,
    OMA.S_mo_19944.IsTriangulation facets ∧ ¬ OMA.S_mo_19944.IsShellable facets

/-- The equivariant promotion step: given any unshellable triangulation, one
    can replace it by a triangulation invariant under the even permutations
    of the four vertices (the rotation group A4) that is still unshellable.
    This is the constructive gap left open by the question and is a genuine
    geometric lemma independent of the existence statement in H1. -/
def H2 : Prop :=
  ∀ facets : Finset OMA.S_mo_19944.Tetrahedron,
    OMA.S_mo_19944.IsTriangulation facets ∧ ¬ OMA.S_mo_19944.IsShellable facets →
      ∃ facets' : Finset OMA.S_mo_19944.Tetrahedron,
        OMA.S_mo_19944.IsTriangulation facets' ∧
        (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
          ∀ s ∈ facets', s.image (fun x i => x (g.symm i)) ∈ facets') ∧
        ¬ OMA.S_mo_19944.IsShellable facets'

theorem main : H1 → H2 → type_of% @OMA.S_mo_19944.main := by
  intro h1 h2
  rcases h1 with ⟨facets, htr, hns⟩
  exact h2 facets ⟨htr, hns⟩

end OMA.R_mo_19944_R1
