import OMAStatements.S_mo_356225

/-!
Reduction of the flat augmentation-ideal question.

The target is the negation of a universal statement. A refutation is therefore
a single counterexample, and the split separates the construction of that
counterexample from the structural obstruction it witnesses:

* H1: there is a group G and a flat finitely generated submodule J of its
  integral group ring such that the augmentation ideal is also flat and
  finitely generated (the construction of the counterexample data).
* H2: for any such data no complementary finitely generated flat module L
  can split the augmentation ideal (the homological obstruction).

main assumes the universal statement, feeds it the H1 data to produce an L,
and contradicts H2.
-/

namespace OMA.R_mo_356225_R1

open OMA.S_mo_356225

def H1 : Prop := ∃ (G : Type) (_ : Group G)
    (J : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G)),
    IsFlatRightModule (MonoidAlgebra ℤ G) (augIdeal G) ∧
    (augIdeal G).FG ∧
    IsFlatRightModule (MonoidAlgebra ℤ G) J ∧ J.FG

def H2 : Prop := ∀ (G : Type) (_ : Group G)
    (J : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G)),
    IsFlatRightModule (MonoidAlgebra ℤ G) (augIdeal G) →
    (augIdeal G).FG →
    IsFlatRightModule (MonoidAlgebra ℤ G) J →
    J.FG →
    ¬ ∃ (L : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G)),
        IsFlatRightModule (MonoidAlgebra ℤ G) L ∧ L.FG ∧
        Nonempty ((↥J × ↥L) ≃ₗ[(MonoidAlgebra ℤ G)ᵐᵒᵖ] ↥(augIdeal G))

theorem main : H1 → H2 → type_of% @OMA.S_mo_356225.main := by
  intro hdata hobstruction hall
  obtain ⟨G, instG, J, hflatAug, hfgAug, hflatJ, hfgJ⟩ := hdata
  letI : Group G := instG
  exact (hobstruction G instG J hflatAug hfgAug hflatJ hfgJ)
    (hall G J hflatAug hfgAug hflatJ hfgJ)

end OMA.R_mo_356225_R1
