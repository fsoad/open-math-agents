import OMAStatements.S_mo_431630
import Mathlib

-- Reduction by CANDIDATE + TRANSFER. H1 asks for a concrete nontrivial
-- space/index where the box topology coincides with the product topology
-- (the existence question). H2 is the general transfer lemma: whenever
-- those two topologies coincide, the identity gives a homeomorphism.
-- Credit: @fsoad

namespace OMA.R_mo_431630_R1

def H1 : Prop :=
  ∃ (X I : Type) (t : TopologicalSpace X),
    letI : TopologicalSpace X := t
    Infinite I ∧ t ≠ ⊤ ∧
      (inferInstance : TopologicalSpace (I → X)) =
        TopologicalSpace.generateFrom
          {s : Set (I → X) | ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ s = Set.pi Set.univ U}

def H2 : Prop :=
  ∀ (X I : Type) (t : TopologicalSpace X),
    letI : TopologicalSpace X := t
    (inferInstance : TopologicalSpace (I → X)) =
        TopologicalSpace.generateFrom
          {s : Set (I → X) | ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ s = Set.pi Set.univ U} →
      Nonempty (@Homeomorph (I → X) (I → X) inferInstance
        (TopologicalSpace.generateFrom
          {s : Set (I → X) | ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ s = Set.pi Set.univ U}))

theorem main : H1 → H2 → type_of% @OMA.S_mo_431630.main := by
  intro h1 h2
  rcases h1 with ⟨X, I, t, hInf, ht, heq⟩
  refine ⟨X, I, t, hInf, ht, ?_⟩
  exact h2 X I t heq

end OMA.R_mo_431630_R1
