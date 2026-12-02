import OMAStatements.S_mo_136188

/-!
Reduction of the bounded-generation-in-every-order question.

H1 is the existence of the requested example together with an embedded
nonabelian free subgroup. This isolates the hard part of the problem: the
small-cancellation construction (a regular file basis in every ordering,
using Muranov's diagram inequality) that produces a boundedly generated
group which is not virtually polycyclic.

H2 is the known structural theorem that a group containing a nonabelian
free subgroup is not virtually polycyclic: a finite-index polycyclic
subgroup would meet the free subgroup in a finite-index, hence nonabelian
free, subgroup, while polycyclic groups are solvable and so contain no
nonabelian free subgroup.

The free subgroup is precisely the witness that rules out virtual
polycyclicity, so the two hypotheses reconstruct the exact target.
-/
namespace OMA.R_mo_136188_R1

open OMA.S_mo_136188

def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ AllOrders G ∧
    ∃ K : Subgroup G, Nonempty (FreeGroup (Fin 2) ≃* K)

def H2 : Prop :=
  ∀ (G : Type) (_ : Group G), (∃ K : Subgroup G, Nonempty (FreeGroup (Fin 2) ≃* K)) →
    ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Polycyclic H

theorem main : H1 → H2 → type_of% @OMA.S_mo_136188.main := by
  rintro ⟨G, instG, hFG, hAO, K, hK⟩ h2
  exact ⟨G, instG, hFG, hAO, h2 G instG ⟨K, hK⟩⟩

end OMA.R_mo_136188_R1
