import OMAStatements.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle
import Mathlib

-- Reduction of the Grünbaum/Nash-Williams toroidal Hamiltonicity conjecture
-- by CONNECTIVITY THRESHOLD. H1 is the 5-connected case (a known theorem);
-- H2 isolates the genuinely open remainder: connectedness exactly 4.
-- Credit: @fsoad

open OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle

namespace OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1

-- H1: every 5-connected toroidal graph is Hamiltonian (known result).
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsKVertexConnected G 5 → IsToroidal G → G.IsHamiltonian

-- H2: the open core — 4-connected but not 5-connected toroidal graphs.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsKVertexConnected G 4 → IsToroidal G → ¬ IsKVertexConnected G 5 → G.IsHamiltonian

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle.main := by
  classical
  intro h1 h2 V _ _ G h4 ht
  by_cases h5 : IsKVertexConnected G 5
  · exact h1 V G h5 ht
  · exact h2 V G h4 ht h5

end OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1
