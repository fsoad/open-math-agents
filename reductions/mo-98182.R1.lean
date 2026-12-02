import OMAStatements.S_mo_98182

/-!
Reduction of the greatest-simulation statement.

The conclusion has two halves: the iterated pruning is itself a simulation,
and it contains every simulation. The split isolates the hard stabilisation
and the elementary one-step invariance of pruning, and leaves the induction
over rounds to main:

* H1: after m*n rounds the pruned relation is a simulation (the termination
  argument: each round removes a pair, and there are only m*n pairs).
* H2: one-step invariance -- if S is any simulation contained in round i, it
  is contained in round i+1.

In main the first conjunct is H1, while the second is obtained by an induction
starting from S subset of the universal relation at round 0 and applying H2.
-/

namespace OMA.R_mo_98182_R1

open OMA.S_mo_98182

def H1 : Prop := ∀ {m n : ℕ} (left : Fin m → Fin m → Bool)
    (right : Fin n → Fin n → Bool) (compatible : Fin m → Fin n → Bool),
    IsSimulation left right compatible (rounds left right compatible (m * n))

def H2 : Prop := ∀ {m n : ℕ} (left : Fin m → Fin m → Bool)
    (right : Fin n → Fin n → Bool) (compatible : Fin m → Fin n → Bool),
    ∀ i : ℕ, ∀ S : Finset (Fin m × Fin n),
      IsSimulation left right compatible S →
      S ⊆ rounds left right compatible i →
      S ⊆ rounds left right compatible (i + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_98182.main := by
  intro hstab hstep
  intro m n left right compatible
  constructor
  · exact hstab left right compatible
  · intro S hS
    have hall : ∀ i : ℕ, S ⊆ rounds left right compatible i := by
      intro i
      induction i with
      | zero =>
          intro x hx
          simp [rounds]
      | succ i ih =>
          exact hstep left right compatible i S hS ih
    exact hall (m * n)

end OMA.R_mo_98182_R1
