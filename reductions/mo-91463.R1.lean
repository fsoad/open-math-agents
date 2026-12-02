import OMAStatements.S_mo_91463
import Mathlib.Tactic

-- Reduction mo-91463.R1 of Identifying a system of ODEs
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split the finite-time collision statement into two independent ingredients:
--   H1 is a topological fact: a solution that never collides keeps the same
--      strict ordering of its four coordinates for all t >= 0.
--   H2 is the analytic core: once the ordering is fixed, an interior gap obeys
--      a one-sided differential inequality forcing a collision in finite time.
-- main combines them by contradiction.

namespace OMA.R_mo_91463_R1

def H1 : Prop := ∀ (m : Fin 4 → ℝ), (∀ j, 0 < m j) → ∀ (x : ℝ → Fin 4 → ℝ),
  (∀ t : ℝ, 0 ≤ t → ∀ j, HasDerivAt (fun s => x s j)
    (m j / ∏ k ∈ Finset.univ.erase j, (x t j - x t k)) t) →
  (∀ t : ℝ, 0 ≤ t → Pairwise fun i j => x t i ≠ x t j) →
  ∃ σ : Equiv.Perm (Fin 4), ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin 4,
    σ i < σ j → x t i < x t j

def H2 : Prop := ∀ (m : Fin 4 → ℝ), (∀ j, 0 < m j) → ∀ (x : ℝ → Fin 4 → ℝ),
  (∀ t : ℝ, 0 ≤ t → ∀ j, HasDerivAt (fun s => x s j)
    (m j / ∏ k ∈ Finset.univ.erase j, (x t j - x t k)) t) →
  ∀ σ : Equiv.Perm (Fin 4),
  (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin 4, σ i < σ j → x t i < x t j) →
  ∃ t : ℝ, 0 ≤ t ∧ ¬ Pairwise (fun i j => x t i ≠ x t j)

theorem main : H1 → H2 → type_of% @OMA.S_mo_91463.main := by
  intro horder hcollapse
  intro m hm x hx hpair
  rcases horder m hm x hx hpair with ⟨σ, hσ⟩
  rcases hcollapse m hm x hx σ hσ with ⟨t, ht, hnpair⟩
  exact hnpair (hpair t ht)

end OMA.R_mo_91463_R1
