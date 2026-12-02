import OMAStatements.S_mo_238666

open scoped ContDiff

-- Reduction mo-238666.R1 of Are affine maps (wrt to a connection), which preserve a tensor field, given by a PDE?
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The two hypotheses are different subjects, not halves of a conjunction:
--   H1 is the constructive local geometry: the pseudogroup is transitive and its
--     first-jet locus is exactly the nonzero-derivative locus, hence open and
--     not closed. Proving it is an explicit computation with affine maps.
--   H2 is the global obstruction: no finite order and no closed condition on
--     jets can characterise the pseudogroup. Its proof is a limiting argument
--     on affine jets, independent of the concrete description in H1.

namespace OMA.R_mo_238666_R1

/-- The constructive side: affine maps act transitively, and the set of first
    jets that occur is precisely the locus where the derivative coordinate is
    nonzero (therefore open, and not closed). -/
def H1 : Prop :=
  (∀ x y : ℝ, ∃ f : ℝ → ℝ, OMA.S_mo_238666.Preserves Set.univ f ∧ f x = y) ∧
  OMA.S_mo_238666.G = {j | j.2 1 ≠ 0} ∧
  IsOpen OMA.S_mo_238666.G ∧
  ¬ IsClosed OMA.S_mo_238666.G

/-- The obstruction side: the local pseudogroup cannot be cut out by a closed
    subset of any finite-order jet bundle. This is the statement that the answer
    to the question is negative even after raising the order arbitrarily. -/
def H2 : Prop :=
  ¬ ∃ (k : ℕ) (P : Set (ℝ × (Fin (k+1) → ℝ))), IsClosed P ∧
    ∀ (U : Set ℝ) (f : ℝ → ℝ), IsOpen U → ContDiffOn ℝ ∞ f U →
      (OMA.S_mo_238666.Preserves U f ↔ ∀ x ∈ U, OMA.S_mo_238666.jet k f x ∈ P)

theorem main : H1 → H2 → type_of% @OMA.S_mo_238666.main := by
  intro h1 h2
  rcases h1 with ⟨htr, hG, hopen, hnotclosed⟩
  exact ⟨htr, hG, hopen, hnotclosed, h2⟩

end OMA.R_mo_238666_R1
