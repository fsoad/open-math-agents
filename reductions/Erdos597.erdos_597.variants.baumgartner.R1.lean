import FormalConjectures.ErdosProblems.«597»

-- Reduction Erdos597.erdos_597.variants.baumgartner.R1 of Erdős Problem 597 — baumgartner
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A negative ordinal partition relation = a colouring + a no-blue-copy lemma

Unfolding `OrdinalGraphRamsey`, the target says that for every complementary red/blue colouring
of the pairs of `ω_1^2`, either a red clique of order type `ω_1 · ω` appears, or a blue copy of
`K_{ℵ_0,ℵ_0}` appears. Its negation is therefore the conjunction of two genuinely different
mathematical tasks, and this reduction separates exactly along that seam.

* `H1` builds a complementary colouring of `ω_1^2` with no red clique of order type `ω_1 · ω`.
  This is the combinatorial construction half of Baumgartner's argument (a nontrivial colouring
  of the uncountable ordinal square).

* `H2` says that any colouring of `ω_1^2` with no such red clique also has no blue copy of the
  countable complete bipartite graph. This is the structural half of the argument, and it is
  stated here as a lemma independent of the particular colouring produced by `H1`.

Neither hypothesis mentions the other or the target. `main` only unfolds the negation of the
Ramsey property and applies the two hypotheses to one and the same colouring: `H1` supplies the
colouring and rules out the red alternative, `H2` rules out the blue alternative. All of the
ordinal-Ramsey difficulty sits in the two hypotheses rather than in the assembly.
-/

namespace OMA.R_Erdos597_erdos_597_variants_baumgartner_R1

open Cardinal Ordinal
open scoped Cardinal Ordinal

/-- There is a complementary red/blue colouring of the pairs of `ω_1 ^ 2` with no red clique of
order type `ω_1 * ω`. This is the colouring-construction half of Baumgartner's argument. -/
def H1 : Prop :=
  ∃ (red blue : SimpleGraph (((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType)),
    IsCompl red blue ∧
    ¬ ∃ s : Set (((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType),
      red.IsClique s ∧ typeLT s = (ω_ 1 : Ordinal.{0}) * (ω : Ordinal.{0})

/-- Any complementary colouring of the pairs of `ω_1 ^ 2` without a red clique of order type
`ω_1 * ω` also has no blue copy of the countable complete bipartite graph. This is the
no-blue-copy half of Baumgartner's argument, isolated from the choice of colouring. -/
def H2 : Prop :=
  ∀ (red blue : SimpleGraph (((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType)),
    IsCompl red blue →
    (¬ ∃ s : Set (((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType),
      red.IsClique s ∧ typeLT s = (ω_ 1 : Ordinal.{0}) * (ω : Ordinal.{0})) →
    ∀ f : (ℕ ⊕ ℕ) → (((ω_ 1 : Ordinal.{0}) ^ (2 : ℕ)).ToType),
      Function.Injective f →
      ¬ (∀ a b : ℕ ⊕ ℕ, (completeBipartiteGraph ℕ ℕ).Adj a b → blue.Adj (f a) (f b))

theorem main : H1 → H2 → type_of% @Erdos597.erdos_597.variants.baumgartner := by
  intro h1 h2
  intro hRamsey
  obtain ⟨red, blue, hcompl, hnored⟩ := h1
  have hnoBlue := h2 red blue hcompl hnored
  rcases hRamsey red blue hcompl with hred | hblue
  · exact hnored hred
  · obtain ⟨f, hfinj, fadj⟩ := hblue
    exact hnoBlue f hfinj fadj

end OMA.R_Erdos597_erdos_597_variants_baumgartner_R1
