import OMAStatements.S_mo_366285

/-!
Reduction of the Jeffrey-rule characterization question.

H1 is the deep input: agreement with Jeffrey's rule forces D to have the
f-divergence representation D(q,p) = sum p_x f(q_x/p_x) for some function f.
This is the Diaconis--Zabell-type characterization and is the real content of
the question.

H2 is the elementary but independent part: once such a representation is
known, nonnegativity of D and vanishing on the diagonal force f to be convex
on the positive reals and to satisfy f(1) = 0.

main combines the representation with the convexity/normalization lemma. The
split separates a hard characterization theorem from a convexity argument,
rather than splitting the definition of IsFDivergence into its conjuncts.
-/
namespace OMA.R_mo_366285_R1

open OMA.S_mo_366285

def H1 : Prop :=
  ∀ (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    AgreesWithJeffrey n D →
    ∃ f : ℝ → ℝ, ∀ p q : Fin n → ℝ,
      IsProb p → (∀ x, 0 < p x) → IsProb q → (∀ x, 0 < q x) →
        D q p = ∑ x, p x * f (q x / p x)

def H2 : Prop :=
  ∀ (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (f : ℝ → ℝ),
    (∀ p q, IsProb p → (∀ x, 0 < p x) → IsProb q → 0 ≤ D q p) →
    (∀ p, IsProb p → (∀ x, 0 < p x) → D p p = 0) →
    (∀ p q, IsProb p → (∀ x, 0 < p x) → IsProb q → (∀ x, 0 < q x) →
      D q p = ∑ x, p x * f (q x / p x)) →
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_366285.main := by
  intro hRep hConv n D hnonneg hzero hJeff
  obtain ⟨f, hf⟩ := hRep n D hJeff
  obtain ⟨hconv, hf1⟩ := hConv n D f hnonneg hzero hf
  exact ⟨f, hconv, hf1, hf⟩

end OMA.R_mo_366285_R1
