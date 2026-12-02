import OMAStatements.S_mo_205874
import Mathlib.Tactic

open MeasureTheory

-- Reduction mo-205874.R1 of Weak Morrey Spaces
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split along the two genuinely different ingredients:
--   H1 is a general Lebesgue-density criterion: a measurable set whose density in
--      every ball is bounded away from one has measure zero.
--   H2 is the elementary exponent extraction: the weak Morrey bound forces that
--      density condition for the superlevel set of |f| past a suitable level.
-- main combines them into the essential bound.

namespace OMA.R_mo_205874_R1

def H1 : Prop := ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ),
  MeasurableSet E → c < 1 →
  (∀ x : EuclideanSpace ℝ (Fin n), ∀ r : ℝ, 0 < r →
    (volume (E ∩ Metric.ball x r)).toReal ≤
      c * (volume (Metric.ball x r)).toReal) →
  volume E = 0

def H2 : Prop := ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
  Measurable f →
  (∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r t : ℝ), 0 < r → 0 < t →
    r ^ (-((n : ℝ) / p)) *
      (t * (volume (Metric.ball x r ∩ {y | t < |f y|})).toReal ^ (1 / p)) ≤ C) →
  ∃ (t : ℝ) (c : ℝ), c < 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ r : ℝ, 0 < r →
      (volume ({y | t < |f y|} ∩ Metric.ball x r)).toReal ≤
        c * (volume (Metric.ball x r)).toReal)

theorem main : H1 → H2 → type_of% @OMA.S_mo_205874.main := by
  intro hdensity hextract
  intro n p hp f hf hmor
  rcases hextract n p hp f hf hmor with ⟨t, c, hc, hbound⟩
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | t < |f y|} :=
    measurableSet_lt measurable_const hf.norm
  have hzero : volume {y : EuclideanSpace ℝ (Fin n) | t < |f y|} = 0 :=
    hdensity n {y | t < |f y|} c hmeas hc hbound
  refine ⟨t, ?_⟩
  rw [MeasureTheory.ae_iff]
  simpa [not_le] using hzero

end OMA.R_mo_205874_R1
