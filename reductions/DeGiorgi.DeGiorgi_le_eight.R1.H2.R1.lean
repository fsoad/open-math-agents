import OMAReductions.R_DeGiorgi_DeGiorgi_le_eight_R1

-- Reduction DeGiorgi.DeGiorgi_le_eight.R1.H2.R1 of step DeGiorgi.DeGiorgi_le_eight.R1.H2
-- Credit: @fsoad

/-!
# Savin's one-dimensionality theorem + an analytic bridge

The step asserts that a bounded solution of the De Giorgi equation in dimension 8 with positive
first derivative and the two vertical limits is one-dimensional in the sense that all first
partial derivatives are in a fixed ratio. This is Savin's 2009 Annals theorem plus a short
calculus deduction. The reduction separates those two parts.

* `H1` is Savin's theorem itself: under exactly the step's hypotheses there are a continuous
  linear functional `L` and a profile `g` with `u x = g (L x)`. This is the deep PDE input.

* `H2` is the analytic bridge: for any function factored through a linear functional, the
  derivative quotients are constant. It is a purely calculus statement, independent of the
  equation and of the limits.

`main` obtains the factorisation from `H1`, converts positivity of the line derivative into
nonvanishing of the ordinary first partial derivative using `ContDiff.differentiable` and
`DifferentiableAt.lineDeriv_eq_fderiv`, and applies `H2`.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1

open Filter Topology

/-- Savin's theorem (Annals of Math. 169, 2009): in dimension 8 the solution is a function of a
single linear functional. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 8),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))) →
    ∃ (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) (g : ℝ → ℝ),
      ∀ x : EuclideanSpace ℝ (Fin 8), u x = g (L x)

/-- Analytic bridge: a function factored through a linear functional has constant quotients of
first partial derivatives. -/
def H2 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 8) → ℝ) (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) (g : ℝ → ℝ),
    (∀ x : EuclideanSpace ℝ (Fin 8), u x = g (L x)) →
    (∀ x : EuclideanSpace ℝ (Fin 8), fderiv ℝ u x (EuclideanSpace.single 0 1) ≠ 0) →
    ∃ c : Fin 8 → ℝ, ∀ (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8),
      fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x (EuclideanSpace.single 0 1)

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_le_eight_R1.H2 := by
  intro h1 h2
  intro u hu hp hlim
  obtain ⟨L, g, hug⟩ := h1 u hu hp hlim
  refine h2 u L g hug ?_
  intro x
  have hdiff : DifferentiableAt ℝ u x :=
    (hu.regular.differentiable (by norm_num)).differentiableAt
  have hpos : 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact hp x
  exact ne_of_gt hpos

end OMA.R_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1
