import OMAStatements.S_mo_514052

-- Reduction mo-514052.R1 of A Laplacian interpretation of the Descartes quadratic form
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The weighted Descartes relation = a weighted matrix identity + Descartes' circle theorem

The question asks for two things. The first is a general linear-algebra fact about the
inversive-distance (weighted Laplacian) matrix of four arbitrary circles; the second, once the
circles are tangent, is exactly the classical Descartes circle theorem. This reduction isolates
those two genuinely different results instead of restating the conjunction.

* `H1` is the weighted matrix identity: for positive radii and arbitrary centres, if the
  inversive-distance matrix is invertible then the curvature vector is annihilated by its
  inverse quadratic form. This is the linear-algebra half of the question.

* `H2` is Descartes' circle theorem in its familiar scalar form: for four mutually externally
  tangent circles the curvatures satisfy `(sum k)^2 = 2 * sum (k^2)`. This is a known, deep
  theorem, stated here without any reference to matrices.

`main` establishes the first conjunct from `H1` by the definitional identity
`degree W - laplacian W = W`, and establishes the second by the finite-matrix computation that
identifies `kᵀ (completeLaplacian - 2I) k = 2 sum(k^2) - (sum k)^2`, then applies `H2`. The
geometric content is entirely in the two hypotheses.
-/

namespace OMA.R_mo_514052_R1

open OMA.S_mo_514052
open Matrix

/-- Weighted matrix identity: for positive radii and arbitrary centres, the curvature vector is
annihilated by the inverse of the inversive-distance matrix whenever that matrix is invertible. -/
def H1 : Prop :=
  ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    let W := weight x y r
    let k := curvature r
    W.det ≠ 0 → dotProduct k (W⁻¹ *ᵥ k) = 0

/-- Descartes' circle theorem in scalar form: four mutually externally tangent circles have
curvatures satisfying `(sum k)^2 = 2 * sum (k^2)`. -/
def H2 : Prop :=
  ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    (∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) →
    (∑ i : Fin 4, curvature r i) ^ 2 = 2 * ∑ i : Fin 4, (curvature r i) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_514052.main := by
  intro h1 h2 x y r hr
  constructor
  · simpa [laplacian] using h1 x y r hr
  · intro ht
    have hd := h2 x y r hr ht
    have hmat : dotProduct (curvature r)
        ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ (curvature r)) =
        2 * (∑ i : Fin 4, (curvature r i) ^ 2) - (∑ i : Fin 4, curvature r i) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, completeLaplacian, Fin.sum_univ_four]
      ring
    rw [hmat, hd]
    ring

end OMA.R_mo_514052_R1
