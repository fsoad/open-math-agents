import OMAStatements.S_mo_363166

-- Reduction mo-363166.R1 of Equivalence between integrals over a reduced space
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is not a conjunction split: the two hypotheses separate different subjects.
--   H1 is a pure algebraic identity in the rational function field: once the two
--     integrals have been evaluated, the localization equivalence and the
--     vanishing criterion are elementary field arithmetic.
--   H2 is the actual cohomological content: inverting (X, am) and (-X, -ap)
--     inside the trivial-square-zero-extension algebra determines the integrals.

namespace OMA.R_mo_363166_R1

/-- The rational-function algebra: for arbitrary Euler data (am, ap, vm, vp) and
    an arbitrary rational function S, the localization identity is equivalent to
    S being the difference of the Euler integrals over X^2, and vanishing of S
    is equivalent to vanishing of that difference. -/
def H1 : Prop :=
  ∀ (am ap vm vp : ℚ) (S : RatFunc ℚ),
    (0 = S + (-algebraMap ℚ (RatFunc ℚ) (vm * am)) / RatFunc.X ^ 2 +
        algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2 ↔
      S = algebraMap ℚ (RatFunc ℚ) (vm * am - vp * ap) / RatFunc.X ^ 2) ∧
    (0 = S + (-algebraMap ℚ (RatFunc ℚ) (vm * am)) / RatFunc.X ^ 2 +
        algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2 →
      (S = 0 ↔ algebraMap ℚ (RatFunc ℚ) (vm * am - vp * ap) = 0))

/-- The integral evaluation: the inverse of (X, am) and of (-X, -ap) in the
    square-zero extension determines the two integrals as the Euler classes
    divided by the square of the equivariant parameter. -/
def H2 : Prop :=
  ∀ (am ap vm vp : ℚ) (um up : OMA.S_mo_363166.Coh),
    (show OMA.S_mo_363166.Coh from
      (RatFunc.X, algebraMap ℚ (RatFunc ℚ) am)) * um = 1 →
    (show OMA.S_mo_363166.Coh from
      (-RatFunc.X, -algebraMap ℚ (RatFunc ℚ) ap)) * up = 1 →
    OMA.S_mo_363166.equivIntegral vm um =
        -algebraMap ℚ (RatFunc ℚ) (vm * am) / RatFunc.X ^ 2 ∧
    OMA.S_mo_363166.equivIntegral vp up =
        algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_363166.main := by
  intro h1 h2 n d w₁ w₂ am ap vm vp um up hum hup
  rcases h2 am ap vm vp um up hum hup with ⟨hminus, hplus⟩
  dsimp only
  refine ⟨hminus, hplus, ?_, ?_⟩
  · rw [hminus, hplus]
    exact (h1 am ap vm vp
      (∑ p : Fin n, 1 / ((d p : RatFunc ℚ) * (w₁ p : RatFunc ℚ) *
        (w₂ p : RatFunc ℚ) * RatFunc.X ^ 2))).1
  · intro hzero
    rw [hminus, hplus] at hzero
    exact (h1 am ap vm vp
      (∑ p : Fin n, 1 / ((d p : RatFunc ℚ) * (w₁ p : RatFunc ℚ) *
        (w₂ p : RatFunc ℚ) * RatFunc.X ^ 2))).2 hzero

end OMA.R_mo_363166_R1
