import OMAStatements.S_mo_280787

/-!
Reduction of the added-mass torque statement.

The statement mixes one calculus computation with one elementary ring fact.
The split separates them cleanly and leaves the translation between the two
forms of the non-vanishing condition to main:

* H1 is the derivative computation of the kinetic-energy function at theta=0
  (the real analytic content: differentiating the two squared trigonometric
  combinations and simplifying the trigonometric values at 0).
* H2 is the general integral-domain fact that a product of three reals is
  nonzero exactly when each factor is nonzero.

In main the calculus hypothesis is instantiated directly, and H2 is applied to
the factors (m1 - m2), u and v; the remaining work is the passage between
(m1 - m2) != 0 and m1 != m2, which is done here.
-/

namespace OMA.R_mo_280787_R1

def H1 : Prop := ∀ (m₁ m₂ u v : ℝ),
    let E : ℝ → ℝ := fun θ =>
      (m₁ * (u * Real.cos θ + v * Real.sin θ)^2 +
        m₂ * (-u * Real.sin θ + v * Real.cos θ)^2) / 2
    HasDerivAt E ((m₁ - m₂) * u * v) 0

def H2 : Prop := ∀ (a b c : ℝ), a * b * c ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_280787.main := by
  intro h1 h2
  intro m₁ m₂ u v
  constructor
  · exact h1 m₁ m₂ u v
  · have h := h2 (m₁ - m₂) u v
    constructor
    · intro hn
      obtain ⟨hsub, hu, hv⟩ := h.mp hn
      exact ⟨sub_ne_zero.mp hsub, hu, hv⟩
    · rintro ⟨hm, hu, hv⟩
      exact h.mpr ⟨sub_ne_zero.mpr hm, hu, hv⟩

end OMA.R_mo_280787_R1
