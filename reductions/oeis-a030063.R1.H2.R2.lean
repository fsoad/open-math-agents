import OMAReductions.R_oeis_a030063_R1

-- Reduction oeis-a030063.R1.H2.R2 of step oeis-a030063.R1.H2
-- Credit: @fsoad
--
-- Novelty: the regularity theorem for Diophantine quadruples is split into an elementary
-- "the regular d extends the triple" step and the deep order-theoretic core "if d*e+1 is a square
-- then e <= d".  main combines them: the regular d is a Diophantine partner of a,b,c by H1, so
-- H2 forces e <= d, contradicting the assumed d < e.

namespace OMA.R_oeis_a030063_R1_H2_R2

/-- Elementary regularity: the explicitly defined d extends a Diophantine triple. -/
def H1 : Prop := ∀ a b c : ℕ, 0 < a → a < b → b < c →
  IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (b * c + 1) →
  let d := a + b + c + 2 * a * b * c +
    2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1)
  IsSquare (a * d + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)

/-- Deep core: if the regular d and an extension e satisfy that d*e+1 is a square, then e <= d. -/
def H2 : Prop := ∀ (a b c d e : ℕ), 0 < a → a < b → b < c → d < e →
  IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (b * c + 1) →
  (IsSquare (a * d + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)) →
  IsSquare (a * e + 1) → IsSquare (b * e + 1) → IsSquare (c * e + 1) →
  IsSquare (d * e + 1) → e ≤ d

theorem main : H1 → H2 → OMA.R_oeis_a030063_R1.H2 := by
  intro h1 h2
  intro a b c e
  let d := a + b + c + 2 * a * b * c +
    2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1)
  change 0 < a → a < b → b < c → d < e →
    IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (b * c + 1) →
    IsSquare (a * e + 1) → IsSquare (b * e + 1) → IsSquare (c * e + 1) →
    ¬ IsSquare (d * e + 1)
  intro ha hab hbc hde habs hacs hbcs haes hbes hces hdes
  have hdtri := h1 a b c ha hab hbc habs hacs hbcs
  have hle := h2 a b c d e ha hab hbc hde habs hacs hbcs hdtri haes hbes hces hdes
  omega

end OMA.R_oeis_a030063_R1_H2_R2
