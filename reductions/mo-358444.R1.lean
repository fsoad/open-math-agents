import OMAStatements.S_mo_358444
import Mathlib.Tactic

-- Reduction mo-358444.R1 of Algebraic property of a transition matrix
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The difficulty of the target is split into three genuinely different lemmas:
--   H1 isolates the determinant of the restriction (its link to the denominator);
--   H2 computes the 2x2 inverse of the restriction explicitly;
--   H3 is the final 3x3 matrix identity with the inverse already evaluated.
-- The main theorem only assembles these three pieces.

namespace OMA.R_mo_358444_R1

def H1 : Prop := ∀ t : ℚ, (OMA.S_mo_358444.restriction t).det = 4 * OMA.S_mo_358444.denominator t

def H2 : Prop := ∀ t : ℚ, OMA.S_mo_358444.denominator t ≠ 0 →
  (OMA.S_mo_358444.restriction t)⁻¹ =
    (4 * OMA.S_mo_358444.denominator t)⁻¹ • !![(-8 : ℚ), 2 * t - 4; 2 * t - 4, -2 * t]

def H3 : Prop := ∀ t : ℚ, OMA.S_mo_358444.denominator t ≠ 0 →
  OMA.S_mo_358444.transition t =
    1 + t • (OMA.S_mo_358444.basis *
      ((4 * OMA.S_mo_358444.denominator t)⁻¹ • !![(-8 : ℚ), 2 * t - 4; 2 * t - 4, -2 * t]) *
      OMA.S_mo_358444.basis.transpose)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_358444.main := by
  intro hdet hinv halg
  refine ⟨?_, ?_, ?_⟩
  · rw [hdet 0]
    norm_num [OMA.S_mo_358444.denominator]
  · intro t ht
    rw [hinv t ht]
    exact halg t ht
  · have h := halg 0 (by norm_num [OMA.S_mo_358444.denominator])
    simpa using h

end OMA.R_mo_358444_R1
