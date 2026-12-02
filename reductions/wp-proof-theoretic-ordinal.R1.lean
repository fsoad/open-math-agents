import OMAStatements.S_wp_proof_theoretic_ordinal

-- Reduction wp-proof-theoretic-ordinal.R1 of Proof-theoretic ordinals of second-order arithmetic and ZFC
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The catalogue target places |Z2| between two landmark ordinals:
--   Gamma_0 < |Z2| < omega_1^CK.
-- These are two independent results of ordinal analysis, each isolated below as its own hypothesis.
-- The lower bound is Feferman-Jaeger (|ATR_0| = Gamma_0 and ATR_0 is a subsystem of Z2); the upper
-- bound is that |Z2| is a recursive ordinal (Rathjen, "The realm of ordinal analysis", Thm 2.21),
-- since Z2 is recursively axiomatized and Pi^1_1-sound. Neither hypothesis mentions the other, the
-- target, or main; main assembles the two independently proved bounds.

namespace OMA.R_wp_proof_theoretic_ordinal_R1

open Ordinal

/-- Feferman-Jaeger lower bound: Gamma_0 = |ATR_0| is strictly below the proof-theoretic ordinal of
full second-order arithmetic Z2. -/
def H1 : Prop := Γ₀ < OMA.S_wp_proof_theoretic_ordinal.z2Ordinal

/-- Rathjen upper bound: the proof-theoretic ordinal of Z2 is strictly recursive, i.e. below the
Church-Kleene ordinal omega_1^CK. -/
def H2 : Prop := OMA.S_wp_proof_theoretic_ordinal.z2Ordinal < OMA.S_wp_proof_theoretic_ordinal.omega1CK

theorem main : H1 → H2 → type_of% @OMA.S_wp_proof_theoretic_ordinal.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_wp_proof_theoretic_ordinal_R1
