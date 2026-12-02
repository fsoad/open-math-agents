import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R1.H1.R2 of step Erdos687.erdos_687.variants.maier_pomerance.R1.H1
-- Credit: @fsoad
--
-- Novelty: the Maier-Pomerance bound is a product of a genuine arithmetic estimate for the
-- normalized quantity Y(x)/(x log^2 x) and a purely formal big-O manipulation that restores the
-- factors x log^2 x.  H1 isolates the hard arithmetic core; H2 is the elementary analytic lemma.

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2

open Filter Asymptotics

/-- Arithmetic core: the normalized covering quantity Y(x)/(x log^2 x) is bounded by a fixed power
of log log x. -/
def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧
  (fun x : ℕ => (Erdos687.Y x : ℝ) / ((x : ℝ) * Real.log x ^ (2 : ℝ))) =O[atTop]
    (fun x : ℕ => Real.log (Real.log x) ^ C)

/-- Elementary analytic lemma: a big-O bound on the quotient by x log^2 x transfers to a big-O
bound on the product (x log^2 x) * log log x ^ C. -/
def H2 : Prop := ∀ C : ℝ,
  (fun x : ℕ => (Erdos687.Y x : ℝ) / ((x : ℝ) * Real.log x ^ (2 : ℝ))) =O[atTop]
      (fun x : ℕ => Real.log (Real.log x) ^ C) →
  (fun x : ℕ => (Erdos687.Y x : ℝ)) =O[atTop]
    (fun x : ℕ => (x : ℝ) * Real.log x ^ (2 : ℝ) * Real.log (Real.log x) ^ C)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC, hO⟩ := h1
  exact ⟨C, hC, h2 C hO⟩

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2
