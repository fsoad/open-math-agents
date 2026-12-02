import OMAStatements.S_mo_152205
import Mathlib.Tactic

open Filter Topology

-- Reduction mo-152205.R1 of Associated Legendre/Gegenbauer functions with complex degree
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split the asymptotic ratio into two pieces:
--   H1 is the elementary nonvanishing of the leading factor for large N.
--   H2 is the genuine asymptotic core: the Frobenius regular series tends to 1.
-- main cancels the leading factor and transports the limit.

namespace OMA.R_mo_152205_R1

def H1 : Prop := ∀ x p : ℝ, 1 < x → 0 < p →
  ∀ᶠ N : ℕ in Filter.atTop, OMA.S_mo_152205.leading N x ≠ 0

def H2 : Prop := ∀ x p : ℝ, 1 < x → 0 < p →
  Filter.Tendsto
    (fun N : ℕ => ∑' k, OMA.S_mo_152205.coeff N p k * ((x - 1) / (x + 1)) ^ k)
    Filter.atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_152205.main := by
  intro hlead hseries
  intro x p hx hp
  have hEq :
      (fun N : ℕ => OMA.S_mo_152205.conicalP N p x / OMA.S_mo_152205.leading N x) =ᶠ[Filter.atTop]
        (fun N : ℕ => ∑' k, OMA.S_mo_152205.coeff N p k * ((x - 1) / (x + 1)) ^ k) := by
    filter_upwards [hlead x p hx hp] with N hN
    simp [OMA.S_mo_152205.conicalP, hN]
  exact (hseries x p hx hp).congr' hEq.symm

end OMA.R_mo_152205_R1
