import OMAStatements.S_mo_409175
import Mathlib.Tactic

open Matrix Filter Topology
open scoped ComplexOrder

-- Reduction mo-409175.R1 of Matrix logarithm of unitary factor from polar decomposition
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The closed-form two-dimensional formula is split into its two genuinely different
-- computational halves: Hpolar identifies the unitary polar factor from the trace and
-- the commutator determinant; Hlog identifies the Hermitian logarithm and its spectrum.
-- The counterexample families and the three-dimensional obstruction are kept separate.

namespace OMA.R_mo_409175_R1

def H1 : Prop := ∀ (X Y : OMA.S_mo_409175.M), X.PosDef → Y.PosDef →
  let A := X * Y
  let C := OMA.S_mo_409175.matrixComm X Y
  let t := A.trace.re
  let s := Real.sqrt C.det.re
  let a := Real.arctan (s / t)
  let W := (Real.sqrt (t ^ 2 + s ^ 2))⁻¹ • (t • (1 : OMA.S_mo_409175.M) + C)
  let H := (-Complex.I) • ((a / s) • C)
  0 < t ∧ 0 ≤ s ∧ OMA.S_mo_409175.IsPolarFactor W A ∧ (s = 0 → C = 0 ∧ W = 1)

def H2 : Prop := ∀ (X Y : OMA.S_mo_409175.M), X.PosDef → Y.PosDef →
  let A := X * Y
  let C := OMA.S_mo_409175.matrixComm X Y
  let t := A.trace.re
  let s := Real.sqrt C.det.re
  let a := Real.arctan (s / t)
  let W := (Real.sqrt (t ^ 2 + s ^ 2))⁻¹ • (t • (1 : OMA.S_mo_409175.M) + C)
  let H := (-Complex.I) • ((a / s) • C)
  H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧ H * H = a ^ 2 • (1 : OMA.S_mo_409175.M) ∧
    0 ≤ a ∧ a < Real.pi / 2 ∧ (s = 0 → H = 0)

def H3 : Prop :=
  (∃ (X Y : ℕ → OMA.S_mo_409175.M) (W : OMA.S_mo_409175.M), W ≠ 1 ∧
    (∀ n, (X n).PosDef ∧ (Y n).PosDef ∧ OMA.S_mo_409175.IsPolarFactor W (X n * Y n)) ∧
    Tendsto (fun n => OMA.S_mo_409175.matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
    Tendsto (fun n => OMA.S_mo_409175.normalComm (X n * Y n)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun _ : ℕ => W) atTop (𝓝 1) ∧
    (∃ H₀ : OMA.S_mo_409175.M, H₀.IsHermitian ∧ NormedSpace.exp (Complex.I • H₀) = W) ∧
    ∀ H : ℕ → OMA.S_mo_409175.M, (∀ n, NormedSpace.exp (Complex.I • H n) = W) →
      ¬ Tendsto H atTop (𝓝 0)) ∧
  (∃ X Y : ℕ → OMA.S_mo_409175.M, (∀ n, (X n).PosDef ∧ (Y n).PosDef) ∧
    Tendsto (fun n => OMA.S_mo_409175.matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => OMA.S_mo_409175.normalComm (X n * Y n)) atTop (𝓝 0))

def H4 : Prop := OMA.S_mo_409175.ThreeDimensionalFailure

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_409175.main := by
  intro hp hlog hc h3
  refine ⟨hc.1, hc.2, ?_, h3⟩
  intro X Y hX hY
  rcases hp X Y hX hY with ⟨ht, hs, hpw, hz1⟩
  rcases hlog X Y hX hY with ⟨hherm, hexp, hsq, ha0, halt, hz2⟩
  exact ⟨ht, hs, hpw, hherm, hexp, hsq, ha0, halt, by
    intro hsz
    rcases hz1 hsz with ⟨hc0, hw0⟩
    exact ⟨hc0, hw0, hz2 hsz⟩⟩

end OMA.R_mo_409175_R1
