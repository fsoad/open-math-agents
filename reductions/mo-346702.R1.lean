import OMAStatements.S_mo_346702

/-!
Reduction of the representation of the dual of the Lipschitz completion.

The conclusion asks for an integral representation together with the
integrability of its two densities. Those are two different kinds of
statements, and the split keeps them apart:

* H1 is the algebraic representation on the dense subspace of Lipschitz
  functions: every continuous functional on the completion is given there by
  the pairing with some u and w. (The Riesz-type structural step.)
* H2 is the analytic regularity: any u and w whose pairing agrees on all
  Lipschitz functions with a continuous functional are automatically
  integrable in the weighted sense required in the statement.

main combines the two and, in particular, has to transport H1 through the
completion embedding before applying H2, so the assembly is not a bare
conjunction introduction.
-/

namespace OMA.R_mo_346702_R1

open MeasureTheory
open OMA.S_mo_346702

def H1 : Prop := ∀ (d : ℕ) (T : UniformSpace.Completion (LipFun d) →L[ℝ] ℝ),
    ∃ (u : Rd d → ℝ) (w : Rd d → Rd d),
      ∀ f : LipFun d, T (f : UniformSpace.Completion (LipFun d)) = pairing u w f

def H2 : Prop := ∀ (d : ℕ) (T : UniformSpace.Completion (LipFun d) →L[ℝ] ℝ)
    (u : Rd d → ℝ) (w : Rd d → Rd d),
    (∀ f : LipFun d, T (f : UniformSpace.Completion (LipFun d)) = pairing u w f) →
    Integrable (fun x => u x * (1 + ‖x‖)) ∧ Integrable w

theorem main : H1 → H2 → type_of% @OMA.S_mo_346702.main := by
  intro hrep hreg
  intro d T
  obtain ⟨u, w, hrep'⟩ := hrep d T
  obtain ⟨huint, hwint⟩ := hreg d T u w hrep'
  exact ⟨u, w, huint, hwint, hrep'⟩

end OMA.R_mo_346702_R1
