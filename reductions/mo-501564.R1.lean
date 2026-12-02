import OMAStatements.S_mo_501564

/-!
Reduction of Prunescu's open question A (Sun's two-unknown problem).

H1 is the classical three-unknown case: nonnegativity of an integer is
Diophantine with three existential variables (for instance via Legendre's
three-square theorem applied to 8n+3). This part is known.

H2 isolates the genuinely open step: any Diophantine set with finitely many
existential integer variables admits an equivalent representation using only
two existential variables. The target is H1 with k=3 compressed to k=2; the
compression is exactly Sun's open question and is not known even to be
decidable in general.

The split is not a conjunction: H1 is a known number-theoretic existence
statement and H2 is the open variable-reduction phenomenon, and main applies
H2 to the witness of H1.
-/
namespace OMA.R_mo_501564_R1

def H1 : Prop :=
  ∃ f : MvPolynomial (Fin 4) ℤ, ∀ n : ℤ,
    0 ≤ n ↔ ∃ x y z : ℤ, MvPolynomial.eval ![x, y, z, n] f = 0

def H2 : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin (k + 1)) ℤ),
    ∃ g : MvPolynomial (Fin 3) ℤ, ∀ n : ℤ,
      (∃ x : Fin k → ℤ, MvPolynomial.eval (Fin.snoc x n) f = 0) ↔
      ∃ x y : ℤ, MvPolynomial.eval ![x, y, n] g = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_501564.main := by
  rintro ⟨f, hf⟩ h2
  obtain ⟨g, hg⟩ := h2 3 f
  refine ⟨g, ?_⟩
  intro n
  have hconv :
      (∃ x : Fin 3 → ℤ, MvPolynomial.eval (Fin.snoc x n) f = 0) ↔
        ∃ x y z : ℤ, MvPolynomial.eval ![x, y, z, n] f = 0 := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x 0, x 1, x 2, ?_⟩
      have heq : Fin.snoc x n = ![x 0, x 1, x 2, n] := by
        ext i
        fin_cases i <;> simp [Fin.snoc] <;> congr <;> omega
      rw [← heq]
      exact hx
    · rintro ⟨x, y, z, hxyz⟩
      refine ⟨![x, y, z], ?_⟩
      have heq : Fin.snoc ![x, y, z] n = ![x, y, z, n] := by
        ext i
        fin_cases i <;> simp [Fin.snoc] <;> congr <;> omega
      rw [heq]
      exact hxyz
  rw [← hg n, hconv]
  exact hf n

end OMA.R_mo_501564_R1
