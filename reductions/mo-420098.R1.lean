import OMAStatements.S_mo_420098

/-!
Reduction of the minimal-generators question for the kernel after extension
of scalars from Z[x] to Q[x].

H1 is the known inequality: the minimal number of generators of the kernel
cannot increase under flat base change, since Q[x] is the localization of
Z[x] at the nonzero integers and the kernel commutes with localization.

H2 is the hard, open inequality in the other direction: a minimal rational
generating set can be cleared of denominators and lifted to the integral
kernel without using more generators, under the stated minimality of the
columns of A. This is the genuine content of the question.

main combines the two inequalities by antisymmetry. The split separates a
standard homological-algebra lemma from the open kernel-lifting phenomenon,
rather than merely dividing the statement into pieces.
-/
namespace OMA.R_mo_420098_R1

def H1 : Prop :=
  ∀ (n k l : ℕ) (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)),
    let R := MvPolynomial (Fin n) ℤ
    let R' := MvPolynomial (Fin n) ℚ
    let A' : Matrix (Fin k) (Fin l) R' := A.map (MvPolynomial.map (Int.castRingHom ℚ))
    let φ : (Fin l → R) →ₗ[R] (Fin k → R) := Matrix.mulVecLin A
    let φ' : (Fin l → R') →ₗ[R'] (Fin k → R') := Matrix.mulVecLin A'
    (∀ (m : ℕ) (g : Fin m → ↥(LinearMap.range φ')),
      Submodule.span R' (Set.range g) = ⊤ → l ≤ m) →
    sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ'), Submodule.span R' (Set.range g) = ⊤ } ≤
      sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ), Submodule.span R (Set.range g) = ⊤ }

def H2 : Prop :=
  ∀ (n k l : ℕ) (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)),
    let R := MvPolynomial (Fin n) ℤ
    let R' := MvPolynomial (Fin n) ℚ
    let A' : Matrix (Fin k) (Fin l) R' := A.map (MvPolynomial.map (Int.castRingHom ℚ))
    let φ : (Fin l → R) →ₗ[R] (Fin k → R) := Matrix.mulVecLin A
    let φ' : (Fin l → R') →ₗ[R'] (Fin k → R') := Matrix.mulVecLin A'
    (∀ (m : ℕ) (g : Fin m → ↥(LinearMap.range φ')),
      Submodule.span R' (Set.range g) = ⊤ → l ≤ m) →
    sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ), Submodule.span R (Set.range g) = ⊤ } ≤
      sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ'), Submodule.span R' (Set.range g) = ⊤ }

theorem main : H1 → H2 → type_of% @OMA.S_mo_420098.main := by
  rintro hFlat hLift n k l A _ _ _ _ _ hmin
  exact le_antisymm (hLift n k l A hmin) (hFlat n k l A hmin)

end OMA.R_mo_420098_R1
