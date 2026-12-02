import OMAStatements.S_arxiv_2210_06768

/-!
Reduction of the irrationality problem for the Euler–Gompertz constant.

H1 is the analytic core: the constant admits infinitely many rational
approximations p/q with |δ - p/q| < 1/q^2 and unbounded denominators, the
classical consequence of its continued fraction expansion (the one obtained
from rational approximations to e^x E_1(x)).

H2 is the standard Diophantine-approximation criterion: a real number with
infinitely many such approximations is irrational. It is an elementary
contradiction with the lower bound |a/b - p/q| >= 1/(b|q|) for rationals.

The split isolates the genuine difficulty (the approximation quality of a
special-function value) from a completely general and separately provable
criterion, and main simply applies the criterion to the witness.
-/
namespace OMA.R_arxiv_2210_06768_R1

open OMA.S_arxiv_2210_06768

def H1 : Prop :=
  ∃ (p q : ℕ → ℤ), (∀ n, q n ≠ 0) ∧
    (∀ n, |eulerGompertz - (p n : ℝ) / (q n : ℝ)| < 1 / (q n : ℝ)^2) ∧
    (∀ N : ℕ, ∃ n, (N : ℤ) ≤ |q n|)

def H2 : Prop :=
  ∀ (x : ℝ) (p q : ℕ → ℤ), (∀ n, q n ≠ 0) →
    (∀ n, |x - (p n : ℝ) / (q n : ℝ)| < 1 / (q n : ℝ)^2) →
    (∀ N : ℕ, ∃ n, (N : ℤ) ≤ |q n|) →
    Irrational x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_06768.main := by
  rintro ⟨p, q, hq, happ, hunb⟩ hcrit
  exact hcrit eulerGompertz p q hq happ hunb

end OMA.R_arxiv_2210_06768_R1
