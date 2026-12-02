import OMAStatements.S_mo_331710
import Mathlib

-- Reduction by a LOCAL-GLOBAL principle. H1 extracts a single exponent m
-- for which x^m - 1 is divisible to arbitrarily high order at every split
-- prime (the p-adic core). H2 is the global finiteness lemma: a nonzero
-- element of a number field cannot be divisible to arbitrarily high order
-- at infinitely many primes, so x^m - 1 = 0.
-- Credit: @fsoad

namespace OMA.R_mo_331710_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    (∀ p : ℕ, Nat.Prime p → OMA.S_mo_331710.SplitsCompletely K p → ∀ n : ℕ, 0 < n →
      ∃ a : integralClosure ℤ K, ∃ d : ℕ, ¬ p ∣ d ∧
        (d : K) * (x ^ (p ^ (n - 1)) - x ^ (p ^ n)) =
          (p : K) ^ (2 * n) * algebraMap (integralClosure ℤ K) K a) →
    ∃ m : ℕ, 0 < m ∧
      ∀ p : ℕ, Nat.Prime p → OMA.S_mo_331710.SplitsCompletely K p → ∀ n : ℕ, 0 < n →
        ∃ a : integralClosure ℤ K, ∃ d : ℕ, ¬ p ∣ d ∧
          (d : K) * (x ^ m - 1) =
            (p : K) ^ (2 * n) * algebraMap (integralClosure ℤ K) K a

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (m : ℕ),
    (∀ p : ℕ, Nat.Prime p → OMA.S_mo_331710.SplitsCompletely K p → ∀ n : ℕ, 0 < n →
      ∃ a : integralClosure ℤ K, ∃ d : ℕ, ¬ p ∣ d ∧
        (d : K) * (x ^ m - 1) =
          (p : K) ^ (2 * n) * algebraMap (integralClosure ℤ K) K a) →
    x ^ m = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_331710.main := by
  intro h1 h2 K _ _ x hx hcong
  rcases h1 K x hx hcong with ⟨m, hm, hmdiv⟩
  exact ⟨m, hm, h2 K x m hmdiv⟩

end OMA.R_mo_331710_R1
