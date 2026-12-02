import OMAReductions.R_oeis_a075248_R1

-- Reduction oeis-a075248.R1.H2.R2 of step oeis-a075248.R1.H2
-- Credit: @fsoad
--
-- Novelty: the target asks for a 5/n Egyptian-fraction representation. Because the equation is
-- homogeneous, any solution for n scales to a solution for k*n with all three denominators
-- multiplied by k.  H1 only asks for such a DIVISIBLE representation of a multiple k*n (strictly
-- weaker than the target).  H2 is the elementary scaling-descent lemma that cancels k.  Together
-- they give the target, so the Diophantine difficulty is isolated in H1.

namespace OMA.R_oeis_a075248_R1_H2_R2

/-- Scaled core: for every n > 300 there is a positive k such that k*n has a representation whose
three denominators are all divisible by k. -/
def H1 : Prop := ∀ n : ℕ, 300 < n →
  ∃ k x y z : ℕ, 0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    5 * (k * x) * (k * y) * (k * z) =
      (k * n) * ((k * x) * (k * y) + (k * y) * (k * z) + (k * z) * (k * x))

/-- Scaling descent: cancel a common positive factor k from a representation of k*n. -/
def H2 : Prop := ∀ n k x y z : ℕ, 0 < k → 0 < x → 0 < y → 0 < z →
  5 * (k * x) * (k * y) * (k * z) =
      (k * n) * ((k * x) * (k * y) + (k * y) * (k * z) + (k * z) * (k * x)) →
  5 * x * y * z = n * (x * y + y * z + z * x)

theorem main : H1 → H2 → OMA.R_oeis_a075248_R1.H2 := by
  intro h1 h2
  intro n hn
  obtain ⟨k, x, y, z, hk, hx, hy, hz, heq⟩ := h1 n hn
  exact ⟨x, y, z, hx, hy, hz, h2 n k x y z hk hx hy hz heq⟩

end OMA.R_oeis_a075248_R1_H2_R2
