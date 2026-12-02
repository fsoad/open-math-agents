import OMAReductions.R_oeis_a228638_R1

-- Reduction oeis-a228638.R1.H2.R1 of step oeis-a228638.R1.H2
-- Credit: @fsoad
--
-- Novelty: the step only assumes the prime-distance convolution vanishes on half the indices
-- (those below the reversal). The convolution operator commutes with the reversal involution of
-- Fin n, so half-vanishing extends to all indices. H1 isolates that symmetry extension, H2 is
-- full-space injectivity on reversal-odd vectors; main supplies the elementary antisymmetry.

namespace OMA.R_oeis_a228638_R1_H2_R1

/-- Half-to-full extension: for a reversal-odd vector w, if the prime-distance convolution
vanishes on every i with i < i.rev, then it vanishes on every i : Fin n. -/
def H1 : Prop := ∀ n : ℕ, 3 < n →
  ∀ w : Fin n → ℤ, (∀ j, w j.rev = -w j) →
  (∀ i : {j : Fin n // j < j.rev},
    (∑ j : Fin n, if (Int.natAbs ((i.1.val : ℤ) - j.val)).Prime then w j else 0) = 0) →
  ∀ i : Fin n,
    (∑ j : Fin n, if (Int.natAbs ((i.val : ℤ) - j.val)).Prime then w j else 0) = 0

/-- Full injectivity: a reversal-odd vector whose prime-distance convolution vanishes everywhere
is itself zero. -/
def H2 : Prop := ∀ n : ℕ, 3 < n →
  ∀ w : Fin n → ℤ, (∀ j, w j.rev = -w j) →
  (∀ i : Fin n,
    (∑ j : Fin n, if (Int.natAbs ((i.val : ℤ) - j.val)).Prime then w j else 0) = 0) →
  ∀ j : Fin n, w j = 0

theorem main : H1 → H2 → OMA.R_oeis_a228638_R1.H2 := by
  intro h1 h2
  intro n hn u
  let w : Fin n → ℤ := fun j =>
    if h : j < j.rev then u ⟨j, h⟩
    else if h' : j.rev < j then -u ⟨j.rev, by simpa using h'⟩ else 0
  change (∀ i : {j : Fin n // j < j.rev},
    (∑ j : Fin n, if (Int.natAbs ((i.1.val : ℤ) - j.val)).Prime then w j else 0) = 0) → u = 0
  intro hsum
  have hw_anti : ∀ j : Fin n, w j.rev = -w j := by
    intro j
    by_cases h : j < j.rev
    · have hnot : ¬ j.rev < j := not_lt_of_gt h
      have hwj : w j = u ⟨j, h⟩ := by simp [w, h]
      have hwjr : w j.rev = -u ⟨j, h⟩ := by
        unfold w
        have h1 : ¬ (j.rev < j.rev.rev) := by simpa [Fin.rev_rev] using hnot
        rw [dif_neg h1]
        have h2 : j.rev.rev < j.rev := by simpa [Fin.rev_rev] using h
        rw [dif_pos h2]
        have heqsub : (⟨j.rev.rev, by simpa [Fin.rev_rev] using h2⟩ : {k : Fin n // k < k.rev}) =
            ⟨j, h⟩ := by
          apply Subtype.ext
          exact Fin.rev_rev j
        rw [heqsub]
      rw [hwj, hwjr]
    · by_cases h' : j.rev < j
      · let hp : {k : Fin n // k < k.rev} := ⟨j.rev, by simpa [Fin.rev_rev] using h'⟩
        have hwj : w j = -u hp := by simp [w, h, h', hp]
        have h1 : j.rev < j.rev.rev := by simpa [Fin.rev_rev] using h'
        have hwjr : w j.rev = u hp := by
          unfold w
          rw [dif_pos h1]
        rw [hwj, hwjr]
        ring
      · have heq : j = j.rev := le_antisymm (not_lt.mp h') (not_lt.mp h)
        have hwj0 : w j = 0 := by simp [w, h, h']
        have hwjr0 : w j.rev = 0 := by rw [← heq]; exact hwj0
        rw [hwjr0, hwj0]
        simp
  have hfull := h1 n hn w hw_anti hsum
  have hw0 := h2 n hn w hw_anti hfull
  funext i
  have hi := hw0 i.1
  simpa [w, i.2] using hi

end OMA.R_oeis_a228638_R1_H2_R1
