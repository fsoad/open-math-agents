import OMAStatements.S_arxiv_1803_05008

/-!
Reduction of the inverse-source bandwidth bound.

The conclusion asks for two least natural numbers and an inequality between
them. Rather than restating that as hypotheses, the split isolates three
separate facts and leaves the order-theoretic assembly to main:

* H1: the set of decreasing-tail starts is nonempty (existence of a bandwidth).
* H2: the set of admissible upper bounds is nonempty (existence of an upper bound).
* H3: the analytic inclusion -- every admissible upper bound is itself a
  decreasing-tail start. This is the real content relating the Bessel-zero
  threshold to the monotonicity of the angular singular values.

main takes the minima of the two sets with Nat.sInf and derives
bandwidth <= upperBound purely from H3 and the defining property of the
minimum. Neither existence nor the comparison is put into a hypothesis.
-/

namespace OMA.R_arxiv_1803_05008_R1

open OMA.S_arxiv_1803_05008

def H1 : Prop := ∀ k sourceRadius measurementRadius : ℝ,
    0 < k → 0 < sourceRadius → sourceRadius ≤ measurementRadius →
    (decreasingTailStarts k sourceRadius measurementRadius).Nonempty

def H2 : Prop := ∀ k sourceRadius measurementRadius : ℝ,
    0 < k → 0 < sourceRadius → sourceRadius ≤ measurementRadius →
    {m : ℕ | k * sourceRadius ≤ firstPositiveYZero m}.Nonempty

def H3 : Prop := ∀ k sourceRadius measurementRadius : ℝ,
    0 < k → 0 < sourceRadius → sourceRadius ≤ measurementRadius →
    {m : ℕ | k * sourceRadius ≤ firstPositiveYZero m} ⊆
      decreasingTailStarts k sourceRadius measurementRadius

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1803_05008.main := by
  intro h1 h2 h3
  intro k s r hk hs hsr
  let A : Set ℕ := decreasingTailStarts k s r
  let B : Set ℕ := {m : ℕ | k * s ≤ firstPositiveYZero m}
  have hA : A.Nonempty := h1 k s r hk hs hsr
  have hB : B.Nonempty := h2 k s r hk hs hsr
  have hsub : B ⊆ A := h3 k s r hk hs hsr
  refine ⟨sInf A, sInf B, ?_, ?_, ?_⟩
  · exact ⟨Nat.sInf_mem hA, fun y hy => Nat.sInf_le hy⟩
  · exact ⟨Nat.sInf_mem hB, fun y hy => Nat.sInf_le hy⟩
  · have hmem : sInf B ∈ A := hsub (Nat.sInf_mem hB)
    exact Nat.sInf_le hmem

end OMA.R_arxiv_1803_05008_R1
