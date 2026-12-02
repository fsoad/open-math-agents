import OMAStatements.S_mo_343774

/-!
Reduction of the flat-connection/global-section problem (formulated as the
non-existence of a holomorphic function of two variables with an anti-period
and a period).

The novelty is a change of dimension plus an isolation of the two genuinely
different ingredients, instead of restating the negation:

* H1 is the one-variable Liouville step: an entire function whose square is
  invariant under both 1 and i has constant square. This is the hard analytic
  core (boundedness on a fundamental parallelogram + Liouville).
* H2 is a purely topological/algebraic step: a continuous function into the
  two-point fibre of the square map is constant.

In main the two-variable function is restricted to the line w = 0, the two
hypotheses force that restriction to be constant, and the anti-period forces
it to vanish -- contradicting the prescribed value 1. The dimensional
reduction and the contradiction are done here, not hidden in a hypothesis.
-/

namespace OMA.R_mo_343774_R1

def H1 : Prop := ∀ g : ℂ → ℂ, Differentiable ℂ g →
    (∀ z : ℂ, g (z + 1) = -g z) → (∀ z : ℂ, g (z + Complex.I) = g z) →
    ∃ c : ℂ, ∀ z : ℂ, g z ^ 2 = c

def H2 : Prop := ∀ (g : ℂ → ℂ) (c : ℂ), Continuous g →
    (∀ z : ℂ, g z ^ 2 = c) → ∀ z : ℂ, g z = g 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_343774.main := by
  intro h1 h2
  rintro ⟨f, hf, hper1, hperi, hf0⟩
  let g : ℂ → ℂ := fun z => f (z, 0)
  have hgdiff : Differentiable ℂ g := by
    dsimp [g]
    apply hf.comp
    fun_prop
  have hg1 : ∀ z : ℂ, g (z + 1) = -g z := by
    intro z
    dsimp [g]
    simpa using hper1 z 0
  have hgi : ∀ z : ℂ, g (z + Complex.I) = g z := by
    intro z
    dsimp [g]
    simpa using hperi z 0
  obtain ⟨c, hc⟩ := h1 g hgdiff hg1 hgi
  have hgconst : ∀ z : ℂ, g z = g 0 := h2 g c hgdiff.continuous hc
  have hval1 : g 1 = g 0 := hgconst 1
  have hanti1 : g 1 = -g 0 := by simpa using hg1 0
  have heq : g 0 = -g 0 := by
    calc
      g 0 = g 1 := hval1.symm
      _ = -g 0 := hanti1
  have hzero : g 0 = 0 := by
    have hs : g 0 + g 0 = 0 := by
      nth_rewrite 2 [heq]
      ring
    have hs' : (2 : ℂ) * g 0 = 0 := by simpa [two_mul] using hs
    exact (mul_eq_zero.mp hs').resolve_left (by norm_num)
  have : f (0, 0) = 0 := by simpa [g] using hzero
  rw [hf0] at this
  norm_num at this

end OMA.R_mo_343774_R1
