import OMAStatements.S_mo_227394

-- Reduction mo-227394.R1 of Uniqueness of the reduced free product of unital completely positive maps
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The counterexample is split into its two independent ingredients:
--   H1 supplies the ambient reduced free product: a concrete C*-algebra with two
--     closed free subalgebras generating it and a faithful state.
--   H2 is the operator-algebraic step: for EVERY such configuration one can find
--     two distinct state-preserving UCP maps that agree on the two free factors.
-- Neither hypothesis mentions the other; H1 alone gives no pair of maps, H2 alone
-- gives no configuration to apply it to.

namespace OMA.R_mo_227394_R1

/-- Existence of a reduced free product configuration: a concrete unital C*-algebra
    with two closed free subalgebras that topologically generate it, equipped with a
    faithful state. This is the GNS/reduced-free-product input of the question. -/
def H1 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (A₁ A₂ : StarSubalgebra ℂ A)
    (ψ : A →L[ℂ] ℂ),
    IsClosed (A : Set (H →L[ℂ] H)) ∧
    IsClosed (A₁ : Set A) ∧
    IsClosed (A₂ : Set A) ∧
    OMA.S_mo_227394.IsFaithfulState ψ ∧
    OMA.S_mo_227394.AreFree A₁ A₂ ψ ∧
    (A₁ ⊔ A₂).topologicalClosure = ⊤

/-- Non-uniqueness of the extension: over any reduced free product configuration,
    two different state-preserving UCP self-maps of A can agree on both free factors.
    This is the genuinely operator-algebraic content (extendibility without uniqueness). -/
def H2 : Prop :=
  ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (A₁ A₂ : StarSubalgebra ℂ A)
    (ψ : A →L[ℂ] ℂ),
    IsClosed (A : Set (H →L[ℂ] H)) →
    IsClosed (A₁ : Set A) →
    IsClosed (A₂ : Set A) →
    OMA.S_mo_227394.IsFaithfulState ψ →
    OMA.S_mo_227394.AreFree A₁ A₂ ψ →
    (A₁ ⊔ A₂).topologicalClosure = ⊤ →
      ∃ (θ φ : A →L[ℂ] A),
        OMA.S_mo_227394.IsUCP θ ∧
        OMA.S_mo_227394.IsUCP φ ∧
        (∀ x ∈ A₁, θ x ∈ A₁ ∧ φ x = θ x) ∧
        (∀ x ∈ A₂, θ x ∈ A₂ ∧ φ x = θ x) ∧
        (∀ a : A, ψ (θ a) = ψ a) ∧
        (∀ a : A, ψ (φ a) = ψ a) ∧
        θ ≠ φ

theorem main : H1 → H2 → type_of% @OMA.S_mo_227394.main := by
  intro h1 h2
  rcases h1 with ⟨H, hNA, hIP, hCS, A, A₁, A₂, ψ, hcA, hc1, hc2, hf, hfr, hgen⟩
  rcases h2 H hNA hIP hCS A A₁ A₂ ψ hcA hc1 hc2 hf hfr hgen with
    ⟨θ, φ, hθ, hφ, hθ₁, hθ₂, hψθ, hψφ, hne⟩
  exact ⟨H, hNA, hIP, hCS, A, A₁, A₂, ψ, θ, φ,
    hcA, hc1, hc2, hf, hfr, hgen, hθ, hφ, hθ₁, hθ₂, hψθ, hψφ, hne⟩

end OMA.R_mo_227394_R1
