import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1 of Yang–Mills existence and mass gap
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a chain of dependent existentials. We split it at its three
-- mathematically distinct production stages:
--   H1 = existence of a regular Wilson-family continuum limit (constructive
--        existence / compactness, a known deep input);
--   H2 = extraction of a strictly monotone refinement scale and a hierarchy
--        carrying the curvature and stress-tensor field content;
--   H3 = the spectral mass gap itself (the Clay-hard open core).
-- H2 consumes the object produced by H1 and H3 consumes the hierarchy produced
-- by H2, so this is a genuine dependency split, not a conjunction split.

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- Existence of a regular Wilson lattice continuum limit for a compact simple
gauge group (constructive existence, independent of the mass gap). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C

/-- Extraction of a refinement scale and a hierarchy with the required
curvature field content and translation stress tensor, given a regular family. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g), WilsonRegularity C →
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- The spectral mass gap for a hierarchy with the above structure: a nonzero
gap and a finite positive-energy cutoff in the joint energy-momentum spectrum.
This is the open Clay-hard core. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g)
    (order : ℕ → ℕ) (T : Hierarchy C),
    StrictMono order → T.Properties order → HasCurvatureFieldContent T →
      HasTranslationStressTensor T → PositiveFiniteMassGap T.theory

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro hH1 hH2 hH3
  intro g hg
  obtain ⟨C, hC⟩ := hH1 g hg
  obtain ⟨order, hord, T, hTprop, hcurv, hstress⟩ := hH2 g C hC
  exact ⟨C, hC, order, hord, T, hTprop, hcurv, hstress,
    hH3 g C order T hord hTprop hcurv hstress⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1
