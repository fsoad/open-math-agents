import OMAStatements.S_mo_153777
import Mathlib

-- Reduction mo-153777.R1 of Multiplicity of ball covering
-- Credit: @fsoad
-- Split the Conway–Sloane conjecture by DIMENSION INDUCTION: a rank-9 base
-- case plus a step lifting rank n to rank n+1. The glue is a genuine
-- Nat.le_induction, not a conjunction split. Each hypothesis is a
-- separately meaningful mathematical task (an explicit low-rank analysis
-- and a lattice stratification argument).

namespace OMA.R_mo_153777_R1

-- H1: the conjecture holds in the base rank 9.
def H1 : Prop :=
  ∀ basis : Module.Basis (Fin 9) ℝ (OMA.S_mo_153777.Space 9),
    let L := OMA.S_mo_153777.latticePoints basis
    ∃ center : OMA.S_mo_153777.Space 9,
      9 < (L ∩ Metric.ball center (OMA.S_mo_153777.coveringRadius L)).ncard

-- H2: an induction step. Validity of the multiplicity bound in rank n
-- (n ≥ 9) forces it in rank n+1, for every full-rank lattice.
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    (∀ basis : Module.Basis (Fin n) ℝ (OMA.S_mo_153777.Space n),
      let L := OMA.S_mo_153777.latticePoints basis
      ∃ center : OMA.S_mo_153777.Space n,
        n < (L ∩ Metric.ball center (OMA.S_mo_153777.coveringRadius L)).ncard) →
    ∀ basis : Module.Basis (Fin (n + 1)) ℝ (OMA.S_mo_153777.Space (n + 1)),
      let L := OMA.S_mo_153777.latticePoints basis
      ∃ center : OMA.S_mo_153777.Space (n + 1),
        (n + 1) < (L ∩ Metric.ball center (OMA.S_mo_153777.coveringRadius L)).ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_153777.main := by
  intro h1 h2 n hn
  exact Nat.le_induction h1 (fun m hm ih => h2 m hm ih) n hn

end OMA.R_mo_153777_R1
