import OMAStatements.S_mo_242355

/-!
Reduction of the convolution-density statement.

The two general lower bounds are not treated as unrelated facts. The split
isolates the exact second-convolution computation and a clean scaling of that
value to higher even orders; main then supplies the elementary measure bound
vol(A) <= vol([-1,1]) = 2 and derives the whole family of bounds:

* H1: g_2(0) = |A|^{-1} for a symmetric measurable A inside [-1,1] of positive measure.
* H2: scaling inequality g_{2k}(0) >= k^{-1} g_2(0) for every k >= 1.
* H3: the explicit symmetric set of measure 1/4 with g_1(0) = g_3(0) = 0.

From H1 and vol(A) <= 2 one gets g_2(0) >= 1/2, and H2 then gives
g_{2k}(0) >= 1/(2k). The derivation of the uniform bound is done here, not
assumed.
-/

namespace OMA.R_mo_242355_R1

open MeasureTheory
open OMA.S_mo_242355

def H1 : Prop := ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Icc (-1 : ℝ) 1 →
    (∀ x, x ∈ A → -x ∈ A) → 0 < (volume A).toReal →
    density A 2 0 = (volume A).toReal⁻¹

def H2 : Prop := ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Icc (-1 : ℝ) 1 →
    (∀ x, x ∈ A → -x ∈ A) → 0 < (volume A).toReal →
    ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / (k : ℝ) * density A 2 0 ≤ density A (2 * k) 0

def H3 : Prop := ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
    (∀ x, x ∈ A → -x ∈ A) ∧ (volume A).toReal = 1 / 4 ∧
    density A 1 0 = 0 ∧ density A 3 0 = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_242355.main := by
  intro h1 h2 h3
  constructor
  · intro A hAmeas hAsub hAsym hApos
    constructor
    · exact h1 A hAmeas hAsub hAsym hApos
    · intro k hk
      have hvol : (volume A).toReal ≤ 2 := by
        have hlea : volume A ≤ volume (Set.Icc (-1 : ℝ) 1) := measure_mono hAsub
        rw [Real.volume_Icc] at hlea
        norm_num at hlea ⊢
        exact ENNReal.toReal_mono (by simp) hlea
      have hinv : (1 : ℝ) / 2 ≤ (volume A).toReal⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le hApos hvol
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
      have hscaled := h2 A hAmeas hAsub hAsym hApos k hk
      calc
        (1 : ℝ) / (2 * k) = (1 / (k : ℝ)) * (1 / 2) := by
          field_simp
        _ ≤ (1 / (k : ℝ)) * (volume A).toReal⁻¹ := by
          gcongr
        _ = (1 / (k : ℝ)) * density A 2 0 := by
          rw [h1 A hAmeas hAsub hAsym hApos]
        _ ≤ density A (2 * k) 0 := hscaled
  · exact h3

end OMA.R_mo_242355_R1
