/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace STU

def is_test_function_on {n : ℕ} (φ : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

end STU
end
