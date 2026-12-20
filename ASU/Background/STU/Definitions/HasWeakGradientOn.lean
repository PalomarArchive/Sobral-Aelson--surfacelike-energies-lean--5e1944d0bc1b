/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Sets.Opens
public import ASU.Background.STU.Definitions.E
public import ASU.Background.STU.Definitions.IsTestFunctionOn

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace STU

def has_weak_gradient_on {n : ℕ} (u : E n → ℝ) (g : E n → E n)
    (Ω : TopologicalSpace.Opens (E n)) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ φ : E n → ℝ, is_test_function_on φ Ω → ∀ i : Fin n,
      (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, (g x) i * φ x)

end STU
end
