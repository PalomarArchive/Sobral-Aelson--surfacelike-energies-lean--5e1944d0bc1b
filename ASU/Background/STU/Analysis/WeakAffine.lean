/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E

/-! Local integrability against compactly supported factors. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace STU

/-- Local integrability suffices when the other factor has compact support in the domain. -/
theorem integrable_mul_of_locallyIntegrableOn_of_hasCompactSupport {n : ℕ}
    {u ψ : E n → ℝ} {Ω : Set (E n)} (hu : LocallyIntegrableOn u Ω)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Ω) :
    Integrable (fun x => u x * ψ x) := by
  have hK : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) :=
    (hu.integrableOn_compact_subset hsψ hcψ).mul_continuousOn hψ.continuousOn hcψ
  apply hK.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

end STU
