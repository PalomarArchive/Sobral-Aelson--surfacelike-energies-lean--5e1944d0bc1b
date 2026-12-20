/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.E

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace STU

def locally_mem_lp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (p : ℝ) (f : E n → F) (Ω : Set (E n)) : Prop :=
  ∀ K : Set (E n), IsCompact K → K ⊆ Ω →
    MemLp f (ENNReal.ofReal p) (volume.restrict K)

end STU
end
