module

public import SurfaceEnergies.Analysis.Sobolev
import ASU.Analysis.WeakGradientUniqueness

/-! # Injectivity of the scalar projection on H¹ -/

open MeasureTheory
namespace SurfaceEnergies.Providers

/-- Weak gradients agree a.e. on the same open set, hence agree in L². -/
public theorem h1_ext (n : ℕ+) (U : Set (Point n)) (u v : H1 U)
    (h : u.val.1 = v.val.1) : u = v := by
  apply Subtype.ext
  refine Prod.ext h (Lp.ext ?_)
  exact u.wp.unique_ae v.wp (by rw [h])

end SurfaceEnergies.Providers
