module

public import ASU.Frozen.Wp
public import ASU.Background.STU.Definitions.HasWeakGradientOn
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # ASU. Passing from directional tests to coordinate tests -/

open MeasureTheory
namespace ASU

/-- The directional formulation of weak differentiation implies the coordinate
identities on every open set, including sets of infinite volume. -/
public theorem wp.to_stu {n : ℕ} {p : ℝ} {U : Set (E n)} {u : E n → ℝ} {G : E n → E n}
    (h : wp p U u G) : STU.has_weak_gradient_on u G ⟨U, h.2.1⟩ := by
  have hp : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans h.1)
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (h.2.2.1.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict (h.2.2.2.1.locallyIntegrable hp), ?_⟩
  intro φ hφ i
  simpa only [TopologicalSpace.Opens.coe_mk, EuclideanSpace.inner_single_right, one_mul, conj_trivial] using
    h.2.2.2.2 φ hφ (EuclideanSpace.single i 1)

end ASU
