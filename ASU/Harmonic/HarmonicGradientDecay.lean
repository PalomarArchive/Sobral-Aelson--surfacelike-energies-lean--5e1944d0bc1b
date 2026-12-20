/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Definitions.OpenBall
import ASU.Harmonic.NaturalReplacementGradientDecay

/-! Mean-square decay at the harmonic endpoint of the directional estimate. -/

public noncomputable section
open MeasureTheory Set STU
namespace ASU.Harmonic

/-- A weakly harmonic function on a ball admits a constant approximation
to its gradient on each smaller concentric ball, with quadratic decay. -/
theorem exists_harmonic_gradient_decay {n : ℕ} (hn : 1 ≤ n) :
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
    ∀ (h : E n → ℝ) (k : E n → E n),
    has_weak_gradient_on h k (openBall (0 : E n) R) →
    MemLp h 2 (volume.restrict (openBall (0 : E n) R)) →
    MemLp k 2 (volume.restrict (openBall (0 : E n) R)) →
    (∀ ψ : E n → ℝ, is_test_function_on ψ (openBall (0 : E n) R) →
      (∫ x in openBall (0 : E n) R, inner ℝ (k x) (gradient ψ x)) = 0) →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 12 →
      let I := (volume.real (openBall (0 : E n) R : Set (E n)))⁻¹ *
        ∫ x in openBall (0 : E n) R, ‖k x‖ ^ 2
      ∃ b : E n, ‖b‖ ^ 2 ≤ C * I ∧
        (volume.real (openBall (0 : E n) (θ * R) : Set (E n)))⁻¹ *
          (∫ x in openBall (0 : E n) (θ * R), ‖k x - b‖ ^ 2) ≤ C * θ ^ 2 * I := by
  obtain ⟨C, hC, hdec⟩ := exists_natural_replacement_gradient_decay hn (p := 2) le_rfl
  let i : Fin n := ⟨0, by omega⟩
  let a : E n := EuclideanSpace.single i 1
  have ha : a ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [a]
  refine ⟨C, hC, ?_⟩
  intro R hR h k hw hh hk hsol
  apply hdec R hR a ha h k hw hh hk
  simpa only [naturalEnergyCoefficient, sub_self, zero_smul, add_zero] using hsol

end ASU.Harmonic
