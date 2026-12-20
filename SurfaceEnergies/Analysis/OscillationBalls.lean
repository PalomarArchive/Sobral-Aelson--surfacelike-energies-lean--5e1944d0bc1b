module

public import SurfaceEnergies.Supporting.ExtendedOscillationSpec
import ASU.Analysis.ScaleMeasure

/-! # Oscillation on nested and translated open balls

The infimum over constants commutes with translation. Comparison on nested
balls needs no integrability, including when the outer oscillation is infinite.
-/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {r R : ℝ}

/-- Enlarging the ball can only increase the best constant error. -/
public theorem extended_oscillation_mono (G : Point n → Point n) (x : Point n)
    (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) :
    extended_oscillation G x ⟨r, hr⟩ ≤ extended_oscillation G x ⟨R, hR⟩ := by
  have hm := Measure.restrict_mono_set volume (ball_subset_ball (x := x) hle)
  exact iInf_mono fun a => pow_le_pow_left₀ bot_le
    (eLpNorm_mono_measure (fun y => G y - a) hm) 2

/-- The zero competitor bounds the oscillation by the local gradient energy. -/
public theorem extended_oscillation_le (G : Point n → Point n) (x : Point n) (hr : 0 < r) :
    extended_oscillation G x ⟨r, hr⟩ ≤ eLpNorm G 2 (volume.restrict (ball x r)) ^ 2 := by
  unfold extended_oscillation
  exact iInf_le_of_le 0 (by simp)

/-- Translation of a field and its ball preserves the extended oscillation. -/
public theorem extended_oscillation_translate (G : Point n → Point n) (x : Point n)
    (hr : 0 < r) :
    extended_oscillation (fun y => G (x + y)) 0 ⟨r, hr⟩ =
      extended_oscillation G x ⟨r, hr⟩ := by
  have hball : Set.image (fun y => x + y) (ball 0 r) = ball x r := by
    simp
  unfold extended_oscillation
  refine iInf_congr fun a => ?_
  have he := ASU.eLpNorm_image_scale zero_lt_one x (ball 0 r) (fun y => G y - a) 2
  simp only [one_smul, one_pow, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, hball] at he
  exact congrArg (fun t : ℝ≥0∞ => t ^ 2) he.symm

/-- The finite formula is used only after proving square integrability on the ball. -/
public theorem extended_oscillation_eq {G : Point n → Point n} {x : Point n} (hr : 0 < r)
    (hG : MemLp G 2 (volume.restrict (ball x r))) :
    extended_oscillation G x ⟨r, hr⟩ =
      ENNReal.ofReal (∫ y in ball x r,
        ‖G y - (volume.real (ball x r))⁻¹ • (∫ z in ball x r, G z)‖ ^ 2) :=
  ((extended_oscillation_spec n x r hr G).1 hG).2.2

end SurfaceEnergies
