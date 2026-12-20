/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Use the test Poincaré bound directly in any dimension. -/

public import ASU.Frozen.Replacement
import ASU.Analysis.EulerVariation
import ASU.Analysis.ScaleTrace
import ASU.Analysis.SobolevLinear
import ASU.Analysis.WeakClosure
import ASU.Analysis.ZeroLinear
import ASU.Analysis.ZeroMinimizer

/-! # The zero-trace minimum solves the shifted Dirichlet equation -/

open MeasureTheory
open scoped ENNReal

namespace ASU

variable {n : ℕ} {U : Set (E n)} {p : ℝ} {u v : E n → ℝ} {G H : E n → E n}

public theorem test.to_wp_zero (h : test U u) (hp : 2 ≤ p) (ho : IsOpen U) :
    wp_zero p U u (gradient u) := by
  refine ⟨h.wp hp ho, fun ε hε => ⟨u, h, ?_, ?_⟩⟩ <;>
    simp only [sub_self, eLpNorm_zero, ENNReal.ofReal_pos.mpr hε]

public theorem wp_zero.add (hu : wp_zero p U u G) (hv : wp_zero p U v H) :
    wp_zero p U (u + v) (G + H) := by
  have hz := hu.sub hu
  rw [sub_self, sub_self] at hz
  simpa only [zero_sub, sub_neg_eq_add] using hu.sub (hz.sub hv)

/-- The direct method gives an actual pair for every constant shift. -/
public theorem replacement_exists_of_poincare {C : NNReal}
    (hC : ∀ φ : E n → ℝ, test U φ →
      eLpNorm φ (ENNReal.ofReal p) (volume.restrict U) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) (ENNReal.ofReal p) (volume.restrict U)) (q : E n) (hμ : volume U < ⊤)
    (hu : wp p U u G) : ∃ v H, replacement p q U u G v H := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ.ne
  have hF : MemLp (fun x => G x + q) (ENNReal.ofReal p) (volume.restrict U) :=
    hu.2.2.2.1.add (memLp_const q)
  obtain ⟨w, W, hw, hmin⟩ := exists_zero_minimizer_all_of_poincare hC hu.1 hu.2.1 hF
  have hv : wp p U (u + w) (G + W) := hu.add hw.1
  refine ⟨u + w, G + W, hv, ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using hw
  intro φ hφ
  have hH : MemLp (fun x => (G + W) x + q) (ENNReal.ofReal p) (volume.restrict U) :=
    hv.2.2.2.1.add (memLp_const q)
  apply euler_variation hu.1 hH hφ
  intro t
  have ht := (hφ.const_mul t).to_wp_zero hu.1 hu.2.1
  have hgrad : gradient (fun y => t * φ y) = t • gradient φ :=
    funext (hφ.gradient_const_mul t)
  rw [hgrad] at ht
  simpa only [Pi.add_apply, Pi.smul_apply, ← add_assoc, add_right_comm _ q] using
    hmin _ _ (hw.add ht)

end ASU
