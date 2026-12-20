module

public import SurfaceEnergies.Analysis.Sobolev
public import ASU.Frozen.Replacement
import ASU.Analysis.WeakTestExtension

/-! # Orthogonality and Dirichlet energy of harmonic replacements -/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {U : Set (Point n)}

/-- The weak harmonic equation is the unshifted replacement equation at exponent two. -/
theorem is_replacement_iff_asu (ψ h : H1 U) :
    is_replacement ψ h ↔ ASU.replacement 2 0 U ψ.val.1 ψ.val.2 h.val.1 h.val.2 := by
  rw [is_replacement_iff_wp_zero]
  constructor
  · rintro ⟨heq, hz⟩
    refine ⟨h.wp, hz, fun φ hφ => ?_⟩
    simpa only [add_zero, sub_self, Real.rpow_zero, one_mul] using heq φ hφ
  · intro hr
    refine ⟨fun φ hφ => ?_, hr.2.1⟩
    simpa only [add_zero, sub_self, Real.rpow_zero, one_mul] using hr.2.2 φ hφ

/-- Testing by the zero-trace difference h − ψ removes the cross term in the energy. -/
theorem is_replacement.energy_identity {ψ h : H1 U} (hr : is_replacement ψ h)
    (hμ : volume U ≠ ⊤) :
    (∫ x in U, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
      ∫ x in U, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) := by
  have ha := (is_replacement_iff_asu ψ h).mp hr
  have ht := ha.test_zero hμ ha.2.1
  simp only [add_zero, sub_self, Real.rpow_zero, one_mul, Pi.sub_apply] at ht
  have hd : Integrable (fun x => ‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) (volume.restrict U) :=
    (Lp.memLp ψ.val.2).norm.integrable_sq.sub (Lp.memLp h.val.2).norm.integrable_sq
  have he (x : Point n) :
      ‖ψ.val.2 x - h.val.2 x‖ ^ 2 = (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) +
        2 * ⟪h.val.2 x, h.val.2 x - ψ.val.2 x⟫ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (h.val.2 x)]
    ring
  simp_rw [he]
  rw [integral_add hd (ht.1.const_mul 2), integral_const_mul, ht.2, mul_zero, add_zero]

end SurfaceEnergies
end
end
