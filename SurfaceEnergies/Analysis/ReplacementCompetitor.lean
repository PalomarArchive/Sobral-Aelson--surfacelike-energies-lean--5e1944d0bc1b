module

public import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
import SurfaceEnergies.Analysis.Energy
import ASU.Analysis.ZeroVariation
import ASU.Analysis.SobolevLinear

/-! # Adding a zero-trace barrier to the replacement -/

open MeasureTheory Metric
namespace SurfaceEnergies

variable {n : ℕ+} {U : Set (Point n)}

/-- The two a.e. identifications can be taken outside a single null set. -/
public theorem zero_trace.add {f g : Point n → ℝ} (hf : zero_trace U f) (hg : zero_trace U g) :
    zero_trace U (fun x => f x + g x) := by
  obtain ⟨u, hu, ha⟩ := hf
  obtain ⟨v, hv, hb⟩ := hg
  have h₁ := (zero_trace_iff_wp_zero u.wp).mp ⟨u, ae_eq_rfl, ha⟩
  have h₂ := (zero_trace_iff_wp_zero v.wp).mp ⟨v, ae_eq_rfl, hb⟩
  have hw := h₁.add h₂
  exact ((zero_trace_iff_wp_zero hw.1).mpr hw).congr (hu.symm.add hv.symm)

/-- Adding any scalar zero-trace barrier to the harmonic replacement
produces a Sobolev competitor with the original boundary data. -/
public theorem exists_replacement_competitor {z : Point n} {R : ℝ} (hR : 0 < R)
    {ψ : Point n → ℝ} (hψ : zero_trace (ball z R) ψ) (u : H1 (ball z R)) :
    ∃ h v : H1 (ball z R), (∀ k, is_replacement u k ↔ k = h) ∧
      (∀ᵐ x ∂volume.restrict (ball z R), v.val.1 x = h.val.1 x + ψ x) ∧
      zero_trace (ball z R) (fun x => v.val.1 x - u.val.1 x) := by
  let h := harmonicReplacement z R hR u
  have hu := is_replacement_iff_eq_harmonicReplacement n z R hR u
  have hh : is_replacement u h := (hu h).mpr rfl
  obtain ⟨w, hw, _⟩ := id hψ
  obtain ⟨v, hv, _⟩ := exists_h1_of_wp (h.wp.add w.wp)
  have he : ∀ᵐ x ∂volume.restrict (ball z R), v.val.1 x = h.val.1 x + ψ x := by
    filter_upwards [hv, hw] with x hvx hwx
    rw [← hvx, hwx]
  refine ⟨h, v, hu, he, ?_⟩
  apply (hh.2.add hψ).congr
  filter_upwards [he] with x hx
  rw [hx, sub_add_eq_add_sub]

end SurfaceEnergies
