module

public import SurfaceEnergies.Frozen.HarmonicReplacementEnergyIdentity
public import SurfaceEnergies.Analysis.EnergyBounds
import SurfaceEnergies.Analysis.BarrierCost
import SurfaceEnergies.Analysis.ReplacementEnergy
import SurfaceEnergies.Analysis.ReplacementCompetitor
import SurfaceEnergies.Analysis.ReplacementMinimum
import ASU.Analysis.SobolevLinear
import ASU.Analysis.ZeroLinear

/-! # Comparing a minimizer with the sum of its replacement and a barrier -/

open MeasureTheory Set Metric
namespace SurfaceEnergies

variable {n : ℕ+} {R p : ℝ} {σ : ℝ → ℝ} {Ω : Set (Point n)}
  {u h : H1 (ball (0 : Point n) R)} {ψ : Point n → ℝ} {G : Point n → Point n}

/-- Orthogonality holds for the competitor as well. Its harmonic replacement
is the original h since the added barrier has zero trace. -/
private theorem barrier_competitor (hu : is_replacement u h)
    (hw : ASU.wp_zero 2 (ball 0 R) ψ G) :
    let B := ball (0 : Point n) R
    ∃ v : H1 B, zero_trace B (fun x => v.val.1 x - u.val.1 x) ∧
      (∀ᵐ x ∂volume.restrict B, v.val.1 x = h.val.1 x + ψ x) ∧
      (∫ x in B, ‖v.val.2 x‖ ^ 2) - (∫ x in B, ‖h.val.2 x‖ ^ 2) =
        ∫ x in B, ‖G x‖ ^ 2 := by
  intro B
  obtain ⟨v, hv, hd⟩ := exists_h1_of_wp (h.wp.add hw.1)
  have ht := (zero_trace_iff_wp_zero hw.1).mpr hw
  have hneg := (hw.sub hw).sub hw
  rw [sub_self, sub_self, zero_sub, zero_sub] at hneg
  have hrv : is_replacement v h := by
    refine ⟨hu.1, ((zero_trace_iff_wp_zero hneg.1).mpr hneg).congr ?_⟩
    filter_upwards [hv] with x hx
    rw [← hx, Pi.neg_apply]
    ring
  refine ⟨v, (hu.2.add ht).congr ?_, hv.symm, ?_⟩
  · filter_upwards [hv] with x hx
    rw [← hx, sub_add_eq_add_sub]
  · have he := hrv.energy_identity measure_ball_lt_top.ne
    rw [integral_sub (Lp.memLp v.val.2).norm.integrable_sq
      (Lp.memLp h.val.2).norm.integrable_sq] at he
    refine he.symm.trans (integral_congr_ae ?_)
    filter_upwards [hd] with x hx
    rw [← hx, add_sub_cancel_left]

/-- The competitor's potential is bounded by the potential of the barrier.
The majorant is sampled only at positive arguments of the potential. -/
public theorem local_minimizer.replacement_error (hσ : admissible_at σ p)
    (hR : 0 < R) (hU : ASU.interior_region (ball (0 : Point n) R) Ω)
    {f : Point n → ℝ} {H : Point n → Point n} (hm : local_minimizer σ Ω f H)
    (hf : f =ᵐ[volume.restrict (ball 0 R)] u.val.1)
    (hg : H =ᵐ[volume.restrict (ball 0 R)] u.val.2)
    (hu : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) R), 0 ≤ u.val.1 x)
    (hw : ASU.wp_zero 2 (ball 0 R) ψ G) (hψ : ∀ x ∈ ball (0 : Point n) R, 0 < ψ x)
    (hi : IntegrableOn (fun x => σ (ψ x)) (ball (0 : Point n) R)) :
    let B := ball (0 : Point n) R
    let v := harmonicReplacement 0 R hR u
    (∫ x in B, ‖u.val.2 x - v.val.2 x‖ ^ 2) ≤
      2 * (∫ x in B, σ (ψ x)) + (∫ x in B, ‖G x‖ ^ 2) := by
  intro B v
  have hr : is_replacement u v :=
    (is_replacement_iff_eq_harmonicReplacement n 0 R hR u v).mpr rfl
  obtain ⟨w, ht, he, hd⟩ := barrier_competitor hr hw
  obtain ⟨J, hJ, cmp⟩ := hm.compare_h1 hU u hf hg
  obtain ⟨K, hK, hle⟩ := cmp w ht
  have hv := harmonicReplacement_nonneg hR hu
  have hmajor : ∀ᵐ x ∂volume.restrict B, σ (w.val.1 x) ≤ σ (ψ x) := by
    filter_upwards [he, hv, ae_restrict_mem measurableSet_ball] with x hx hx₀ hxB
    have hs : ψ x ≤ w.val.1 x := hx.symm ▸ le_add_of_nonneg_left hx₀
    exact hσ.2.2.2.1 (hψ x hxB) ((hψ x hxB).trans_le hs) hs
  have hcomp := EReal.coe_le_coe_iff.mp ((hJ.dirichlet_le hσ).trans
    (hle.trans (hK.le_of_majorant hσ hi (fun _ => hσ.2.2.1 _) hmajor)))
  have hu' := harmonicReplacement_energy_identity n R hR u
  change (∫ x in B, ‖u.val.2 x - v.val.2 x‖ ^ 2) =
    (∫ x in B, (‖u.val.2 x‖ ^ 2 - ‖v.val.2 x‖ ^ 2)) at hu'
  rw [integral_sub (Lp.memLp u.val.2).norm.integrable_sq
    (Lp.memLp v.val.2).norm.integrable_sq] at hu'
  rw [hu']
  linarith only [hcomp, hd]

end SurfaceEnergies
