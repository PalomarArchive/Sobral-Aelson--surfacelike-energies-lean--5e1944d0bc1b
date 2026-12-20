module

public import SurfaceEnergies.Analysis.ExcessLevelTest
import ASU.Analysis.ZeroCutoff
import ASU.Analysis.SobolevLinear
import ASU.Analysis.SobolevLocality
import Mathlib.Tactic.Linarith

/-! # A weak test for subharmonicity of the excess

Subtract the positive parts at levels 1+δ and 1+2δ. Their difference
lies between 0 and δ. Its weak gradient is G on the intervening layer
and zero elsewhere, including the lower threshold.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {u φ : Point n → ℝ} {G : Point n → Point n}

/-- Scalar bound for the normalized difference of two positive parts. -/
public theorem excess_layer_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    let q := max (t - (1 + δ)) 0 - max (t - (1 + 2*δ)) 0
    0 ≤ q ∧ q ≤ δ ∧ (1 + 2*δ ≤ t → q = δ) := by
  intro q
  unfold q
  rcases le_total (1 + 2*δ) t with h | h
  · rw [max_eq_left (by linarith : 0 ≤ t - (1 + δ)), max_eq_left (sub_nonneg.mpr h)]
    exact ⟨by linarith, by linarith, by intros; ring⟩
  rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
  refine ⟨le_max_right _ _, max_le (by linarith) hδ.le, ?_⟩
  intro ht
  rw [max_eq_left (by linarith)]
  linarith

private theorem excess_layer_pairing
    {δ : ℝ} (hδ : 0 < δ) (hφ : ∀ x ∈ U, 0 ≤ φ x)
    {ψ : Point n → ℝ} (he : ∀ x ∈ U, 1 + δ < u x → ψ =ᶠ[𝓝 x] φ)
    (x : Point n) (hx : x ∈ U) :
    let q := max (u x - (1 + δ)) 0 - max (u x - (1 + 2*δ)) 0
    let Q := (if 1 + δ < u x then G x else 0) - (if 1 + 2*δ < u x then G x else 0)
    q * ⟪G x, gradient φ x⟫ ≤ ⟪G x, ψ x • Q + q • gradient ψ x⟫ := by
  intro q Q
  by_cases ht : 1 + δ < u x
  · have hv := he x hx ht
    rw [hv.gradient_eq, hv.eq_of_nhds, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    apply le_add_of_nonneg_left
    refine mul_nonneg (hφ x hx) ?_
    unfold Q
    rw [ite_eq_left ht]
    split
    · simp
    · rw [sub_zero]
      exact real_inner_self_nonneg
  · have ht' : ¬ 1 + 2 * δ < u x := by linarith
    have hz : q = 0 := by
      unfold q
      rw [max_eq_right (by linarith : u x - (1 + δ) ≤ 0),
        max_eq_right (by linarith : u x - (1 + 2 * δ) ≤ 0), sub_self]
    simp only [Q, hz, ite_eq_right ht, ite_eq_right ht', sub_self, smul_zero, zero_smul,
      add_zero, inner_zero_right, zero_mul, le_refl]

/-- The nonnegative energy on the thin layer bounds the signed flux. -/
public theorem local_minimizer.excess_layer_flux
    (h : local_minimizer logPotential Ω u G) (hc : ContinuousOn u Ω)
    (hU : ASU.interior_region U Ω) (ht : is_test U φ) (hp : ∀ x ∈ U, 0 ≤ φ x)
    (hi : IntegrableOn (fun x => ⟪G x, gradient φ x⟫) (U ∩ {x | 1 < u x}))
    {δ : ℝ} (hδ : 0 < δ) :
    let V := U ∩ {x | 1 < u x}
    let q := fun x => max (u x - (1 + δ)) 0 - max (u x - (1 + 2*δ)) 0
    IntegrableOn (fun x => q x * ⟪G x, gradient φ x⟫) V ∧
      (∫ x in V, q x * ⟪G x, gradient φ x⟫) ≤ 0 := by
  intro V q
  let Q := fun x => (if 1 + δ < u x then G x else 0) -
    (if 1 + 2*δ < u x then G x else 0)
  have ho : IsOpen V := (hc.mono hU.subset).isOpen_inter_preimage hU.1 isOpen_Ioi
  have hV : ASU.interior_region V Ω :=
    ⟨ho, hU.2.1.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
      (closure_mono inter_subset_left).trans hU.2.2⟩
  have hw : ASU.wp 2 V q Q :=
    ((wp_loc_positive_part h.1 (k := 1 + δ) (by positivity)).2.2 _ hV).sub
      ((wp_loc_positive_part h.1 (k := 1 + 2*δ) (by positivity)).2.2 _ hV)
  have hμ : volume V < ⊤ := (measure_mono subset_closure).trans_lt hV.2.1.measure_lt_top
  have hq : IntegrableOn (fun x => q x * ⟪G x, gradient φ x⟫) V := by
    refine (hi.norm.const_mul δ).mono'
      (hw.2.2.1.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    refine .of_forall fun x => ?_
    have hb : 0 ≤ q x ∧ q x ≤ δ :=
      ⟨(excess_layer_bounds hδ (u x)).1, (excess_layer_bounds hδ (u x)).2.1⟩
    rw [norm_mul, Real.norm_eq_abs (q x), abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
  obtain ⟨ψ, hψ, he⟩ := exists_superlevel_test h.1.2.1 hU hc ht hδ
  obtain ⟨hi', hz⟩ := h.above_one_test_zero hc hU (hw.mul_test_zero hμ hψ)
  refine ⟨hq, le_trans ?_ hz.le⟩
  exact setIntegral_mono_on hq hi' ho.measurableSet fun x hx =>
    excess_layer_pairing (G := G) hδ hp he x hx.1

end SurfaceEnergies
