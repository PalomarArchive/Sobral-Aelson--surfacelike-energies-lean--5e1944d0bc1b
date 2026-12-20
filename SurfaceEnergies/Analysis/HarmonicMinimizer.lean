module

public import SurfaceEnergies.Analysis.Energy
public import SurfaceEnergies.Analysis.LogPhase
import SurfaceEnergies.Analysis.InteriorHolder
import ASU.Analysis.SobolevLocality
import ASU.Analysis.WeakTestExtension
import ASU.Analysis.ZeroLinear
import Mathlib.Tactic.Linarith

/-! # Harmonic functions as minimizers of the Dirichlet integral

This extends the affine argument of Examples.AffineBalls to arbitrary
weakly harmonic pairs. The zero-trace test uses the weak replacement
equation on each interior region separately.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {u : Point n → ℝ} {G : Point n → Point n}

private theorem zero_energy (u : Point n → ℝ) (hG : MemLp G 2 (volume.restrict U)) :
    has_energy (fun _ => 0) U u G (((∫ x in U, ‖G x‖ ^ 2 / 2) : ℝ) : EReal) := by
  have hi : IntegrableOn (fun x => ‖G x‖ ^ 2 / 2 + 0) U := by
    simp only [add_zero]
    exact hG.norm.integrable_sq.div_const (2 : ℝ)
  have hi₀ : ∃ J, has_energy (fun _ => 0) U u G J :=
    ⟨_, hi.aemeasurable, Or.inl hi.lintegral_lt_top.ne, rfl⟩
  obtain ⟨J, hJ⟩ := hi₀
  rw [hJ.eq_integral hi] at hJ
  simpa only [add_zero] using hJ

/-- Weak harmonicity implies local minimality for the identically zero potential. -/
public theorem local_minimizer_of_harmonic (h : ASU.wp_loc 2 Ω u G)
    (hh : ∀ φ, is_test Ω φ → (∫ x in Ω, ⟪G x, gradient φ x⟫) = 0) :
    local_minimizer (fun _ => 0) Ω u G := by
  refine ⟨h, ?_⟩
  intro W hW
  have hw := h.2.2 W hW
  have hG := hw.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  refine ⟨_, zero_energy u hG, ?_⟩
  intro v H hv hz
  have hH := hv.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hH
  refine ⟨_, zero_energy v hH, EReal.coe_le_coe_iff.mpr ?_⟩
  have hr : ASU.replacement 2 0 W u G u G := by
    refine ⟨hw, ?_, ?_⟩
    · simpa only [sub_self] using hz.sub hz
    intro φ hφ
    have he (V : Set (Point n)) (ht : ASU.test V φ) :
        (∫ x in V, ⟪G x, gradient φ x⟫) = ∫ x, ⟪G x, gradient φ x⟫ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hg : gradient φ x = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hm => hx (ht.2.2 hm)), map_zero]
      rw [hg, inner_zero_right]
    have ht := hφ.mono hW.subset
    simp only [add_zero, sub_self, Real.rpow_zero, one_mul]
    rw [he W hφ, ← he Ω ht, hh φ ht]
  have hμ : volume W < ⊤ := (measure_mono (subset_closure (s := W))).trans_lt hW.2.1.measure_lt_top
  obtain ⟨hi, he⟩ := hr.test_zero hμ.ne hz
  simp only [add_zero, sub_self, Real.rpow_zero, one_mul, Pi.sub_apply] at hi he
  have hiG := hG.norm.integrable_sq.div_const (2 : ℝ)
  have hiH := hH.norm.integrable_sq.div_const (2 : ℝ)
  conv_lhs => rw [← add_zero (∫ x in W, ‖G x‖ ^ 2 / 2), ← he, ← integral_add hiG hi]
  refine integral_mono (hiG.add hi) hiH ?_
  intro x
  change ‖G x‖ ^ 2 / 2 + ⟪G x, H x - G x⟫ ≤ ‖H x‖ ^ 2 / 2
  have hs := sq_nonneg ‖G x - H x‖
  rw [norm_sub_sq_real] at hs
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [hs]

/-- A bounded weak harmonic pair admits a continuous version with pointwise bounds
and the same distributional Laplacian. -/
public theorem exists_bounded_harmonic_representative (h : ASU.wp_loc 2 Ω u G)
    (hh : ∀ φ, is_test Ω φ → (∫ x in Ω, ⟪G x, gradient φ x⟫) = 0)
    (hb : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x ∧ u x ≤ 1) :
    ∃ g : Point n → ℝ, ASU.representative Ω u g ∧
      (∀ x ∈ Ω, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∀ φ, is_test Ω φ →
        (∫ x in Ω, g x * (∑ i : Fin n, gradient (fun w => gradient φ w i) x i)) = 0 := by
  have hs : admissible_at (fun _ => 0) 1 := by
    refine ⟨zero_lt_one, one_lt_two, fun _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ => rfl, 0, ?_⟩
    unfold has_bracket
    simp
  have hu := hb.mono fun _ hx => hx.1
  obtain ⟨g, hg⟩ := (local_minimizer_of_harmonic h hh).representative hs hu
  refine ⟨g, hg, fun x hx => ⟨representative_nonneg hg h.2.1 hu x hx,
    representative_le hg h.2.1 (hb.mono fun _ hy => hy.2) x hx⟩, ?_⟩
  intro φ hφ
  rw [integral_mul_laplacian_of_wp_loc (h.congr hg.1.symm ae_eq_rfl)
    h.2.1 Subset.rfl hφ, hh φ hφ, neg_zero]

end SurfaceEnergies
