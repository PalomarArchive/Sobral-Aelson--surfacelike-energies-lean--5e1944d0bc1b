module

public import SurfaceEnergies.Analysis.ScaledReplacement
public import SurfaceEnergies.Analysis.ScaledContact
import SurfaceEnergies.Analysis.ScaledThreshold
import SurfaceEnergies.Analysis.ScaledHolder
import SurfaceEnergies.Analysis.ScaledInterpolation
import SurfaceEnergies.Analysis.ScaledVariation
import SurfaceEnergies.Analysis.WeakHessian
import SurfaceEnergies.Analysis.PoissonBound
import SurfaceEnergies.Analysis.Energy
import Mathlib.Tactic.Linarith

/-! # Harmonic comparison and the positive branch of Lemma 5.1 -/

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies.Providers

/-- The tolerance precedes the scales and all solution data. The bound on
second derivatives is needed only for identifying the equation on contact. -/
public theorem scaled_comparison :
    ∀ n : ℕ+, ∃ ε C c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ 0 < c ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
        let d := r ^ 2 / a ^ 2
        let q := d * Real.log (Real.exp 1 / r)
        let σ := fun t => d * logPotential (a * t)
        let B := fun s : ℝ => ball (0 : Point n) s
        let D := B (1/4)
        q ≤ ε → ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer σ (B 1) v G →
          r ≤ a ∧ (∃ b, has_bracket σ 1 1 b ∧ b ≤ ε) ∧
          ∃ h : H1 (B (1/2)),
            (∀ φ, is_test (B (1/2)) φ → (∫ x in B (1/2), ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
            zero_trace (B (1/2)) (fun x => h.val.1 x - v x) ∧
            (∫ x in B (1/2), ‖G x - h.val.2 x‖ ^ 2) ≤ C * q ∧
            eLpNorm G 2 (volume.restrict (B (3/8))) ≤ ENNReal.ofReal C ∧
            ∃ f g : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] v) ∧
              ASU.representative (B (1/3)) v f ∧ ASU.representative (B (1/2)) h.val.1 g ∧
              (∀ x ∈ B (1/2), 0 ≤ g x ∧ g x ≤ 1) ∧
              (∀ x ∈ B (1/3), ∀ y ∈ B (1/3), |f x - f y| ≤ C * Real.sqrt (dist x y)) ∧
              (∀ x ∈ D, |f x - g x| ≤ C * ε ^ (1 / (2 * (n : ℝ) + 2))) ∧
              ((∃ x ∈ B (1/8), 1/8 < f x) →
                (∀ b : ℝ, (∀ x ∈ B (1/8), g x ≤ b) → 1/16 ≤ b) ∧
                (∀ x ∈ D, c ≤ f x) ∧
                let rhs := fun x => if a * f x < 1 then d / f x else 0
                (∀ φ, is_test D φ →
                  (∫ x in D, ⟪G x, gradient φ x⟫) = ∫ x in D, rhs x * φ x) ∧
                (∃ H : Fin n → Point n → ℝ,
                  (∀ i, LocallyIntegrableOn (H i) D ∧ ∀ φ, is_test D φ →
                    (∫ x in D, H i x * φ x) = -(∫ x in D, G x i * gradient φ x i)) ∧
                  ∀ᵐ x ∂volume.restrict D, (∑ i, H i x) = -(rhs x)) ∧
                eLpNorm rhs ⊤ (volume.restrict D) ≤ ENNReal.ofReal (C * d) ∧
                C * d ≤ C ∧
                eLpNorm G ⊤ (volume.restrict (B (1/8))) ≤ ENNReal.ofReal C) := by
  intro n
  obtain ⟨K, hK, hcomp⟩ := exists_scaled_replacement_bound n
  obtain ⟨A, hA, hreg⟩ := exists_scaled_holder n hK
  obtain ⟨L, hL, hint⟩ := exists_scaled_interpolation n hK hA
  obtain ⟨ε, c, hε, hε₁, hc, hthreshold⟩ := exists_comparison_threshold n L
  obtain ⟨J, hJ, hgrad⟩ := poisson_gradient_bound n (M := 2/c) (by positivity)
  let C := K + A + L + 1/c + J
  have hi : 0 < 1/c := by positivity
  have hKC : K ≤ C := by unfold C; linarith
  refine ⟨ε, C, c, hε, hε₁, hK.trans_le hKC, hc, ?_⟩
  intro r a hr hr' ha d q σ B D hq v G hv hm
  obtain ⟨hra, hσ, ⟨b, hb, hbq⟩, h, hh, hzero, he, hG, g, hg, hgb, hgΔ, hdiff⟩ :=
    hcomp r a hr hr' ha (hq.trans hε₁) v G hv hm
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hr.le hra _)
  have hq₀ : 0 ≤ q := mul_nonneg hd.le (Real.log_nonneg
    ((one_le_div hr).mpr (by linarith [Real.add_one_le_exp 1])))
  have hGK := hG.trans (ENNReal.ofReal_le_ofReal hKC)
  refine ⟨hra, ⟨b,hb,hbq.trans hq⟩, h, hh, hzero,
    he.trans (mul_le_mul_of_nonneg_right hKC hq₀), hGK, ?_⟩
  obtain ⟨f,hf,hfb,hxy⟩ := hreg _ hσ _ hb (hbq.trans (hq.trans hε₁)) v G hv hm hG
  have hs : B (1/3) ⊆ B 1 := ball_subset_ball (by norm_num)
  have hcf := hf.2.mono hs
  have hint' := hint ε hε hε₁ f g hcf hxy hg.2 hgΔ ((hdiff f hf.1).trans
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq hK.le))))
  refine ⟨f, g, hf.1, ⟨ae_restrict_of_ae_restrict_of_subset hs hf.1, hcf⟩,
    hg, hgb, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact (hxy x hx y hy).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith) (Real.sqrt_nonneg _))
  · intro x hx
    exact (hint' x hx).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith)
      (Real.rpow_nonneg hε.le _))
  intro htop
  obtain ⟨hgt,hpos⟩ := hthreshold f g hg.2 hgb hgΔ hint' htop
  refine ⟨hgt,hpos,?_⟩
  intro rhs
  have hmf := hm.congr hf.1.symm (Filter.EventuallyEq.rfl (f := G))
  have hD : ASU.interior_region D (B 1) :=
    ⟨isOpen_ball, isBounded_ball.isCompact_closure,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
  have hsub : D ⊆ B 1 := ball_subset_ball (by norm_num)
  have hw := hmf.1.2.2 D hD
  have hfc := hf.2.mono hsub
  have hdist := hmf.scaled_distribution_bound hσ ha hd.le hd' hD hfc hc hpos
  have hJ' := hgrad f G hfc (fun x hx => hfb x (hsub hx)) hw hdist
  obtain ⟨P, R, hR, hRP, hP, hpos'⟩ := exists_positive_neighborhood hc hf.2 hpos
  have hcf' := hf.2.mono (subset_closure.trans hP.2.2)
  have hdist' := hmf.scaled_distribution_bound hσ ha hd.le hd' hP hcf' (half_pos hc) hpos'
  have hess := exists_weak_hessian (by norm_num : (0:ℝ) < 1/4) hR hRP hcf'
    (hmf.1.2.2 P hP) (by positivity) hdist'
  obtain ⟨heq,hH⟩ := hmf.scaled_contact ha hsub hfc (fun x hx => hc.trans_le (hpos x hx)) hw hess
  have hCp := (hK.trans_le hKC).le
  refine ⟨heq, hH, ?_, mul_le_of_le_one_right hCp hd',
    hJ'.trans (ENNReal.ofReal_le_ofReal (by unfold C; linarith))⟩
  have hms : Measurable (fun t : ℝ => if a * t < 1 then d / t else 0) :=
    Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
      (measurable_const.div measurable_id) measurable_const
  have hrhs : AEStronglyMeasurable rhs (volume.restrict D) :=
    (hms.comp_aemeasurable (hfc.aestronglyMeasurable hD.1.measurableSet).aemeasurable
      ).aestronglyMeasurable
  rw [eLpNorm_exponent_top hrhs]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem hD.1.measurableSet] with x hx
  rw [← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [rhs]
  split
  · have hx' := hc.trans_le (hpos x hx)
    rw [abs_of_pos (div_pos hd hx'), div_eq_inv_mul]
    have hh' : (f x)⁻¹ ≤ 1/c := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hc (hpos x hx)
    exact mul_le_mul_of_nonneg_right (hh'.trans (by unfold C; linarith)) hd.le
  · rw [abs_zero]
    exact mul_nonneg hCp hd.le

end SurfaceEnergies.Providers
