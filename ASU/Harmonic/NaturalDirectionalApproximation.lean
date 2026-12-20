/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/NaturalDirectionalApproximation.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
public import ASU.Background.STU.Definitions.HasWeakGradientOn
public import ASU.Background.STU.Definitions.OpenBall
public import ASU.Background.STU.Analysis.NaturalEnergyCoefficient
import ASU.Background.STU.Analysis.BufferedWeakPairTwo
import ASU.Background.STU.Analysis.NaturalDirectionalConvolution
import ASU.Harmonic.NaturalReflectedKernel
import ASU.Background.STU.Analysis.WeakGradientConvolution
import ASU.Background.STU.Analysis.LpMollificationOneLe

/-! Interior smooth approximation preserving the normalized linear equation.
The normalized kernels follow WeakTestApproximationOneLe, with a fixed
buffer to allow differentiation against the original weak equation. -/

public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
open STU
namespace ASU.Harmonic

/-- The smooth approximants solve the same constant-direction equation on
the half ball and their actual gradients converge there in L². -/
theorem exists_natural_directional_approximation {n : ℕ} {p R : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (a : E n) (ha : a ≠ 0)
    {h : E n → ℝ} {k : E n → E n}
    (hw : has_weak_gradient_on h k (openBall (0 : E n) R))
    (hh : MemLp h 2 (volume.restrict (openBall (0 : E n) R)))
    (hk : MemLp k 2 (volume.restrict (openBall (0 : E n) R)))
    (hsol : ∀ ψ : E n → ℝ, is_test_function_on ψ (openBall (0 : E n) R) →
      (∫ y in openBall (0 : E n) R,
        inner ℝ (naturalEnergyCoefficient p a (k y)) (gradient ψ y)) = 0) :
    ∃ m : ℕ → E n → ℝ, (∀ j,
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (m j) ∧
      MemLp (gradient (m j)) 2 (volume.restrict (Metric.ball (0 : E n) (R/2))) ∧
      ∀ x ∈ Metric.ball (0 : E n) (R/2),
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ (m j)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
          (p - 2) * fderiv ℝ (fderiv ℝ (m j)) x (‖a‖⁻¹ • a) (‖a‖⁻¹ • a) = 0) ∧
      Tendsto (fun j => eLpNorm (fun x => gradient (m j) x - k x) 2
        (volume.restrict (Metric.ball (0 : E n) (R/2)))) atTop (𝓝 0) := by
  obtain ⟨W, F, hWF, _, hF, _, hFk⟩ := exists_buffered_global_weak_pair_two hR hw hh hk
  let δ := R/8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let φ : ℕ → ContDiffBump (0 : E n) := fun j =>
    { rIn := (δ / ((j : ℝ) + 1)) / 2
      rOut := δ / ((j : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hlim : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := by
    simpa only [φ, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hs (j : ℕ) : tsupport ((φ j).normed volume) ⊆ Metric.closedBall 0 δ := by
    rw [(φ j).tsupport_normed_eq]
    exact Metric.closedBall_subset_closedBall
      (div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  let m : ℕ → E n → ℝ := fun j x => ∫ y, W y * (φ j).normed volume (x - y)
  have hη (j : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      ((φ j).normed volume) := (φ j).contDiff_normed
  have hm (j : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (m j) :=
    (φ j).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (locallyIntegrableOn_univ.mp hWF.1) (hη j)
  have hG (j : ℕ) : gradient (m j) =
      fun x => ∫ y, (φ j).normed volume (x - y) • F y := by
    funext x
    exact (hasGradientAt_weak_gradient_convolution hWF (hη j)
      (φ j).hasCompactSupport_normed x).gradient
  have hF' : MemLp F (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hF
  refine ⟨m, ?_, ?_⟩
  · intro j
    refine ⟨hm j, ?_, ?_⟩
    · rw [hG j]
      simpa only [ENNReal.ofReal_ofNat] using
        (memLp_normed_convolution_of_one_le (by norm_num) hF' (φ j)).restrict
          (Metric.ball (0 : E n) (R/2))
    · intro x hx
      rw [← naturalDirectionalTrace_fderiv_gradient p (‖a‖⁻¹ • a) (hm j)]
      exact (natural_directional_trace_convolution p a ha hWF (hη j)
        (φ j).hasCompactSupport_normed x).2.trans
          (natural_reflected_kernel_pairing hp hR a hk hsol hFk (hη j) (hs j) hx).2
  · let μ := volume.restrict (Metric.ball (0 : E n) (R/2))
    have he : F =ᵐ[μ] k := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hFk (Metric.ball_subset_ball (by linarith only [hR] : R/2 ≤ 3*R/4) hx)
    have ht : Tendsto (fun j => eLpNorm (fun x => gradient (m j) x - F x) 2 volume)
        atTop (𝓝 0) := by
      simpa only [hG, ENNReal.ofReal_ofNat] using
        tendsto_eLpNorm_normed_convolution_sub_of_one_le hlim (by norm_num) hF'
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp ht ε hε] with j hj
    calc
      _ = eLpNorm (fun x => gradient (m j) x - F x) 2 μ :=
        eLpNorm_congr_ae (he.symm.mono fun x hx => congrArg (gradient (m j) x - ·) hx)
      _ ≤ eLpNorm (fun x => gradient (m j) x - F x) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ε := hj

end ASU.Harmonic
