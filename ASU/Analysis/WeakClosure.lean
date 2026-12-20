module

public import ASU.Frozen.Wp
import ASU.Analysis.EulerVariation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # ASU. Smooth tests and closedness of the weak gradient -/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- A smooth compactly supported test has its classical gradient as a weak gradient. -/
public theorem test.wp {φ : E n → ℝ} (hφ : test U φ) (hp : 2 ≤ p) (hU : IsOpen U) :
    wp p U φ (gradient φ) := by
  refine ⟨hp, hU, hφ.memLp _, hφ.memLp_gradient _, ?_⟩
  intro ψ hψ d
  have hoff (x : E n) (hx : x ∉ U) : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
  have hleft (x : E n) (hx : x ∉ U) : φ x * fderiv ℝ ψ x d = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (hoff x hx), zero_apply, mul_zero]
  have hright (x : E n) (hx : x ∉ U) : fderiv ℝ φ x d * ψ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hoff x hx), mul_zero]
  simp only [inner_gradient_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  have hφd := (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d))
  have hψd := (hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hφd.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hφ.1.continuous.mul hψd).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    ((hφ.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    (fun x _ => hφ.1.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)

/-- Continuity of a weak test pairing in its first argument follows from Hölder's inequality. -/
private theorem weak_pairing_tendsto {μ : Measure (E n)} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r s : ℝ≥0∞} [r.HolderConjugate s]
    (B : X →L[ℝ] ℝ →L[ℝ] ℝ) {u : ℕ → E n → X} {v : E n → X} {g : E n → ℝ}
    (hu : ∀ i, MemLp (u i) r μ) (hv : MemLp v r μ) (hg : MemLp g s μ)
    (hlim : Tendsto (fun i => eLpNorm (u i - v) r μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, B (u i x) (g x) ∂μ) atTop (𝓝 (∫ x, B (v x) (g x) ∂μ)) := by
  refine tendsto_integral_of_L1' (fun x => B (v x) (g x))
    (.of_forall fun i => memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (hu i) hg)) ?_
  have hb : Tendsto (fun i => ‖B‖ₑ * eLpNorm (u i - v) r μ * eLpNorm g s μ) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hlim (.inr (enorm_ne_top (x := B)))) (.inr hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro i
  have he := eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm B (p := r) (q := s) (r := 1)
    ((hu i).sub hv).aestronglyMeasurable hg.aestronglyMeasurable
  change eLpNorm (fun x => B (u i x) (g x) - B (v x) (g x)) 1 μ ≤ _
  simpa only [Pi.sub_apply, map_sub, sub_apply] using he

/-- Simultaneous Lᵖ convergence of the functions and gradients preserves the weak identity
for the same region and the same limiting fields. -/
public theorem wp.of_tendsto {u : ℕ → E n → ℝ} {G : ℕ → E n → E n}
    {v : E n → ℝ} {H : E n → E n} (hw : ∀ i, wp p U (u i) (G i))
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict U))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict U))
    (hu : Tendsto (fun i => eLpNorm (u i - v) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (hG : Tendsto (fun i => eLpNorm (G i - H) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0)) :
    wp p U v H := by
  have hp := (hw 0).1
  refine ⟨hp, (hw 0).2.1, hv, hH, ?_⟩
  intro φ hφ d
  have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p.conjExponent) :=
    (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hp)).ennrealOfReal
  have hd : MemLp (fun x => fderiv ℝ φ x d) (ENNReal.ofReal p.conjExponent)
      (volume.restrict U) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ d)
  have hleft := weak_pairing_tendsto (ContinuousLinearMap.mul ℝ ℝ)
    (fun i => (hw i).2.2.1) hv hd hu
  have hright := weak_pairing_tendsto
    ((ContinuousLinearMap.mul ℝ ℝ).comp ((innerSL ℝ).flip d))
    (fun i => (hw i).2.2.2.1) hH (hφ.memLp (ENNReal.ofReal p.conjExponent)) hG
  exact tendsto_nhds_unique (hleft.congr (fun i => (hw i).2.2.2.2 φ hφ d)) hright.neg

end ASU
