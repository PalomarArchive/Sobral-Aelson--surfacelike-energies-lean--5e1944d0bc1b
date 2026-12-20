module

public import SurfaceEnergies.Analysis.Sobolev
import SurfaceEnergies.Analysis.RadialPower
import SurfaceEnergies.Analysis.BarrierTest
import ASU.Analysis.EulerVariation
import ASU.Analysis.WeakClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Zero trace of the power barrier

Dominated convergence for the squared errors gives simultaneous L² approximation
of the function and its gradient by the same tests. This argument adapts
ASU.Analysis.BoundedMultiplier and ASU.Analysis.TestLimit at 93fbea6d.
-/

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace SurfaceEnergies

/-- A square-integrable bound controls the limit and the full L² error sequence. -/
private theorem dominated_limit_two {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {F : ℕ → X → V} {g : X → V} {B : X → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hB : Integrable (fun x => B x ^ 2) μ)
    (hdom : ∀ᵐ x ∂μ, ∀ i, ‖F i x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (g x))) :
    MemLp g 2 μ ∧ Tendsto (fun i => eLpNorm (F i - g) 2 μ) atTop (𝓝 0) := by
  have hgdom : ∀ᵐ x ∂μ, ‖g x‖ ≤ B x := by
    filter_upwards [hdom, hlim] with x hbx hx
    exact le_of_tendsto' hx.norm hbx
  have hg : MemLp g 2 μ := by
    have hgm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hF i).aestronglyMeasurable) hlim
    apply (memLp_two_iff_integrable_sq_norm hgm).mpr
    refine hB.mono' (hgm.norm.pow 2) ?_
    filter_upwards [hgdom] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine ⟨hg, ?_⟩
  have hsq : Tendsto (fun i => ∫ x, ‖(F i - g) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun i =>
      ((hF i).sub hg).norm.integrable_sq.1) (hB.const_mul 4) ?_ ?_
    · intro i
      filter_upwards [hdom, hgdom] with x hbx hgx
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply]
      refine (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hbx i) hgx)) 2).trans_eq ?_
      ring
    · filter_upwards [hlim] with x hx
      simpa only [Pi.sub_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
        (hx.sub_const (g x)).norm.pow 2
  have ht := ENNReal.tendsto_ofReal hsq.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at ht
  refine ht.congr fun i => ?_
  rw [((hF i).sub hg).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

variable {n : ℕ+} {R α : ℝ}

private theorem integrable_barrier_sq (hR : 0 < R) {a : ℝ} (ha : -1 < a * 2) :
    IntegrableOn (fun x : Point n => ((R - ‖x‖) ^ a) ^ 2) (ball 0 R) := by
  refine ((integrableOn_ball_sub_norm_rpow_iff (n := n) hR _).mpr ha).congr_fun ?_
    measurableSet_ball
  intro x hx
  have hxr : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
  simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (sub_nonneg.mpr hxr.le) a 2

/-- Closing the gradient graph and the trace condition uses one common test index. -/
private theorem wp_zero_of_test_limit {U : Set (Point n)} (ho : IsOpen U)
    {φ : ℕ → Point n → ℝ} {f : Point n → ℝ} {G : Point n → Point n}
    (ht : ∀ i, ASU.test U (φ i))
    (hf : MemLp f 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hlim : Tendsto (fun i => eLpNorm (φ i - f) 2 (volume.restrict U)) atTop (𝓝 0))
    (hgrad : Tendsto (fun i => eLpNorm (gradient (φ i) - G) 2 (volume.restrict U))
      atTop (𝓝 0)) :
    ASU.wp_zero 2 U f G := by
  refine ⟨?_, ?_⟩
  · apply ASU.wp.of_tendsto (u := φ) (G := fun i => gradient (φ i))
      (fun i => (ht i).wp le_rfl ho)
    · rwa [ENNReal.ofReal_ofNat]
    · rwa [ENNReal.ofReal_ofNat]
    · rwa [ENNReal.ofReal_ofNat]
    · rwa [ENNReal.ofReal_ofNat]
  intro ε hε
  have he := ENNReal.ofReal_pos.mpr hε
  obtain ⟨i, hi, hi'⟩ :=
    ((hlim.eventually_lt_const he).and (hgrad.eventually_lt_const he)).exists
  rw [ENNReal.ofReal_ofNat]
  exact ⟨φ i, ht i, (eLpNorm_sub_comm _ _ _ _).trans_lt hi,
    (eLpNorm_sub_comm _ _ _ _).trans_lt hi'⟩

/-- The radial barrier and its explicit weak gradient are a single zero-trace pair. -/
public theorem wp_zero_barrier (hR : 0 < R) (hα : 1 / 2 < α) (ha : α ≤ 1) :
    ASU.wp_zero 2 (ball (0 : Point n) R) (fun x => (R - ‖x‖) ^ α)
      (fun x => (-(α * (R - ‖x‖) ^ (α - 1)) / ‖x‖) • x) := by
  obtain ⟨C, φ, _, ht, hb, hl⟩ :=
    exists_barrier_tests (n := n) hR (one_half_pos.trans hα) ha
  let U := ball (0 : Point n) R
  let f := fun x : Point n => (R - ‖x‖) ^ α
  let G := fun x : Point n => (-(α * (R - ‖x‖) ^ (α - 1)) / ‖x‖) • x
  let B := fun x : Point n => C * (R - ‖x‖) ^ (α - 1)
  have hmem : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem measurableSet_ball
  have hlim : ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun i => φ i x) atTop (𝓝 (f x)) ∧
      Tendsto (fun i => gradient (φ i) x) atTop (𝓝 (G x)) := by
    filter_upwards [hmem, Measure.ae_ne _ 0] with x hx hx₀
    exact hl x hx hx₀
  have hf2 : Integrable (fun x => f x ^ 2) (volume.restrict U) :=
    integrable_barrier_sq hR (by linarith only [hα])
  have hB2 : Integrable (fun x => B x ^ 2) (volume.restrict U) := by
    simp only [B, mul_pow]
    exact (integrable_barrier_sq (n := n) (a := α - 1) hR
      (by linarith only [hα])).const_mul (C ^ 2)
  obtain ⟨hf, hlf⟩ := dominated_limit_two (F := φ) (g := f) (B := f)
    (fun i => (ht i).memLp 2) hf2
    (hmem.mono fun x hx i => (hb i x hx).1) (hlim.mono fun _ hx => hx.1)
  obtain ⟨hG, hlG⟩ := dominated_limit_two (F := fun i => gradient (φ i)) (g := G) (B := B)
    (fun i => (ht i).memLp_gradient 2) hB2
    (hmem.mono fun x hx i => (hb i x hx).2) (hlim.mono fun _ hx => hx.2)
  exact wp_zero_of_test_limit isOpen_ball ht hf hG hlf hlG

/-- The power barrier has zero Sobolev trace for every admissible exponent. -/
public theorem zero_trace_barrier (hR : 0 < R) (hα : 1 / 2 < α) (ha : α ≤ 1) :
    zero_trace (ball (0 : Point n) R) (fun x => (R - ‖x‖) ^ α) := by
  have h := wp_zero_barrier (n := n) hR hα ha
  exact (zero_trace_iff_wp_zero h.1).mpr h

end SurfaceEnergies
