/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/DirectionalMaximum.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Definitions.E
import ASU.Background.STU.Analysis.LocalHessian

/-! The classical maximum principle for the fixed-direction positive-sign
trace. Only continuity is required on the boundary; all derivatives are taken
in the open ball. This supports the Bernstein route for STU
and does not close the viscosity regularity or smoothness obligation. -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology BigOperators
open STU
namespace ASU.Harmonic

/-- At a genuine local C² maximum every Hessian diagonal is nonpositive. -/
theorem hessian_nonpos_of_isLocalMax {n : ℕ} {w : E n → ℝ} {x : E n}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (v : E n) :
    fderiv ℝ (fderiv ℝ w) x v v ≤ 0 := by
  have hh := (isPositive_fderiv_gradient_of_isLocalMin hw.neg hmax.neg).inner_nonneg_left v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient (fun y => -w y)) x v) v at hh
  rw [inner_fderiv_gradient_at hw.neg] at hh
  have heq : fderiv ℝ (fun y => -w y) = fun z => -fderiv ℝ w z :=
    funext fun _ => fderiv_fun_neg
  rw [heq, fderiv_fun_neg] at hh
  simpa only [neg_apply, neg_nonneg] using hh

private theorem hessian_add_at {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v z : E n) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x v z =
      fderiv ℝ (fderiv ℝ f) x v z + fderiv ℝ (fderiv ℝ g) x v z := by
  have hh := congrArg (fun T : (E n [×2]→L[ℝ] ℝ) => T ![v, z])
    (fun_iteratedFDeriv_add_apply hf hg)
  simpa only [add_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] using hh

private theorem quadratic_distance_hessian {n : ℕ} (a x v z : E n) (δ : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => δ * ‖y - a‖ ^ 2)) x v z =
      (2 * δ) * inner ℝ v z := by
  have hD : fderiv ℝ (fun y : E n => δ * ‖y - a‖ ^ 2) =
      fun y => (2 * δ) • innerSL ℝ (y - a) := by
    funext y
    have hshift : HasFDerivAt (fun z : E n => z - a)
        (ContinuousLinearMap.id ℝ (E n)) y := (hasFDerivAt_id y).sub_const a
    have hh := hshift.norm_sq.const_mul δ
    have hder : HasFDerivAt (fun y : E n => δ * ‖y - a‖ ^ 2)
        ((2 * δ) • innerSL ℝ (y - a)) y := by
      apply hh.congr_fderiv
      ext t
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      ring
    exact hder.fderiv
  rw [hD]
  have hh := (((innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const a)).const_smul (2 * δ)
  have hh' : HasFDerivAt (fun y : E n => (2 * δ) • innerSL ℝ (y - a))
      ((2 * δ) • (innerSL ℝ : E n →L[ℝ] E n →L[ℝ] ℝ)) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, Pi.smul_def, id_eq] using hh
  rw [hh'.fderiv]
  rfl

/-- A nonnegative constant-direction trace in the open ball bounds the actual
continuous function on the closed ball by its boundary bound. No derivative
or equation is assumed on the boundary. The trace is the negative of the
STU source's `directionTestValue`. -/
theorem le_boundary_bound_of_directional_trace_nonneg
    {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) (e : {e : E n // ‖e‖ = 1})
    {a : E n} {r M : ℝ} (hr : 0 < r) {w : E n → ℝ}
    (hc : ContinuousOn w (Metric.closedBall a r))
    (hw : ContDiffOn ℝ 2 w (Metric.ball a r))
    (htrace : ∀ x ∈ Metric.ball a r,
      0 ≤ (∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ w) x e.val e.val)
    (hboundary : ∀ x ∈ Metric.sphere a r, w x ≤ M) :
    ∀ x ∈ Metric.closedBall a r, w x ≤ M := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hτ : 0 < (n : ℝ) + p - 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hp, hnR]
  have heinner : inner ℝ e.val e.val = 1 := by
    rw [real_inner_self_eq_norm_sq, e.property, one_pow]
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / r ^ 2
  have hδ : 0 < δ := div_pos hε (sq_pos_of_pos hr)
  let q : E n → ℝ := fun y => δ * ‖y - a‖ ^ 2
  let v : E n → ℝ := fun y => w y + q y
  have hq : ContDiff ℝ 2 q := contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hvc : ContinuousOn v (Metric.closedBall a r) := hc.add hq.continuous.continuousOn
  have hne : (Metric.closedBall a r).Nonempty := ⟨a, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall a r).exists_isMaxOn hne hvc
  have hys : y ∈ Metric.sphere a r := by
    by_contra hnot
    have hyne : dist y a ≠ r := by simpa only [Metric.mem_sphere] using hnot
    have hyopen : y ∈ Metric.ball a r := lt_of_le_of_ne hy hyne
    have hwy : ContDiffAt ℝ 2 w y := (hw y hyopen).contDiffAt
      (Metric.isOpen_ball.mem_nhds hyopen)
    have hvy : ContDiffAt ℝ 2 v y := hwy.add hq.contDiffAt
    have hlocal : IsLocalMax v y := hmax.isLocalMax
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hyopen) Metric.ball_subset_closedBall)
    have hnonpos : (∑ i : Fin n, fderiv ℝ (fderiv ℝ v) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ v) y e.val e.val ≤ 0 :=
      add_nonpos (Finset.sum_nonpos fun i _ => hessian_nonpos_of_isLocalMax hvy hlocal _)
        (mul_nonpos_of_nonneg_of_nonpos hp2 (hessian_nonpos_of_isLocalMax hvy hlocal _))
    have hH (s t : E n) : fderiv ℝ (fderiv ℝ v) y s t =
        fderiv ℝ (fderiv ℝ w) y s t + (2 * δ) * inner ℝ s t := by
      rw [hessian_add_at hwy hq.contDiffAt, quadratic_distance_hessian]
    simp_rw [hH] at hnonpos
    have hsum : (∑ i : Fin n,
        (fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
          (2 * δ) * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))) =
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) + (2 * δ) * (n : ℝ) := by
      simp [Finset.sum_add_distrib, mul_comm]
    rw [hsum, heinner] at hnonpos
    have hbase := htrace y hyopen
    have hpos : 0 < 2 * δ * ((n : ℝ) + p - 2) :=
      mul_pos (mul_pos (by norm_num) hδ) hτ
    nlinarith only [hnonpos, hbase, hpos]
  have hyq : q y = ε := by
    have hd : ‖y - a‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hys
    dsimp only [q, δ]
    rw [hd, div_mul_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hqnonneg : 0 ≤ q x := mul_nonneg hδ.le (sq_nonneg _)
  have hbound := hboundary y hys
  have hxy := hmax hx
  change w x + q x ≤ w y + q y at hxy
  rw [hyq] at hxy
  linarith only [hxy, hbound, hqnonneg]

end ASU.Harmonic
