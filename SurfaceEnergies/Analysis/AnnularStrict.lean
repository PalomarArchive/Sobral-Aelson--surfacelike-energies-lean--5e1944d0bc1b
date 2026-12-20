module

public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Analysis.AnnularContact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Strictification of a lower touching test

Subtracting a sufficiently small quadratic preserves a strict gap in the
Laplacian at the contact point. Continuity then preserves the gap nearby.
-/

open Set Metric Filter
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {x : Point n} {q p : Point n → ℝ}

/-- Linearity for the coordinate realization of the Laplacian. -/
public theorem coordinate_laplacian_sub_mul (hq : ContDiffAt ℝ 2 q x)
    (hp : ContDiffAt ℝ 2 p x) (a : ℝ) :
    let Q := fun w => q w - a * p w
    (∑ i : Fin n, gradient (fun w => gradient Q w i) x i) =
      (∑ i : Fin n, gradient (fun w => gradient q w i) x i) -
      a * (∑ i : Fin n, gradient (fun w => gradient p w i) x i) := by
  intro Q
  have hQ : ContDiffAt ℝ 2 Q x := hq.sub (contDiffAt_const.mul hp)
  have he : fderiv ℝ Q =ᶠ[𝓝 x] fderiv ℝ q - a • fderiv ℝ p := by
    filter_upwards [hq.eventually (by simp), hp.eventually (by simp)] with w hqw hpw
    have hd := hpw.differentiableAt (by simp)
    change fderiv ℝ (q - a • p) w = _
    rw [fderiv_sub (hqw.differentiableAt (by simp)) (hd.const_smul a), fderiv_const_smul hd]
    rfl
  have hq' := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hp' := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [annular_second_coord hQ, annular_second_coord hq, annular_second_coord hp,
    he.fderiv_eq, fderiv_sub hq' (hp'.const_smul a), fderiv_const_smul hp']
  rfl

/-- Continuity of the coordinate Laplacian near a C² point. -/
public theorem continuousAt_coordinate_laplacian (hq : ContDiffAt ℝ 2 q x) :
    ContinuousAt (fun z => ∑ i : Fin n, gradient (fun w => gradient q w i) z i) x := by
  have hd := ((hq.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
    (by norm_num)).continuousAt
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  let e : Point n := EuclideanSpace.single i 1
  have h : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ q) z e e) x :=
    (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply ContinuousAt.congr_of_eventuallyEq h
  filter_upwards [hq.eventually (by simp)] with z hz
  exact annular_second_coord hz i

/-- Preserve a strict pointwise violation after a quadratic perturbation. -/
public theorem exists_strict_lower_test {c : ℝ} (hq : ContDiffAt ℝ 2 q x)
    (hs : c < ∑ i : Fin n, gradient (fun w => gradient q w i) x i) :
    ∃ a : ℝ, 0 < a ∧
      let Q := fun w => q w - a * ‖w - x‖ ^ 2
      ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 Q z ∧
        c < ∑ i : Fin n, gradient (fun w => gradient Q w i) z i := by
  let p := fun w => ‖w - x‖ ^ 2
  have hp : ContDiffAt ℝ 2 p x := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  let L := fun (f : Point n → ℝ) z =>
    ∑ i : Fin n, gradient (fun w => gradient f w i) z i
  have hc : ContinuousAt (fun a : ℝ => L q x - a * L p x) 0 := by fun_prop
  have hl : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), c < L q x - a * L p x :=
    (hc.eventually (lt_mem_nhds (show c < L q x - 0 * L p x by
      simpa only [zero_mul, sub_zero] using hs))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, ha'⟩ := (hl.and (eventually_mem_nhdsWithin)).exists
  refine ⟨a, ha', ?_⟩
  intro Q
  have hQ : ContDiffAt ℝ 2 Q x := hq.sub (contDiffAt_const.mul hp)
  have hcx : c < L Q x := ha.trans_eq (coordinate_laplacian_sub_mul hq hp a).symm
  exact (hQ.eventually (by simp)).and
    ((continuousAt_coordinate_laplacian hQ).eventually (lt_mem_nhds hcx))

end SurfaceEnergies
