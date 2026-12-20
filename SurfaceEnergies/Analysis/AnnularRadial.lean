module

public import SurfaceEnergies.Frozen.Point
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Diagonal second derivatives of a radial function on an open annulus

The two scalar bounds give one bound for each Cartesian second derivative.
This proof includes dimension one without requiring a tangential direction.
-/

open Set Metric Filter
open scoped Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {x y : Point n} {F G : ℝ → ℝ} {s t : ℝ}

/-- A coordinate of the gradient equals the corresponding directional derivative. -/
public theorem annular_coord (u : Point n → ℝ) (x : Point n) (i : Fin n) :
    gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left]
  simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

private theorem annular_dist_deriv (h : 0 < dist x y) (i : Fin n) :
    fderiv ℝ (fun z => dist z y) x (EuclideanSpace.single i 1) = (x - y) i / dist x y := by
  have hd : 0 < ‖x - y‖ := by rwa [← dist_eq_norm]
  have hc := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.sqrt
    (by exact pow_ne_zero 2 hd.ne')
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hc
  simp only [dist_eq_norm, hc.fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    smul_eq_mul, Nat.cast_ofNat, nsmul_eq_mul]
  field_simp

private theorem annular_coord_of_dist (h : 0 < dist x y)
    (hF : HasDerivAt F s (dist x y)) (i : Fin n) :
    gradient (fun z => F (dist z y)) x i = s * ((x - y) i / dist x y) := by
  have hd : DifferentiableAt ℝ (fun z => dist z y) x :=
    differentiableAt_id.dist ℝ (differentiableAt_const y) (dist_pos.mp h)
  change gradient (F ∘ fun z => dist z y) x i = _
  rw [annular_coord, (hF.comp_hasFDerivAt x hd.hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul, annular_dist_deriv h]

private theorem annular_second_deriv (h : 0 < dist x y)
    (hF : ∀ᶠ r in 𝓝 (dist x y), HasDerivAt F (G r) r)
    (hG : HasDerivAt G t (dist x y)) (i : Fin n) :
    let r := dist x y
    let c := (x - y) i / r
    gradient (fun z => gradient (fun w => F (dist w y)) z i) x i =
      t * c ^ 2 + G r / r * (1 - c ^ 2) := by
  intro r c
  let k := fun u => G u / u
  have hk : HasDerivAt k ((t * r - G r * 1) / r ^ 2) r :=
    hG.div (hasDerivAt_id' _) h.ne'
  let ρ := fun z => dist z y
  have hd : DifferentiableAt ℝ ρ x :=
    differentiableAt_id.dist ℝ (differentiableAt_const y) (dist_pos.mp h)
  let πi := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have hloc : (fun z => gradient (fun w => F (dist w y)) z i)
      =ᶠ[𝓝 x] (k ∘ ρ) * (fun z => πi z - y i) := by
    filter_upwards [hd.continuousAt.eventually hF,
      hd.continuousAt.eventually (lt_mem_nhds h)] with z hz hz'
    rw [annular_coord_of_dist hz' hz]
    simp only [Pi.mul_apply, Function.comp_apply, k, πi, PiLp.proj_apply, PiLp.sub_apply, ρ]
    ring
  have he := (hk.comp_hasFDerivAt x hd.hasFDerivAt).mul
    (πi.hasFDerivAt.sub_const (y i))
  rw [annular_coord, hloc.fderiv_eq, he.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, πi, k, ρ, annular_dist_deriv h, PiLp.proj_apply,
    PiLp.sub_apply, EuclideanSpace.single, PiLp.single_eq_same, c, r]
  field_simp
  ring

/-- Combine the radial and tangential derivative bounds by summing the Cartesian
second derivatives. Each summand uses a convex combination of the two bounds. -/
public theorem annular_laplacian_le (h : 0 < dist x y)
    (hF : ∀ᶠ r in 𝓝 (dist x y), HasDerivAt F (G r) r)
    (hG : HasDerivAt G t (dist x y))
    (h₁ : F (dist x y) * (-G (dist x y)) ≤ s * dist x y)
    (h₂ : F (dist x y) * (-t) ≤ s) :
    let q := fun w => F (dist w y)
    q x * (-(∑ i : Fin n, gradient (fun z => gradient q z i) x i)) ≤ (n.val : ℝ) * s := by
  intro q
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine le_trans (b := ∑ _ : Fin n, s) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  let c := (x - y) i / dist x y
  have hc : c ^ 2 ≤ 1 := by
    have hle : |c| ≤ 1 := by
      unfold c
      rw [abs_div, abs_of_pos h, div_le_one h]
      simpa only [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hle 2
  have h₁' := (div_le_iff₀ h).mpr h₁
  unfold q
  rw [annular_second_deriv h hF hG]
  change F (dist x y) * (-(t * c ^ 2 + G (dist x y) / dist x y * (1 - c ^ 2))) ≤ s
  calc
    _ = F (dist x y) * (-t) * c ^ 2 +
      F (dist x y) * (-G (dist x y)) / dist x y * (1 - c ^ 2) := by ring
    _ ≤ s * c ^ 2 + s * (1 - c ^ 2) := add_le_add
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₁' (sub_nonneg.mpr hc))
    _ = s := by ring

end SurfaceEnergies
