module

public import SurfaceEnergies.Analysis.RadialKernel
import SurfaceEnergies.Analysis.AnnularRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiation of radial test averages in the radius -/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {η ψ : Point n → ℝ}

private theorem trace_directional_sum (η : Point n → ℝ) (y : Point n) :
    ∑ i : Fin n, fderiv ℝ η y (EuclideanSpace.single i 1) * y i = fderiv ℝ η y y := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (gradient η y) y
  simp only [EuclideanSpace.basisFun_apply, real_inner_comm y, inner_gradient_left,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at h
  exact h.trans ((real_inner_comm _ _).trans inner_gradient_left)

public theorem radial_second_derivative
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (a : ℝ) (x y : Point n) (i : Fin n) :
    let z := fun y => a • (y - x)
    gradient (fun u => gradient (fun w => ψ (z w)) u i) y i =
      -(a ^ 2) * (fderiv ℝ η (z y) (EuclideanSpace.single i 1) * z y i + η (z y)) := by
  intro z
  let e : Point n := EuclideanSpace.single i 1
  let L := a • ContinuousLinearMap.id ℝ (Point n)
  have hz (w : Point n) : HasFDerivAt z L w :=
    ((hasFDerivAt_id w).sub_const x).const_smul a
  have h₁ (u : Point n) : gradient (fun w => ψ (z w)) u i = -a * η (z u) * z u i := by
    have hd := ((hψ.differentiable (by simp)) (z u)).hasFDerivAt.comp u (hz u)
    rw [annular_coord]
    change fderiv ℝ (ψ ∘ z) u e = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hg]
    simp only [e, L, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, EuclideanSpace.inner_single_right, starRingEnd_apply,
      star_trivial, one_mul]
    ring
  let πi := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have h₂ := ((((hη.differentiable (by simp)) (z y)).hasFDerivAt.comp y (hz y)).const_mul
      (-a)).mul (πi.hasFDerivAt.comp y (hz y))
  simp_rw [h₁]
  rw [annular_coord]
  change fderiv ℝ ((fun u => -a * (η ∘ z) u) * (πi ∘ z)) y e = _
  rw [h₂.fderiv]
  simp [L, e, πi]
  ring

/-- Differentiate the normalized kernel using the Laplacian of its paired test. -/
public theorem hasDerivAt_normalized_kernel
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hg : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    (x y : Point n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s⁻¹ ^ n.val * η (s⁻¹ • (y - x)))
      (r * r⁻¹ ^ n.val * ∑ i : Fin n,
        gradient (fun u => gradient (fun w => ψ (r⁻¹ • (w - x))) u i) y i) r := by
  let z := r⁻¹ • (y - x)
  have h := (hasDerivAt_id' r).inv hr.ne'
  have he := ((hη.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt r
    (h.smul_const (y - x))
  have hd := (h.pow n.val).mul he
  apply hd.congr_deriv
  simp_rw [radial_second_derivative hη hψ hg]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, trace_directional_sum η, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [z, map_smul, smul_eq_mul, Function.comp_apply, Pi.inv_apply, Pi.pow_apply]
  have hn : 1 ≤ n.val := n.pos
  rw [show r⁻¹ ^ (n.val - 1) = r⁻¹ ^ n.val * r by
    have hs := pow_succ r⁻¹ (n.val - 1)
    rw [Nat.sub_add_cancel hn] at hs
    rw [hs, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]]
  field_simp
  ring

end SurfaceEnergies
