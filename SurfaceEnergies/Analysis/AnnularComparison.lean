module

public import SurfaceEnergies.Analysis.ContactGeometry
import SurfaceEnergies.Analysis.AnnularContact
import SurfaceEnergies.Analysis.AnnularMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # A fixed barrier along every inward contact ray -/

open MeasureTheory Set Metric Filter
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {Ω : Set (Point n)} {f : Point n → ℝ}

private theorem contact_ray_dist {τ s : ℝ} {y b : Point n}
    (hτ : 0 < τ) (hd : dist y b = τ) (hs : s ∈ Ioo (0 : ℝ) (τ / Real.exp 1)) :
    let x := b + (s / τ) • (y - b)
    dist x b = s ∧ dist x y = τ - s := by
  intro x
  have hsy : s < τ := hs.2.trans_le (div_le_self hτ.le
    (Real.one_lt_exp_iff.mpr zero_lt_one).le)
  rw [dist_eq_norm] at hd
  constructor
  · rw [dist_eq_norm, show x - b = (s / τ) • (y - b) by unfold x; abel,
      norm_smul, hd, Real.norm_of_nonneg (div_nonneg hs.1.le hτ.le),
      div_mul_cancel₀ _ hτ.ne']
  · have he : y - x = (1 - s / τ) • (y - b) := by unfold x; module
    rw [dist_comm, dist_eq_norm, he, norm_smul, hd, Real.norm_of_nonneg
      (sub_nonneg.mpr ((div_le_one hτ).mpr hsy.le)), sub_mul, one_mul, div_mul_cancel₀ _ hτ.ne']

/-- The contact ray estimate follows from the supersolution inequality
tested at local minima. The amplitude is independent of the ray parameter. -/
public theorem contact_ray_of_viscosity (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hn : ∀ x ∈ Ω, 0 ≤ f x) :
    let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
    let F := ASU.free_boundary Ω f
    (∀ x ∈ P, ∀ q : Point n → ℝ, ContDiffAt ℝ 2 q x →
      IsLocalMin (fun w => f w - q w) x →
      (∑ i : Fin n, gradient (fun w => gradient q w i) x i) ≤ -(f x)⁻¹) →
    ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
      (∀ x ∈ ball z r, f x < 1) ∧
      ∀ y ∈ ball z (r/4), 0 < f y →
        let τ := infDist y F
        0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
        ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
          ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
            let x := b + (s / τ) • (y - b)
            x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
              a * s * Real.sqrt (Real.log (τ / s)) ≤ f x := by
  intro P F ht z hz
  obtain ⟨r, hr, hΩ, hsmall, hcontact⟩ := contact_ball_geometry ho hf z hz
  refine ⟨r, hr, hΩ, hsmall, ?_⟩
  intro y hy hfy τ
  obtain ⟨hτ, hτ', hsub, b, hb, hd⟩ := hcontact y hy hfy
  have hK : closedBall y τ ⊆ Ω := by
    intro w hw
    apply hΩ
    apply mem_closedBall.mpr
    change τ < r / 4 at hτ'
    linarith [mem_closedBall.mp hw, mem_ball.mp hy, dist_triangle w y z]
  obtain ⟨a, ha, h⟩ := annular_comparison (y := y) hτ (hf.mono hK)
    (fun w hw => hn w (hK hw)) (fun w hw => (hsub hw).1.2.1)
    (fun w hw => ht w (hsub hw).1)
  refine ⟨hτ, hτ', hsub, b, hb, hd, a, ha, ?_⟩
  intro s hs x
  have hd' : dist x b = s ∧ dist x y = τ - s := contact_ray_dist hτ hd hs
  have hxy : dist x y < τ := hd'.2.trans_lt (sub_lt_self _ hs.1)
  have hR : τ * (1 - (Real.exp 1)⁻¹) < dist x y := by
    rw [mul_sub, mul_one, ← div_eq_mul_inv, hd'.2]
    exact sub_lt_sub_left hs.2 _
  have hx := hsub (mem_ball.mpr hxy)
  refine ⟨⟨ball_subset_ball (by linarith [hr.2] : r/2 ≤ 1/2) hx.2, hx.1.1⟩,
    (infDist_le_dist_of_mem hb).trans_eq hd'.1, ?_⟩
  have he := h x hR hxy
  dsimp only at he
  rwa [hd'.2, sub_sub_cancel] at he

/-- Theorem 5.1, for the classical equation on the positive phase. -/
public theorem contact_ray_of_classical (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hn : ∀ x ∈ Ω, 0 ≤ f x) :
    let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
    let F := ASU.free_boundary Ω f
    ContDiffOn ℝ 2 f P →
    (∀ x ∈ P, (∑ i : Fin n, gradient (fun t => gradient f t i) x i) = -(f x)⁻¹) →
    ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
      (∀ x ∈ ball z r, f x < 1) ∧
      ∀ y ∈ ball z (r/4), 0 < f y →
        let τ := infDist y F
        0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
        ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
          ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
            let x := b + (s / τ) • (y - b)
            x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
              a * s * Real.sqrt (Real.log (τ / s)) ≤ f x := by
  intro P F hreg hpde
  apply contact_ray_of_viscosity ho hf hn
  intro x hx q hq hmin
  have hN := ho.mem_nhds hx.1
  have hcont := hf.continuousAt hN
  have hP : P ∈ 𝓝 x :=
    inter_mem hN (inter_mem (hcont.eventually (lt_mem_nhds hx.2.1))
      (hcont.eventually (gt_mem_nhds hx.2.2)))
  exact (laplacian_le_of_lower_contact (hreg.contDiffAt hP) hq hmin).trans_eq (hpde x hx)

end SurfaceEnergies
