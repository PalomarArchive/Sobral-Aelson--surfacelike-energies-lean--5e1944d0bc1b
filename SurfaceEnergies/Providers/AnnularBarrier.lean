module

public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Analysis.AnnularProfile
import SurfaceEnergies.Analysis.AnnularRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The annular barrier for the logarithmic equation -/

open Set Metric Filter
open scoped Topology
namespace SurfaceEnergies.Providers

/-- The barrier on the closed annulus has dimensional constant n. -/
public theorem annular_barrier :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧ ∀ (y : Point n) (τ a : ℝ), 0 < τ → 0 < a →
      let R := τ * (1 - (Real.exp 1)⁻¹)
      let U := {x | R < dist x y ∧ dist x y < τ}
      let K := {x | R ≤ dist x y ∧ dist x y ≤ τ}
      ∃ q : Point n → ℝ, ContinuousOn q K ∧ ContDiffOn ℝ 2 q U ∧
        (∀ x ∈ sphere y R, q x = a * τ / Real.exp 1) ∧ (∀ x ∈ sphere y τ, q x = 0) ∧
        ∀ x ∈ U, let d := τ - dist x y
                 q x = a * d * Real.sqrt (Real.log (τ / d)) ∧ 0 < q x ∧
                   q x * (-(∑ i : Fin n, gradient (fun t => gradient q t i) x i)) ≤ C * a ^ 2 := by
  intro n
  refine ⟨n.val, Nat.cast_pos.mpr n.pos, ?_⟩
  intro y τ a hτ ha R U K
  let w := fun t => Real.sqrt (Real.log (τ / (τ - t)))
  let F := fun t => a * (τ - t) * w t
  let G := fun t => a * (1 / 2 / w t - w t)
  let ρ := fun z => dist z y
  have hR : 0 < R := mul_pos hτ
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)))
  have hL (z : Point n) (hz : z ∈ U) : 0 < Real.log (τ / (τ - ρ z)) :=
    zero_lt_one.trans_le (one_le_annular_log hz.2 hz.1.le)
  refine ⟨fun z => F (dist z y), ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_annular_profile a hτ).comp (continuous_id.dist
      (continuous_const (y := y))).continuousOn fun z hz => hz.2
  · have hd : ContDiffOn ℝ 2 (fun z => τ - ρ z) U :=
      contDiffOn_const.sub (contDiffOn_id.dist ℝ contDiffOn_const
        (fun z hz => dist_pos.mp (hR.trans hz.1)))
    have hp (z : Point n) (hz : z ∈ U) : 0 < τ - ρ z := sub_pos.mpr hz.2
    exact (contDiffOn_const.mul hd).mul (((contDiffOn_const.div hd
      (fun z hz => (hp z hz).ne')).log
      (fun z hz => (div_pos hτ (hp z hz)).ne')).sqrt (fun z hz => (hL z hz).ne'))
  · intro x hx
    have he : 0 < Real.exp 1 := Real.exp_pos _
    have hr : τ - R = τ / Real.exp 1 := by
      unfold R
      rw [div_eq_mul_inv]
      ring
    have h₁ : τ / (τ / Real.exp 1) = Real.exp 1 := by field_simp
    dsimp only [F, w]
    rw [mem_sphere.mp hx, hr, h₁, Real.log_exp, Real.sqrt_one, mul_one, mul_div_assoc]
  · intro x hx
    simp only [F, mem_sphere.mp hx, sub_self, mul_zero, zero_mul]
  intro x hx d
  have h := annular_profile_bounds a hτ hx.2 (one_le_annular_log hx.2 hx.1.le)
  obtain ⟨_, hb, b, hG, hc⟩ := h
  have hF : ∀ᶠ r in 𝓝 (dist x y), HasDerivAt F (G r) r := by
    filter_upwards [lt_mem_nhds hx.1, gt_mem_nhds hx.2] with r hr hr'
    exact (annular_profile_bounds a hτ hr' (one_le_annular_log hr' hr.le)).1
  exact ⟨rfl, mul_pos (mul_pos ha (sub_pos.mpr hx.2)) (Real.sqrt_pos.mpr (hL x hx)),
    annular_laplacian_le (hR.trans hx.1) hF hG hb hc⟩

end SurfaceEnergies.Providers
