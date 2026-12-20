module

public import SurfaceEnergies.Analysis.ContactGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Divergence of the ratio to the free-boundary distance -/

open Set Metric
namespace SurfaceEnergies

private theorem exists_ray_parameter {τ a L : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ∃ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
      L * s < a * s * Real.sqrt (Real.log (τ / s)) := by
  let t := (L / a) ^ 2 + 2
  have ht : 1 < t := by
    unfold t
    linarith [sq_nonneg (L / a)]
  let s := τ / Real.exp t
  have hs : 0 < s := div_pos hτ (Real.exp_pos _)
  refine ⟨s, ⟨hs, div_lt_div_of_pos_left hτ (Real.exp_pos _)
    (Real.exp_lt_exp.mpr ht)⟩, ?_⟩
  have hlog : Real.log (τ / s) = t := by
    unfold s
    rw [div_div_cancel₀ hτ.ne', Real.log_exp]
  have hlarge : L / a < Real.sqrt t := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ zero_lt_two)
  rw [hlog, mul_comm a s, mul_assoc, mul_comm L s, mul_comm a]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp hlarge) hs

/-- The lower bound on a single contact ray in each nearby positive ball
forces the distance ratio to exceed any prescribed level in every neighborhood. -/
public theorem unbounded_ratio_of_contact_ray {n : ℕ+} {Ω : Set (Point n)} {f : Point n → ℝ}
    (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hray : let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
            let F := ASU.free_boundary Ω f
            ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
              (∀ x ∈ ball z r, f x < 1) ∧
              ∀ y ∈ ball z (r/4), 0 < f y →
                let τ := infDist y F
                0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
                ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
                  ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
                    let x := b + (s / τ) • (y - b)
                    x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
                      a * s * Real.sqrt (Real.log (τ / s)) ≤ f x) :
    let F := ASU.free_boundary Ω f
    ∀ z ∈ F, ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, 0 < L →
      ∃ x ∈ ball z ρ ∩ Ω, x ≠ z ∧ 0 < f x ∧
        0 < infDist x F ∧ L * infDist x F < f x := by
  intro F z hz ρ hρ L hL
  obtain ⟨r, hr, _, _, hy⟩ := hray z hz
  obtain ⟨y, ⟨hyd, _⟩, hfy⟩ := exists_pos_of_mem_free_boundary hz
    (lt_min (div_pos hr.1 (by norm_num : (0 : ℝ) < 4))
      (div_pos hρ (by norm_num : (0 : ℝ) < 3)))
  have hd := lt_min_iff.mp (mem_ball.mp hyd)
  let τ := infDist y F
  obtain ⟨hτ, _, _, b, _, hb, a, ha, hs⟩ := hy y (mem_ball.mpr hd.1) hfy
  obtain ⟨s, hs', hsL⟩ := exists_ray_parameter (L := L) hτ ha
  let x := b + (s / τ) • (y - b)
  obtain ⟨hx, hdx, hfx⟩ := hs s hs'
  have hxy : dist x b = s := by
    unfold x
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hs'.1 hτ), ← dist_eq_norm, hb, div_mul_cancel₀ _ hτ.ne']
  have hτ' : τ ≤ dist y z := infDist_le_dist_of_mem hz
  have hsτ : s < τ := hs'.2.trans
    (div_lt_self hτ (Real.one_lt_exp_iff.mpr zero_lt_one))
  have hxz : dist x z < ρ := by
    have ht := dist_triangle b y z
    rw [dist_comm b y, hb] at ht
    linarith only [dist_triangle x b z, ht, hxy, hsτ, hτ', hd.2]
  have hxL : L * infDist x F < f x :=
    (mul_le_mul_of_nonneg_left hdx hL.le).trans_lt (hsL.trans_le hfx)
  have hxpos := (mul_pos hL hs'.1).trans (hsL.trans_le hfx)
  have hne : x ≠ z := fun e => by
    have hz' : f x = 0 := e.symm ▸ eq_zero_of_mem_free_boundary ho hf hz
    exact hxpos.ne' hz'
  exact ⟨x, ⟨mem_ball.mpr hxz, hx.2⟩, hne, hxpos,
    infDist_free_boundary_pos ho hf hz hx.2 hxpos, hxL⟩

end SurfaceEnergies
