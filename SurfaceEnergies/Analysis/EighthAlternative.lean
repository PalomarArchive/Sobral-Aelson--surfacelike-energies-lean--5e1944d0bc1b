module

public import SurfaceEnergies.Analysis.EighthData
public import ASU.Frozen.Representative
import SurfaceEnergies.Analysis.EighthGradient
import SurfaceEnergies.Analysis.InteriorScale
import ASU.Analysis.ScaleRegion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Returning the alternatives of Lemma 5.1 to the original coordinates -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- Smallness propagates one step, while a bounded rescaled gradient
gives a linear increment at every point of the next ball. -/
public theorem exists_eighth_alternative (n : ℕ+)
    (hs : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C)) :
    ∃ T L : ℝ, 0 < T ∧ 0 < L ∧
      ∀ (f : Point n → ℝ) (G : Point n → Point n),
        ContinuousOn f (ball 0 1) → (∀ x ∈ ball (0 : Point n) 1, 0 ≤ f x) →
        local_minimizer logPotential (ball 0 1) f G →
        ∀ z ∈ ball (0 : Point n) (1/2), ∀ A : ℝ, T ≤ A →
        ∀ k : ℕ, 1 ≤ k →
          let r := (8 : ℝ)⁻¹ ^ k
          let a := A * k * r
          (∀ x ∈ ball z r, f x ≤ a) →
          (∀ x ∈ ball z (r * (1/8)), f x ≤ a / 8) ∨
          (∀ x ∈ ball z (r * (1/8)), |f x - f z| ≤ L * A * k * dist x z) := by
  obtain ⟨ε, C, hε, hC, hstep⟩ := hs
  obtain ⟨T, hT, hth⟩ := exists_eighth_threshold hε
  obtain ⟨L, hL, hl⟩ := exists_eighth_gradient_constant n C hC
  refine ⟨T, L, hT, hL, ?_⟩
  intro f G hc hf hm z hz A hA k hk r a hb
  have hA' := hT.trans_le hA
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/8 := eighth_radius_le hk
  have ha : 0 < a := by unfold a; positivity
  let v := fun x => f (z + r • x) / a
  let H := fun x => (r / a) • G (z + r • x)
  have ht (x : Point n) (hx : x ∈ ball (0 : Point n) 1) : z + r • x ∈ ball z r := by
    rw [← ASU.scale_image_ball_one z hr]
    exact mem_image_of_mem _ hx
  have hsub := (eighth_subball hz hr').trans
    (ball_subset_ball (by norm_num : (5/8 : ℝ) ≤ 1))
  have hv : ContinuousOn v (ball 0 1) := by
    have hT' : Continuous (fun x : Point n => z + r • x) := by fun_prop
    exact (hc.comp hT'.continuousOn (fun x hx => hsub (ht x hx))).div_const a
  have hvb : ∀ x ∈ ball (0 : Point n) 1, 0 ≤ v x ∧ v x ≤ 1 :=
    fun x hx => ⟨div_nonneg (hf _ (hsub (ht x hx))) ha.le,
      (div_le_one ha).mpr (hb _ (ht x hx))⟩
  obtain ⟨hw, hm'⟩ := log_eighth_rescale hm hz hr hr' ha
  have hae : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1), 0 ≤ v x ∧ v x ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hvb x hx
  obtain ⟨g, _, hg, hcase⟩ := hstep r a hr (hr'.trans (by norm_num)) ha
    (hth A hA k hk) v H hae hm'
  have he (x : Point n) : v (r⁻¹ • (x - z)) = f x / a :=
    by simp only [v, ASU.scale_unscale z hr]
  rcases hcase with h | h
  · left
    have eq : EqOn g v (ball 0 (1/8)) :=
      Measure.eqOn_open_of_ae_eq hg.1 isOpen_ball hg.2 (hv.mono (ball_subset_ball (by norm_num)))
    intro x hx
    have hx' := (unscale_mem_ball_iff hr z x _).mpr hx
    have hh := h _ hx'
    rw [eq hx', he, div_le_iff₀ ha] at hh
    exact hh.trans_eq (by ring)
  right
  intro x hx
  have hx' := (unscale_mem_ball_iff hr z x _).mpr hx
  have hh := hl v H hw hv hvb h _ hx'
  have he₀ : v 0 = f z / a := by simp [v]
  rw [he, he₀, ← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha,
    dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le] at hh
  refine hh.trans_eq ?_
  rw [dist_eq_norm]
  unfold a
  field_simp

end SurfaceEnergies
