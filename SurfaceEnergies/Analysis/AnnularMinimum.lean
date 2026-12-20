module

public import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Supporting.AnnularBarrier
import Mathlib.Tactic.Linarith

/-! # Annular comparison for positive supersolutions

The inequality at a lower touching C² test suffices for the comparison.
The amplitude is fixed on the inner sphere before choosing the evaluation point.
-/

open Set Metric Filter
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {f : Point n → ℝ} {y : Point n} {τ : ℝ}

private theorem exists_annular_amplitude {C R : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    (hR : R < τ) (hc : ContinuousOn f (closedBall y τ))
    (hp : ∀ x ∈ ball y τ, 0 < f x) :
    ∃ a : ℝ, 0 < a ∧ C * a ^ 2 ≤ 1 ∧
      ∀ x ∈ sphere y R, a * τ / Real.exp 1 ≤ f x := by
  have hsub : sphere y R ⊆ ball y τ :=
    fun x hx => mem_ball.mpr ((mem_sphere.mp hx).trans_lt hR)
  obtain ⟨m, hm, hb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ sphere y R, m ≤ f x := by
    by_cases hs : (sphere y R).Nonempty
    · obtain ⟨x, hx, h⟩ := (isCompact_sphere y R).exists_isMinOn hs
        (hc.mono (hsub.trans ball_subset_closedBall))
      exact ⟨f x, hp x (hsub hx), fun z hz => h hz⟩
    · exact ⟨1, one_pos, fun z hz => (hs ⟨z, hz⟩).elim⟩
  let a := min (Real.sqrt C⁻¹) (m * Real.exp 1 / τ)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨a, ha, ?_, ?_⟩
  · have ha' := (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).mpr
      (show a ≤ Real.sqrt C⁻¹ from min_le_left _ _)
    rw [Real.sq_sqrt (inv_nonneg.mpr hC.le)] at ha'
    exact (mul_le_mul_of_nonneg_left ha' hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  intro x hx
  exact ((div_le_iff₀ (Real.exp_pos 1)).mpr
    ((le_div_iff₀ hτ).mp (min_le_right _ _))).trans (hb x hx)

/-- Control on the annulus by a single positive multiple of the barrier. -/
public theorem annular_comparison (hτ : 0 < τ) (hc : ContinuousOn f (closedBall y τ))
    (hn : ∀ x ∈ closedBall y τ, 0 ≤ f x) (hp : ∀ x ∈ ball y τ, 0 < f x)
    (hcontact : ∀ x ∈ ball y τ, ∀ q : Point n → ℝ, ContDiffAt ℝ 2 q x →
      IsLocalMin (fun w => f w - q w) x →
      (∑ i : Fin n, gradient (fun w => gradient q w i) x i) ≤ -(f x)⁻¹) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Point n,
      τ * (1 - (Real.exp 1)⁻¹) < dist x y → dist x y < τ →
      let d := τ - dist x y
      a * d * Real.sqrt (Real.log (τ / d)) ≤ f x := by
  let R := τ * (1 - (Real.exp 1)⁻¹)
  let U := {x | R < dist x y ∧ dist x y < τ}
  let K := {x | R ≤ dist x y ∧ dist x y ≤ τ}
  have hd : Continuous (fun z => dist z y) := continuous_id.dist continuous_const
  have hU : IsOpen U := (isOpen_lt continuous_const hd).inter (isOpen_lt hd continuous_const)
  have hK : IsCompact K := (isCompact_closedBall y τ).inter_left (isClosed_le continuous_const hd)
  have hsub : K ⊆ closedBall y τ := fun _ hx => mem_closedBall.mpr hx.2
  have hsub' : U ⊆ K := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hR : R < τ := mul_lt_of_lt_one_right hτ (sub_lt_self _ (by positivity))
  obtain ⟨C, hC, H⟩ := annular_barrier n
  obtain ⟨a, ha, ha', hb⟩ := exists_annular_amplitude hC hτ hR hc hp
  obtain ⟨q, hq, hq', hinner, houter, hest⟩ := H y τ a hτ ha
  refine ⟨a, ha, ?_⟩
  intro x hx₁ hx₂ d
  rw [← (hest x ⟨hx₁, hx₂⟩).1]
  by_contra! h
  have hx : x ∈ K := ⟨hx₁.le, hx₂.le⟩
  obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn ⟨x, hx⟩ ((hc.mono hsub).sub hq)
  have hz' : f z < q z := sub_neg.mp ((hm hx).trans_lt (sub_neg.mpr h))
  have hzu : z ∈ U := by
    constructor
    · apply hz.1.lt_of_ne
      intro he
      have hs := mem_sphere.mpr he.symm
      exact hz'.not_ge ((hinner z hs).trans_le (hb z hs))
    · apply hz.2.lt_of_ne
      intro he
      exact hz'.not_ge ((houter z (mem_sphere.mpr he)).trans_le (hn z (hsub hz)))
  have hnz := hU.mem_nhds hzu
  have hpos := hp z (mem_ball.mpr hzu.2)
  have hlap := hcontact z (mem_ball.mpr hzu.2) q (hq'.contDiffAt hnz)
    (hm.isLocalMin (mem_of_superset hnz hsub'))
  have hqz := (hest z hzu).2
  have hle := mul_le_mul_of_nonneg_left (neg_le_neg hlap) hqz.1.le
  rw [neg_neg] at hle
  have hh := hle.trans (hqz.2.trans ha')
  rw [← div_eq_mul_inv, div_le_one hpos] at hh
  exact hz'.not_ge hh

end SurfaceEnergies
