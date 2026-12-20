module

public import SurfaceEnergies.Frozen.UniversalRegularity
public import SurfaceEnergies.Frozen.PowerModulus
import SurfaceEnergies.Analysis.Modulus
import SurfaceEnergies.Analysis.MeanPoints
import Mathlib.Tactic.Ring

/-! # The negative-power application of Theorem 3.1 -/

open MeasureTheory Set Metric
open scoped ENNReal
namespace SurfaceEnergies

/-- At the optimizing exponent p = 1 + γ/2, the same minimizer satisfies
the Hölder estimate with exponent 2/(2+γ). -/
public theorem power_minimizer_estimate (n : ℕ+) (γ : Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧
      let B := ball (0 : Point n) 1
      let I := ball (0 : Point n) (3/4)
      let D := ball (0 : Point n) (1/4)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer (powerPotential γ) B u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
            ∀ x ∈ D, ∀ y ∈ D,
              |f x - f y| ≤ C * (1 + L) * dist x y ^ (2 / (2 + γ.val)) := by
  let p := 1 + γ.val / 2
  obtain ⟨hp, he, H⟩ := power_modulus γ
  obtain ⟨_, _, hσ, A, hA, hm⟩ := H p hp
  obtain ⟨K, hK, hk⟩ := universal_regularity n p hσ.1 hσ.2.1
  refine ⟨K * (2 * A), by positivity, ?_⟩
  intro B I D u G hu h
  obtain ⟨f, hf, hrep, L, hL, hnorm, hbound⟩ := hk _ hσ u G hu h
  refine ⟨f, hf, hrep, L, hL, hnorm, ?_⟩
  intro x hx y hy
  rcases hbound x hx y hy with hxy | ⟨hne, m, hmod, hxy⟩
  · exact hxy.2.trans (by positivity)
  have hr : dist x y ∈ Ioc (0 : ℝ) 1 :=
    ⟨dist_pos.mpr hne, (dist_quarter_lt hx hy).le.trans (by norm_num)⟩
  obtain ⟨m', hm', hb, hc⟩ := (hm _ hr).2
  have hpow : m ≤ 2 * A * dist x y ^ (2 / (2 + γ.val)) := by
    rw [hmod.unique hm', ← he]
    exact hb.trans hc
  refine hxy.trans ((mul_le_mul_of_nonneg_left hpow (by positivity :
    0 ≤ K * (1 + L))).trans_eq ?_)
  ring

end SurfaceEnergies
