module

public import SurfaceEnergies.Frozen.UniversalRegularity
public import SurfaceEnergies.Analysis.RoughModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Half-Hölder continuity with the interior gradient norm -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- A single constant suffices for both estimates of Remark 3.1. -/
public theorem exists_half_holder_bound (n : ℕ+) (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      ∀ b, has_bracket σ p 1 b →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∀ (u : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
            ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
              ∀ x ∈ D, ∀ y ∈ D,
                |f x - f y| ≤ C * (1 + L) * (1 + Real.sqrt b) * Real.sqrt (dist x y) := by
  obtain ⟨K, hK, hk⟩ := universal_regularity n p hp hp₂
  refine ⟨4 * (1 + K), by linarith, ?_⟩
  intro σ hσ b hb B I D u G hu hm
  obtain ⟨f, hf, hrep, L, hL, hn, hest⟩ := hk σ hσ u G hu hm
  refine ⟨f, hf, hrep, L, hL, hn, ?_⟩
  intro x hx y hy
  rcases hest x hx y hy with he | ⟨_, m, hm', hxy⟩
  · exact he.2.trans (by positivity)
  refine hxy.trans ((mul_le_mul_of_nonneg_left (hm'.le_sqrt hσ hb)
    (by positivity : 0 ≤ K * (1 + L))).trans ?_)
  calc
    _ = 4 * K * (1 + L) * (1 + Real.sqrt b) * Real.sqrt (dist x y) := by ring
    _ ≤ _ := by gcongr; linarith

/-- Recover any upper bound available for a larger domain. -/
public theorem norm_bound_of_restrict {n : ℕ+} {G : Point n → Point n}
    {D B : Set (Point n)} {L M : ℝ} (hsub : D ⊆ B)
    (hi : eLpNorm G 2 (volume.restrict D) = ENNReal.ofReal L)
    (hM : 0 ≤ M) (hb : eLpNorm G 2 (volume.restrict B) ≤ ENNReal.ofReal M) : L ≤ M :=
  (ENNReal.ofReal_le_ofReal_iff hM).mp (hi.symm.le.trans
    ((eLpNorm_mono_measure G (Measure.restrict_mono_set volume hsub)).trans hb))

end SurfaceEnergies
