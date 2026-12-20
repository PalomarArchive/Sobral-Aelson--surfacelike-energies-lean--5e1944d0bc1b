module

public import SurfaceEnergies.Analysis.InteriorHolder
public import SurfaceEnergies.Analysis.LocalCompactness
public import SurfaceEnergies.Frozen.H1
import Mathlib.Tactic.Linarith

/-! # Remark 3.1. Half-Hölder regularity and compactness -/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies.Providers

private theorem bound_Lp {n : ℕ+} {V : Set (Point n)} {F : Type}
    [NormedAddCommGroup F] {M : ℝ} {v : Lp F 2 (volume.restrict V)} (h : ‖v‖ ≤ M) :
    eLpNorm v 2 (volume.restrict V) ≤ ENNReal.ofReal M := by
  have hv := Lp.memLp v
  rw [Lp.norm_def] at h
  exact (ENNReal.ofReal_toReal hv.ne).symm.le.trans (ENNReal.ofReal_le_ofReal h)

/-- The first assertion allows an infinite global gradient norm. The second
uses both components of its global sequence hypothesis. -/
public theorem holder_and_precompact :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 →
      let B := ball (0 : Point n) 1
      let D := ball (0 : Point n) (1/4)
      ∃ C : ℝ, 0 < C ∧
        (∀ σ : ℝ → ℝ, admissible_at σ p → ∃ b, has_bracket σ p 1 b ∧
          (∀ r ∈ Ioc (0 : ℝ) 1, ∃ m, has_modulus σ p r m ∧
            m ≤ C * (1 + Real.sqrt b) * Real.sqrt r) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ A : ℝ, 0 ≤ A ∧
                (∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ A * Real.sqrt (dist x y)) ∧
                (∀ M : ℝ, 0 ≤ M → eLpNorm G 2 (volume.restrict B) = ENNReal.ofReal M →
                  A ≤ C * (1 + M) * (1 + Real.sqrt b))) ∧
        (∀ (σ : ℕ → ℝ → ℝ) (u : ℕ → H1 B),
          (∀ k, admissible_at (σ k) p ∧ (∀ᵐ x ∂volume.restrict B, 0 ≤ (u k).val.1 x) ∧
            local_minimizer (σ k) B (u k).val.1 (u k).val.2) →
          (∃ M : ℝ, ∀ k, ∃ b, has_bracket (σ k) p 1 b ∧
            Real.sqrt (‖(u k).val.1‖ ^ 2 + ‖(u k).val.2‖ ^ 2) + b ≤ M) →
          ∃ f : ℕ → Point n → ℝ, ∃ hf : ∀ k, ASU.representative B (u k).val.1 (f k),
            IsCompact (closure (Set.range (fun k =>
              (⟨B.domRestrict (f k), continuousOn_iff_continuous_domRestrict.mp (hf k).2⟩ :
                C(↥B, ℝ)))))) := by
  intro n p hp hp₂ B D
  obtain ⟨C, hC, hc⟩ := exists_half_holder_bound n p hp hp₂
  have hC₀ : 0 < C := by linarith
  refine ⟨C, hC₀, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨b, hb⟩ := hσ.2.2.2.2.2
    refine ⟨b, hb, ?_, ?_⟩
    · intro r hr
      obtain ⟨m, hm⟩ := hσ.exists_modulus hr
      exact ⟨m, hm, (hm.le_sqrt hσ hb).trans (by gcongr)⟩
    intro u G hu hm
    obtain ⟨f, hf, hrep, L, hL, hn, hest⟩ := hc σ hσ b hb u G hu hm
    refine ⟨f, hf, hrep, C * (1 + L) * (1 + Real.sqrt b), by positivity, hest, ?_⟩
    intro M hM he
    have hle := norm_bound_of_restrict (ball_subset_ball (by norm_num)) hn hM he.le
    gcongr
  intro σ u hs hu
  obtain ⟨M, hM⟩ := hu
  have hb (k : ℕ) : ∃ b, has_bracket (σ k) p 1 b ∧ b ≤ M ∧
      ‖(u k).val.1‖ ≤ M ∧ ‖(u k).val.2‖ ≤ M := by
    obtain ⟨b, hbk, hle⟩ := hM k
    have hh := hbk.nonneg (hs k).1
    let x := ‖(u k).val.1‖
    let y := ‖(u k).val.2‖
    have hxy : Real.sqrt (x ^ 2 + y ^ 2) ≤ M :=
      (le_add_of_nonneg_right hh).trans hle
    refine ⟨b, hbk, (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hle, ?_, ?_⟩
    · exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg y))).trans hxy
    · exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))).trans hxy
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hb 0).choose_spec.2.2.1
  refine exists_compact_representatives (n := n) (u := fun k => (u k).val.1) (M := M)
    (fun k => bound_Lp (hb k).choose_spec.2.2.1) ?_
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (show IsOpen B from isOpen_ball) z hz
  obtain ⟨A, hA, hloc⟩ := exists_uniform_interior_holder n p hp hp₂ r M hr hM₀
  refine ⟨r * (1/4), A, by positivity, hA, ?_⟩
  intro k
  obtain ⟨b, hbk, hbm, _, hg⟩ := hb k
  obtain ⟨had, hpos, hm⟩ := hs k
  exact hloc (σ k) had b hbk hbm B z hsub _ _ hpos hm
    ((eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub)).trans (bound_Lp hg))

end SurfaceEnergies.Providers
