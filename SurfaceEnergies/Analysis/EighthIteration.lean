module

public import SurfaceEnergies.Analysis.EighthAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eighth-scale induction

The second branch propagates to every smaller ball by restriction. We
never assume the smallness normalization beyond its first failure.
-/

open MeasureTheory Metric Set
open scoped ENNReal
namespace SurfaceEnergies

/-- Discrete increments from Lemma 5.1 and a bound on B₅⁄₈. -/
public theorem exists_eighth_iteration (n : ℕ+)
    (hs : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C)) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ (f : Point n → ℝ) (G : Point n → Point n),
      ContinuousOn f (ball 0 1) → (∀ x ∈ ball (0 : Point n) 1, 0 ≤ f x) →
      local_minimizer logPotential (ball 0 1) f G →
      ∀ A : ℝ, T ≤ A → (∀ x ∈ ball (0 : Point n) (5/8), f x ≤ A / 8) →
      ∀ z ∈ ball (0 : Point n) (1/2), ∀ k : ℕ, 1 ≤ k →
        let r := (8 : ℝ)⁻¹ ^ k
        ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r := by
  obtain ⟨T, L, hT, hL, hs⟩ := exists_eighth_alternative n hs
  refine ⟨T, max 1 L, hT, by positivity, ?_⟩
  intro f G hc hf hm A hA hb z hz
  have hA' := hT.trans_le hA
  let r := fun k : ℕ => (8 : ℝ)⁻¹ ^ k
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have H (k : ℕ) (hk : 1 ≤ k) :
      (∀ x ∈ ball z (r k), f x ≤ A * k * r k) ∨
      (∀ x ∈ ball z (r k), |f x - f z| ≤ L * A * k * dist x z) := by
    induction k, hk using Nat.le_induction with
    | base =>
      left
      intro x hx
      exact (hb x (eighth_subball hz (eighth_radius_le le_rfl) hx)).trans_eq (by
        simp only [r, pow_one, Nat.cast_one, mul_one, div_eq_mul_inv])
    | succ k hk ih =>
      have hstep : r (k+1) = r k * (1/8) := by simp only [r, pow_succ, one_div]
      have hk' : (k : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.le_succ k
      have hmono (x : Point n) : L * A * k * dist x z ≤ L * A * (k+1 : ℕ) * dist x z := by
        gcongr
      rcases ih with h | h
      · rcases hs f G hc hf hm z hz A hA k hk h with h' | h'
        · left
          intro x hx
          rw [hstep] at hx ⊢
          refine (h' _ hx).trans ?_
          calc
            _ = A * k * (r k * (1/8)) := by unfold r; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hA'.le)
              (mul_nonneg (hr k).le (by norm_num))
        · right
          rw [hstep]
          exact fun x hx => (h' _ hx).trans (hmono x)
      right
      have hsub : ball z (r (k+1)) ⊆ ball z (r k) := by
        apply ball_subset_ball
        rw [hstep]
        exact mul_le_of_le_one_right (hr k).le (by norm_num)
      exact fun x hx => (h _ (hsub hx)).trans (hmono x)
  intro k hk r' x hx
  have hr' : 0 < r' := hr k
  rcases H k hk with h | h
  · have hsub := (eighth_subball hz (eighth_radius_le hk)).trans
      (ball_subset_ball (by norm_num : (5/8 : ℝ) ≤ 1))
    have hz' := mem_ball_self (x := z) hr'
    have hm' : |f x - f z| ≤ A * k * r' :=
      abs_le.mpr ⟨by linarith [hf _ (hsub hx), h _ hz'], by linarith [hf _ (hsub hz'), h _ hx]⟩
    refine hm'.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hA'.le (le_max_left _ _)) (Nat.cast_nonneg _)) hr'.le
  refine (h x hx).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hA'.le) (Nat.cast_nonneg _)) (mem_ball.mp hx).le dist_nonneg
    (by positivity)

end SurfaceEnergies
