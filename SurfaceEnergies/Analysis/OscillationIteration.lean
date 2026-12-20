module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic
import ASU.Analysis.ExcessIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Iterating the weighted oscillation estimate

Divide the oscillation by the weight at its own radius. Since the weight
decreases, the quotient satisfies the constant-error recurrence of
`ASU.excess_iteration`. The contraction and the passage to intermediate
scales then use the same constant for all admissible weights.
-/

open Set
namespace SurfaceEnergies

/-- Normalize the recurrence at two radii by the smaller of their weights. -/
private theorem weighted_oscillation_step {n : ℕ} {P Q w v C r s : ℝ}
    (hP : 0 ≤ P) (hv : 0 < v) (hvw : v ≤ w)
    (hrec : P ≤ C * ((r / s) ^ (n + 1) * Q + s ^ n * v)) :
    P / w ≤ C * (r / s) ^ ((n : ℝ) + 1) * (Q / v) + C * s ^ n := by
  calc
    P / w ≤ P / v := div_le_div_of_nonneg_left hP hv hvw
    _ ≤ C * ((r / s) ^ (n + 1) * Q + s ^ n * v) / v :=
      div_le_div_of_nonneg_right hrec hv.le
    _ = _ := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
      field_simp

/-- Equations (3.5) to (3.6), with the initial bound on the half-radius ball.
The normalized iteration works even without monotonicity of the oscillation. -/
public theorem exists_oscillation_iteration (n : ℕ+) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Φ wt : ℝ → ℝ) (M : ℝ),
      (∀ s ∈ Ioc (0 : ℝ) (1/2), 1 ≤ wt s) → AntitoneOn wt (Ioc 0 (1/2)) →
      (∀ s ∈ Ioc (0 : ℝ) (1/2), 0 ≤ Φ s) →
      Φ (1/2) ≤ M ^ 2 →
      (∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1/2 →
        Φ r ≤ C * ((r / R) ^ (n.val + 1) * Φ R + R ^ n.val * wt R)) →
      ∀ r ∈ Ioc (0 : ℝ) (1/2), Φ r ≤ K * (M ^ 2 + 1) * r ^ n.val * wt r := by
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨A, hA, hit⟩ := ASU.excess_iteration n.val 1 C zero_lt_one hC₀
  refine ⟨A * (2 ^ n.val + C), by positivity, ?_⟩
  intro Φ wt M hw hant hΦ hM hrec r hr
  have hw₀ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (1/2)) := zero_lt_one.trans_le (hw s hs)
  have hi := hit (fun s => Φ s / wt s) C (1 / 2) hC₀.le one_half_pos
    (fun s hs hs' => div_nonneg (hΦ s ⟨hs, hs'⟩) (hw₀ s ⟨hs, hs'⟩).le)
    (fun t s ht hts hs =>
      weighted_oscillation_step (hΦ t ⟨ht, hts.trans hs⟩) (hw₀ s ⟨ht.trans_le hts, hs⟩)
        (hant ⟨ht, hts.trans hs⟩ ⟨ht.trans_le hts, hs⟩ hts) (hrec t s ht hts hs))
    r hr.1 hr.2
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1/2) := ⟨one_half_pos, le_rfl⟩
  have houter := (div_le_self (hΦ _ hhalf) (hw _ hhalf)).trans hM
  have hb : 2 ^ n.val * M ^ 2 + C ≤ (2 ^ n.val + C) * (M ^ 2 + 1) := by
    linarith only [mul_nonneg hC₀.le (sq_nonneg M), pow_pos (zero_lt_two : (0 : ℝ) < 2) n.val]
  apply (div_le_iff₀ (hw₀ r hr)).mp
  refine hi.trans ?_
  have hr₀ := hr.1
  calc
    _ ≤ A * ((r / (1 / 2)) ^ n.val * M ^ 2 + C * r ^ n.val) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left houter (by positivity)) _) hA.le
    _ = A * (2 ^ n.val * M ^ 2 + C) * r ^ n.val := by
      rw [show r / (1 / 2) = 2 * r by ring, mul_pow]
      ring
    _ ≤ A * (2 ^ n.val + C) * (M ^ 2 + 1) * r ^ n.val := by
      rw [mul_assoc A (2 ^ n.val + C)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le)
        (pow_nonneg hr₀.le _)

end SurfaceEnergies
