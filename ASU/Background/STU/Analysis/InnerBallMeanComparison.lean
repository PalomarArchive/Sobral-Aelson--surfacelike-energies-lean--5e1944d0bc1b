/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
public import ASU.Background.STU.Definitions.OpenBall

/-! Comparison of a nonnegative mean on a concentric inner ball with the
mean on the enclosing ball. The volume ratio is exactly the nth power of the dilation. -/

public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace STU

/-- An integral bound on the inner ball gives a normalized bound in terms
of the actual outer mean, with only the Haar volume ratio lost. -/
theorem inner_ball_mean_le_of_integral_le {n : ℕ} {s r t C : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (ht : 0 < t) (he : t * s = r) (hC : 0 ≤ C)
    {f g : E n → ℝ} (hg : IntegrableOn g (openBall (0 : E n) r))
    (hg0 : ∀ x, 0 ≤ g x)
    (h : (∫ x in openBall (0 : E n) s, f x) ≤
      C * (∫ x in openBall (0 : E n) s, g x)) :
    (volume.real (openBall (0 : E n) s : Set (E n)))⁻¹ *
      (∫ x in openBall (0 : E n) s, f x) ≤
      t ^ n * C * ((volume.real (openBall (0 : E n) r : Set (E n)))⁻¹ *
        ∫ x in openBall (0 : E n) r, g x) := by
  let m (s : ℝ) := volume.real (openBall (0 : E n) s : Set (E n))
  have hvol : 0 < m s :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E n) hs).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hsub : (openBall (0 : E n) s : Set (E n)) ⊆ openBall (0 : E n) r :=
    Metric.ball_subset_ball hsr
  have hle := h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg (Eventually.of_forall hg0)
      (Eventually.of_forall fun _ hx => hsub hx)) hC)
  have hratio : (m s)⁻¹ = t ^ n * (m r)⁻¹ := by
    have heq : m r = t ^ n * m s := by
      have hscale := Measure.addHaar_ball_mul_of_pos (volume : Measure (E n)) (0 : E n) ht s
      rw [he] at hscale
      simpa only [m, E, finrank_euclideanSpace, Fintype.card_fin, openBall,
        TopologicalSpace.Opens.coe_mk, measureReal_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ht.le n)] using congrArg ENNReal.toReal hscale
    rw [heq, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero n ht.ne')]
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol.le)).trans_eq ?_
  rw [hratio]
  change t ^ n * (m r)⁻¹ * (C * _) = t ^ n * C * ((m r)⁻¹ * _)
  ring

end STU
