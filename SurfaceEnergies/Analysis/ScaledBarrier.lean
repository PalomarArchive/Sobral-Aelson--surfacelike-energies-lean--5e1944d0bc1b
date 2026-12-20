module

public import SurfaceEnergies.Frozen.LogPotential
public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.WpZero
import SurfaceEnergies.Analysis.BarrierCost
import SurfaceEnergies.Supporting.LogMoment
import ASU.Analysis.ScalePush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison cost for the logarithmic potential after rescaling

On the half ball the distance to the boundary, multiplied by r/a, stays
strictly inside the logarithmic branch after multiplying by a. The factor
of r contributes exactly the additive term −log r to the potential.
-/

open MeasureTheory Set Metric Filter
namespace SurfaceEnergies

variable {n : ℕ+} {r a : ℝ}

/-- Scalar multiplication of a zero-trace pair by the unit dilation formula. -/
public theorem wp_zero_const_mul {U : Set (Point n)} {f : Point n → ℝ}
    {G : Point n → Point n} (hf : ASU.wp_zero 2 U f G) (c : ℝ) :
    ASU.wp_zero 2 U (fun x => c * f x) (fun x => c • G x) := by
  simpa using hf.scale_push (zero_lt_one : (0 : ℝ) < 1) 0 c

private theorem scaled_log_distance (hr : 0 < r) (hr₁ : r ≤ 1/2)
    (ha : 0 < a) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    logPotential (a * (r / a * t)) = logPotential t - Real.log r := by
  have hrt : 0 < r * t ∧ r * t < 1 :=
    ⟨mul_pos hr ht, (mul_lt_of_lt_one_left ht (by linarith only [hr₁])).trans ht₁⟩
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne.symm]
  simp only [logPotential, ite_eq_left hrt, ite_eq_left (And.intro ht ht₁), Real.log_inv,
    Real.log_mul hr.ne.symm ht.ne.symm]
  ring

/-- One fixed zero-trace pair suffices for all amplitudes and scales. -/
public theorem exists_scaled_barrier (n : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
      let d := r ^ 2 / a ^ 2
      let q := d * Real.log (Real.exp 1 / r)
      let σ := fun t => d * logPotential (a * t)
      let B := ball (0 : Point n) (1/2)
      ∃ (ψ : Point n → ℝ) (G : Point n → Point n),
        ASU.wp_zero 2 B ψ G ∧ (∀ x ∈ B, 0 < ψ x) ∧
        IntegrableOn (fun x => σ (ψ x)) B ∧
        2 * (∫ x in B, σ (ψ x)) + (∫ x in B, ‖G x‖ ^ 2) ≤ C * q := by
  let B := ball (0 : Point n) (1/2)
  let f := fun x : Point n => 1/2 - ‖x‖
  have ht (x : Point n) (hx : x ∈ B) : 0 < f x ∧ f x < 1 :=
    ⟨sub_pos.mpr (mem_ball_zero_iff.mp hx),
      lt_of_le_of_lt (sub_le_self _ (norm_nonneg _)) (by norm_num)⟩
  have hs := (log_moment 1 zero_lt_one).2 one_lt_two
  obtain ⟨_, _, hc⟩ := exists_barrier_cost n 1 zero_lt_one one_lt_two
  obtain ⟨G, hw, hi, _⟩ := hc logPotential hs _ ⟨one_half_pos, by norm_num⟩
  simp only [div_one, min_self, Real.rpow_one] at hw hi
  let I := ∫ x in B, logPotential (f x)
  let J := ∫ x in B, ‖G x‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => hs.2.2.1 _
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ volume.real B := measureReal_nonneg
  refine ⟨2 * (I + volume.real B) + J + 1, by positivity, ?_⟩
  intro r a hr hr₁ ha d q σ U
  let ψ := fun x => r / a * f x
  have hμ : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have he : (fun x => σ (ψ x)) =ᵐ[volume.restrict B]
      fun x => d * (logPotential (f x) - Real.log r) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact congrArg (d * ·) (scaled_log_distance hr hr₁ ha (ht x hx).1 (ht x hx).2)
  have hn : IntegrableOn (fun x => logPotential (f x)) B := hi
  have hlog : Integrable (fun _ : Point n => Real.log r) (volume.restrict B) :=
    integrable_const _
  refine ⟨ψ, _, wp_zero_const_mul hw (r / a),
    fun x hx => mul_pos (div_pos hr ha) (ht x hx).1,
    ((hn.sub hlog).const_mul d).congr he.symm, ?_⟩
  have hg : (∫ x in U, ‖(r / a) • G x‖ ^ 2) = d * J := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr ha),
      mul_pow, div_pow, integral_const_mul]
    rfl
  have hp : (∫ x in U, σ (ψ x)) = d * (I - volume.real B * Real.log r) := by
    rw [integral_congr_ae he, integral_const_mul, integral_sub hn hlog, setIntegral_const,
      smul_eq_mul]
  rw [hg, hp]
  have hd : 0 < d := by unfold d; positivity
  have hl : Real.log r ≤ 0 :=
    Real.log_nonpos hr.le (by linarith only [hr₁])
  have hq : q = d * (1 - Real.log r) := by
    rw [show q = d * Real.log (Real.exp 1 / r) from rfl,
      Real.log_div (Real.exp_pos _).ne.symm hr.ne.symm, Real.log_exp]
  have hdq : d ≤ q := hq.symm ▸ le_mul_of_one_le_right hd.le (by linarith only [hl])
  have hq₀ := hd.le.trans hdq
  have hsq : d * (-Real.log r) ≤ q := by rw [hq]; gcongr; linarith
  linarith only [mul_le_mul_of_nonneg_right hdq hI, mul_le_mul_of_nonneg_right hdq hJ,
    mul_le_mul_of_nonneg_right hsq hV, hq₀]

end SurfaceEnergies
