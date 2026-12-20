module

public import SurfaceEnergies.Frozen.AdmissibleAt
public import SurfaceEnergies.Frozen.LogPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weighted moments of the truncated logarithm

The primitive extends continuously to the lower endpoint. Its nonnegative derivative
on the open interval is therefore integrable even for exponents below one.
-/

open MeasureTheory Set
namespace SurfaceEnergies.Providers

private theorem logPotential_nonneg (t : ℝ) : 0 ≤ logPotential t := by
  unfold logPotential
  split
  · next ht =>
      rw [Real.log_inv]
      exact neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  · exact le_rfl

private theorem logPotential_antitoneOn : AntitoneOn logPotential (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hy' : y < 1
  · rw [logPotential, logPotential, ite_eq_left ⟨hy, hy'⟩, ite_eq_left ⟨hx, hxy.trans_lt hy'⟩,
      Real.log_inv, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hx hxy)
  · rw [logPotential, ite_eq_right (fun h => hy' h.2)]
    exact logPotential_nonneg x

/-- The logarithmic term in the primitive vanishes at zero for every positive weight. -/
private theorem continuousOn_log_mul_rpow {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun t : ℝ => Real.log t * t ^ p) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht'
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, Real.log_zero, zero_mul]
    exact tendsto_log_mul_rpow_nhdsGT_zero hp
  · exact ((Real.continuousAt_log ht'.ne').mul
      (Real.continuous_rpow_const hp.le).continuousAt).continuousWithinAt

private theorem has_bracket_logPotential {p s : ℝ} (hp : 0 < p) (hs : s ∈ Ioc (0 : ℝ) 1) :
    has_bracket logPotential p s (s ^ p / p * (1 / p + Real.log s⁻¹)) := by
  let F := fun t : ℝ => (t ^ p / p - Real.log t * t ^ p) / p
  let f := fun t : ℝ => logPotential t / t * t ^ p
  have hc : ContinuousOn F (Icc 0 s) :=
    (((Real.continuous_rpow_const hp.le).continuousOn.div_const p).sub
      ((continuousOn_log_mul_rpow hp).mono Icc_subset_Ici_self)).div_const p
  have hd : ∀ t ∈ Ioo 0 s, HasDerivAt F (f t) t := by
    intro t ht
    have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')
    have hlog := Real.hasDerivAt_log ht.1.ne'
    apply (((hpow.div_const p).sub (hlog.mul hpow)).div_const p).congr_deriv
    dsimp only [f]
    rw [logPotential, ite_eq_left ⟨ht.1, ht.2.trans_le hs.2⟩, Real.log_inv,
      Real.rpow_sub_one ht.1.ne']
    field_simp
    ring
  have hpos : ∀ t ∈ Ioo 0 s, 0 ≤ f t := fun t ht =>
    mul_nonneg (div_nonneg (logPotential_nonneg t) ht.1.le) (Real.rpow_nonneg ht.1.le p)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  refine ⟨hs.1, hs.2, hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  change _ = ∫ t in Ioo 0 s, f t
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr hi)]
  simp only [F, Real.zero_rpow hp.ne', Real.log_inv, zero_div, mul_zero, sub_zero]
  ring

/-- Only admissibility requires the upper bound on p. -/
public theorem log_moment :
    ∀ p : ℝ, 0 < p →
      (∀ s ∈ Ioc (0 : ℝ) 1,
        has_bracket logPotential p s
          (s ^ p / p * (1 / p + Real.log s⁻¹))) ∧
      (p < 2 → admissible_at logPotential p) := by
  intro p hp
  refine ⟨fun _ hs => has_bracket_logPotential hp hs, fun hp' =>
    ⟨hp, hp', logPotential_nonneg, logPotential_antitoneOn, ?_,
      ⟨_, has_bracket_logPotential hp ⟨zero_lt_one, le_rfl⟩⟩⟩⟩
  intro t ht
  exact ite_eq_right (fun h => ht.not_gt h.1)

end SurfaceEnergies.Providers
