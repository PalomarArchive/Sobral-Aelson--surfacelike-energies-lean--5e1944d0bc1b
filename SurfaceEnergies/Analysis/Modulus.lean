module

public import SurfaceEnergies.Frozen.HasModulus
public import SurfaceEnergies.Frozen.AdmissibleAt
import SurfaceEnergies.Analysis.WeightMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! # Finiteness and uniqueness of the four-term modulus

The truncated moments increase up to the finite unit moment. This dominates
both integrands in (3.2) by powers with the required interval integrability.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {σ : ℝ → ℝ} {p r m m' : ℝ}

/-- Use a single measurable choice of the truncated moments at all radii. -/
public theorem admissible_at.exists_measurable_moments (h : admissible_at σ p)
    {α : ℝ} (ha : 0 < α) :
    ∃ S : ℝ → ℝ, Measurable S ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      SurfaceEnergies.has_bracket σ p (t ^ α) (S t) ∧ 0 ≤ S t := by
  let I := Ioo (0 : ℝ) 1
  let B := fun t : ℝ => ∫ x in Ioo 0 (t ^ α), σ x / x * x ^ p
  let S := I.indicator B
  have hb : ∀ t ∈ I, SurfaceEnergies.has_bracket σ p (t ^ α) (S t) := by
    intro t ht
    dsimp only [S]
    rw [indicator_of_mem ht]
    exact h.has_bracket ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_le_one ht.1.le ht.2.le ha.le⟩
  refine ⟨S, ?_, fun t ht => ⟨hb t ht, (hb t ht).nonneg h⟩⟩
  apply measurable_of_restrict_of_restrict_compl (s := I) measurableSet_Ioo
  · exact Monotone.measurable fun x y hxy => (hb x x.property).mono (hb y y.property) h
      (Real.rpow_le_rpow x.property.1.le hxy ha.le)
  · have he : Iᶜ.domRestrict S = fun _ => 0 := by
      funext t
      exact indicator_of_notMem t.property B
    rw [he]
    exact measurable_const

private theorem integrableOn_sqrt_div_rpow {S : ℝ → ℝ} {a b q M : ℝ}
    (hS : Measurable S) (ha : 0 ≤ a) (hab : Ioo a b ⊆ Ioo (0 : ℝ) 1)
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, S t ≤ M)
    (hi : IntervalIntegrable (fun t : ℝ => t ^ (-q)) volume a b) :
    IntegrableOn (fun t : ℝ => Real.sqrt (S t) / t ^ q) (Ioo a b) := by
  have hint := (hi.const_mul (Real.sqrt M)).1.mono_set Ioo_subset_Ioc_self
  refine (integrableOn_Ioo_of_le hint (hS.sqrt.div (measurable_id.pow_const q)) ?_).1
  intro t ht
  have ht0 := ha.trans ht.1.le
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0 _), ?_⟩
  rw [Real.rpow_neg ht0, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hM t (hab ht))) (Real.rpow_nonneg ht0 _)

/-- Both integrals are finite at every positive radius, including one. -/
public theorem admissible_at.exists_modulus (h : admissible_at σ p) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ m, has_modulus σ p r m := by
  let α := min (1 / p) 1
  have ha : 0 < α := lt_min (one_div_pos.mpr h.1) zero_lt_one
  obtain ⟨S, hm, hS⟩ := h.exists_measurable_moments ha
  obtain ⟨M, hM⟩ := h.2.2.2.2.2
  have hle (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : S t ≤ M :=
    (hS t ht).1.mono hM h (hS t ht).1.2.1
  have hf : IntegrableOn (fun t : ℝ => Real.sqrt (S t) / Real.sqrt t) (Ioo 0 r) := by
    simpa only [Real.sqrt_eq_rpow] using
      integrableOn_sqrt_div_rpow (q := 1 / 2) hm le_rfl (Ioo_subset_Ioo_right hr.2) hle
        (intervalIntegral.intervalIntegrable_rpow' (by linarith only))
  have hg : IntegrableOn (fun t : ℝ => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)) (Ioo r 1) := by
    apply integrableOn_sqrt_div_rpow hm hr.1.le (Ioo_subset_Ioo_left hr.1.le) hle
    apply intervalIntegral.intervalIntegrable_rpow
    rw [uIcc_of_le hr.2]
    exact Or.inr (fun h => hr.1.not_ge h.1)
  exact ⟨_, h.1, hr.1, hr.2, S, hS, hf, hg, rfl⟩

public theorem has_modulus.unique (hm : has_modulus σ p r m) (hm' : has_modulus σ p r m') :
    m = m' := by
  obtain ⟨_, hr, hr', S, hS, _, _, he⟩ := hm
  obtain ⟨_, _, _, T, hT, _, _, he'⟩ := hm'
  have hST (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := (hS t ht).1.unique (hT t ht).1
  have hf : EqOn (fun t => Real.sqrt (S t) / Real.sqrt t)
      (fun t => Real.sqrt (T t) / Real.sqrt t) (Ioo 0 r) :=
    fun t ht => congrArg (fun u => Real.sqrt u / Real.sqrt t)
      (hST t (Ioo_subset_Ioo_right hr' ht))
  have hg : EqOn (fun t => Real.sqrt (S t) / t ^ (3 / 2 : ℝ))
      (fun t => Real.sqrt (T t) / t ^ (3 / 2 : ℝ)) (Ioo r 1) :=
    fun t ht => congrArg (fun u => Real.sqrt u / t ^ (3 / 2 : ℝ))
      (hST t (Ioo_subset_Ioo_left hr.le ht))
  rw [he, he', setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_congr_fun measurableSet_Ioo hg]

public theorem has_modulus.nonneg (hm : has_modulus σ p r m) : 0 ≤ m := by
  obtain ⟨_, hr, hr', S, _, _, _, he⟩ := hm
  rw [he]
  refine add_nonneg (add_nonneg (add_nonneg ?_ (mul_nonneg hr.le ?_))
    (Real.rpow_nonneg hr.le _)) (mul_nonneg hr.le ?_)
  · exact setIntegral_nonneg measurableSet_Ioo fun _ _ =>
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact setIntegral_nonneg measurableSet_Ioo fun _ ht =>
      div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hr.trans ht.1).le _)
  · rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hr.le hr')

end SurfaceEnergies
