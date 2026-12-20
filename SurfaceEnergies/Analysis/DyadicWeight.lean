module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic sums of a decreasing weight

For the gradient means, compare each sampled value after the first with
the integral on the preceding interval. For the scalar means, retain a
finite partial sum and bound its two contributions together at each step.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {g : ℝ → ℝ}

private theorem integral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi : IntegrableOn g (Ioo a c)) :
    (∫ t in Ioo a c, g t) = (∫ t in Ioo a b, g t) + (∫ t in Ioo b c, g t) := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hbc))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hab))
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc), integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

private theorem tail_nonneg (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    {s : ℝ} (hs : 0 < s) : 0 ≤ ∫ t in Ioo s 1, g t / t :=
  setIntegral_nonneg measurableSet_Ioo fun _ ht =>
    div_nonneg (hpos _ ⟨hs.trans ht.1, ht.2.le⟩) (hs.trans ht.1).le

private theorem doubling_sample_le (hg : AntitoneOn g (Ioc 0 1)) {s : ℝ}
    (hs : 0 < s) (hs₂ : 2 * s ≤ 1)
    (hi : IntegrableOn (fun t => g t / t) (Ioo s (2 * s))) :
    g (2 * s) ≤ (Real.log 2)⁻¹ * ∫ t in Ioo s (2 * s), g t / t := by
  have hle : s ≤ 2 * s := by linarith only [hs]
  have hzero : 0 ∉ uIcc s (2 * s) := by
    rw [uIcc_of_le hle]
    exact fun h => hs.not_ge h.1
  have hfin : IntervalIntegrable (fun x => x⁻¹) volume s (2 * s) :=
    intervalIntegral.intervalIntegrable_inv (f := id) (fun x hx he => hzero (he ▸ hx))
      continuousOn_id
  have hl : IntegrableOn (fun t => g (2 * s) * t⁻¹) (Ioo s (2 * s)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hfin).const_mul _
  have hcmp := setIntegral_mono_on hl hi measurableSet_Ioo (by
    intro t ht
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (hg ⟨hs.trans ht.1, ht.2.le.trans hs₂⟩ ⟨by positivity, hs₂⟩ ht.2.le) (hs.trans ht.1).le)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, integral_inv hzero, mul_div_cancel_right₀ _ hs.ne'] at hcmp
  exact (le_inv_mul_iff₀ (Real.log_pos one_lt_two)).mpr ((mul_comm _ _).trans_le hcmp)

/-- The dyadic samples after the first are bounded by the logarithmic integral
with factor 1/log 2. The endpoint of the last interval may equal one. -/
public theorem dyadic_sum_le_log_integral (hg : AntitoneOn g (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t) {s : ℝ} (hs : 0 < s)
    (hI : IntegrableOn (fun t => g t / t) (Ioo s 1)) {N : ℕ} (hN : 2 ^ N * s ≤ 1) :
    (∑ j ∈ Finset.range N, g (2 ^ j * s)) ≤
      g s + (Real.log 2)⁻¹ * (∫ t in Ioo s 1, g t / t) := by
  have aux (k : ℕ) (hk : 2 ^ k * s ≤ 1) :
      (∑ j ∈ Finset.range k, g (2 ^ j * s)) + g (2 ^ k * s) ≤
        g s + (Real.log 2)⁻¹ * ∫ t in Ioo s (2 ^ k * s), g t / t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc] at hk
      have hsk : s ≤ 2 ^ k * s :=
        le_mul_of_one_le_left hs.le (one_le_pow₀ one_le_two)
      have h₂ : 2 ^ k * s ≤ 2 * (2 ^ k * s) := le_mul_of_one_le_left (by positivity) one_le_two
      have hi := hI.mono_set (Ioo_subset_Ioo_right hk)
      have hd := doubling_sample_le hg (hs.trans_le hsk) hk
        (hi.mono_set (Ioo_subset_Ioo_left hsk))
      rw [Finset.sum_range_succ, pow_succ', mul_assoc, integral_Ioo_split hsk h₂ hi,
        mul_add, ← add_assoc]
      exact add_le_add (ih (h₂.trans hk)) hd
  have hsN : s ≤ 2 ^ N * s := le_mul_of_one_le_left hs.le (one_le_pow₀ one_le_two)
  have hsN₀ := hs.trans_le hsN
  refine (le_add_of_nonneg_right (hpos _ ⟨hsN₀, hN⟩)).trans ((aux N hN).trans ?_)
  rw [integral_Ioo_split hsN hN hI]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (tail_nonneg hpos hsN₀)) (inv_nonneg.mpr (Real.log_pos one_lt_two).le)) _

/-- A convenient integer constant at the stopping scale of (3.8). -/
public theorem dyadic_sum_le_integral (hg : AntitoneOn g (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1/2))
    (hI : IntegrableOn (fun t => g t / t) (Ioo s 1)) {N : ℕ}
    (hN : 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2)) :
    (∑ j ∈ Finset.range N, g (2 ^ j * s)) ≤ g s + 2 * (∫ t in Ioo s 1, g t / t) := by
  have hlog : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (Real.log_pos one_lt_two)]
    linarith only [Real.one_sub_inv_le_log_of_pos zero_lt_two]
  refine (dyadic_sum_le_log_integral hg hpos hs.1 hI (hN.2.trans (by norm_num))).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right hlog (tail_nonneg hpos hs.1)) _

/-- Iterating a one-step integral bound gives an estimate uniform in the
number of dyadic intervals, hence summability on the full sequence. -/
private theorem dyadic_series_bound (f F : ℝ → ℝ)
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ f r) (hF : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hstep : ∀ r ∈ Ioc (0 : ℝ) 1, f r + F (r / 2) ≤ F r)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Summable (fun i : ℕ => f (r / 2 ^ i)) ∧ tsum (fun i : ℕ => f (r / 2 ^ i)) ≤ F r := by
  have bound (k : ℕ) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      (∑ i ∈ Finset.range k, f (s / 2 ^ i)) ≤ F s := by
    induction k generalizing s with
    | zero =>
      rw [Finset.sum_range_zero]
      exact hF s hs
    | succ k ih =>
      have hhalf : s / 2 ∈ Ioc (0 : ℝ) 1 :=
        ⟨half_pos hs.1, (half_le_self hs.1.le).trans hs.2⟩
      rw [Finset.sum_range_succ', pow_zero, div_one, add_comm]
      simp only [pow_succ', div_mul_eq_div_div]
      exact (add_le_add_right (ih _ hhalf) _).trans (hstep s hs)
  have hn (i : ℕ) : 0 ≤ f (r / 2 ^ i) :=
    hf _ ⟨div_pos hr.1 (pow_pos zero_lt_two i),
      (div_le_self hr.1.le (one_le_pow₀ one_le_two)).trans hr.2⟩
  have hsum := summable_of_sum_range_le hn (fun k => bound k r hr)
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le (fun k => bound k r hr)⟩

/-- The value at a given scale is the lower bound for the weight on the
preceding half-interval. This gives the first dyadic series for Theorem 3.1. -/
public theorem dyadic_weight_series (hg : AntitoneOn g (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t) (hI : IntegrableOn g (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    let s := fun i : ℕ => r / 2 ^ i
    Summable (fun i => s i * g (s i)) ∧ tsum (fun i => s i * g (s i)) ≤ 2 * ∫ t in Ioo 0 r, g t := by
  refine dyadic_series_bound (fun s => s * g s) (fun s => 2 * ∫ t in Ioo 0 s, g t)
    (fun s hs => mul_nonneg hs.1.le (hpos s hs)) ?_ ?_ hr
  · intro s hs
    exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioo
      (fun t ht => hpos t ⟨ht.1, ht.2.le.trans hs.2⟩))
  intro s hs
  have hle := half_le_self hs.1.le
  have hi := hI.mono_set (Ioo_subset_Ioo_right hs.2)
  have hc : IntegrableOn (fun _ : ℝ => g s) (Ioo (s / 2) s) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hb := setIntegral_mono_on hc (hi.mono_set (Ioo_subset_Ioo_left (half_pos hs.1).le))
    measurableSet_Ioo (fun t ht => hg ⟨(half_pos hs.1).trans ht.1, ht.2.le.trans hs.2⟩ hs ht.2.le)
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hle),
    smul_eq_mul] at hb
  rw [integral_Ioo_split (half_pos hs.1).le hle hi]
  linarith only [hb]

/-- The second dyadic series for Theorem 3.1. Splitting at s/2 bounds the extra
tail integral by the mass of the weight between s/2 and s. -/
public theorem dyadic_tail_series (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    let s := fun i : ℕ => r / 2 ^ i
    Summable (fun i => s i * ∫ t in Ioo (s i) 1, g t / t) ∧
      tsum (fun i => s i * ∫ t in Ioo (s i) 1, g t / t) ≤
        2 * ((∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)) := by
  have hn (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      0 ≤ s * ∫ t in Ioo s 1, g t / t := mul_nonneg hs.1.le (tail_nonneg hpos hs.1)
  refine dyadic_series_bound (fun s => s * ∫ t in Ioo s 1, g t / t)
    (fun s => 2 * ((∫ t in Ioo 0 s, g t) + s * (∫ t in Ioo s 1, g t / t))) hn ?_ ?_ hr
  · intro s hs
    exact mul_nonneg zero_le_two (add_nonneg (setIntegral_nonneg measurableSet_Ioo
      (fun t ht => hpos t ⟨ht.1, ht.2.le.trans hs.2⟩)) (hn s hs))
  intro s hs
  have hle := half_le_self hs.1.le
  have hhalf : s / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hs.1, hle.trans hs.2⟩
  have hi := hI.mono_set (Ioo_subset_Ioo_right hs.2)
  have hj := hJ _ hhalf
  have hj' := hj.mono_set (Ioo_subset_Ioo_right hs.2)
  have hb : (∫ t in Ioo (s / 2) s, s / 2 * (g t / t)) ≤ ∫ t in Ioo (s / 2) s, g t := by
    apply setIntegral_mono_on (hj'.const_mul _) (hi.mono_set (Ioo_subset_Ioo_left hhalf.1.le))
      measurableSet_Ioo
    intro t ht
    rw [← mul_div_assoc, div_le_iff₀ (hhalf.1.trans ht.1), mul_comm]
    exact mul_le_mul_of_nonneg_left ht.1.le (hpos _ ⟨hhalf.1.trans ht.1, ht.2.le.trans hs.2⟩)
  rw [integral_const_mul] at hb
  rw [integral_Ioo_split hhalf.1.le hle hi, integral_Ioo_split hle hs.2 hj]
  linarith only [hb]

/-- Both contributions to the telescoping bound through any finite scale.
The coefficient four keeps the integral expression used in the modulus. -/
public theorem dyadic_tail_le (hg : AntitoneOn g (Ioc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t) (hI : IntegrableOn g (Ioo 0 1))
    (hJ : ∀ s ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun t => g t / t) (Ioo s 1))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1/2)) (k : ℕ) :
    let s := fun i : ℕ => r / 2 ^ i
    (∑ i ∈ Finset.range k, s i * (g (s i) + ∫ t in Ioo (s i) 1, g t / t)) ≤
      4 * ((∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)) := by
  intro s
  have hr₁ : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hs (i : ℕ) : s i ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hr.1 (pow_pos zero_lt_two i), (div_le_self hr.1.le (one_le_pow₀ one_le_two)).trans hr₁.2⟩
  obtain ⟨hh, hh'⟩ := dyadic_weight_series hg hpos hI hr₁
  obtain ⟨ht, ht'⟩ := dyadic_tail_series hpos hI hJ hr₁
  have h₁ := (hh.sum_le_tsum (Finset.range k)
    (fun i _ => mul_nonneg (hs i).1.le (hpos _ (hs i)))).trans hh'
  have h₂ := (ht.sum_le_tsum (Finset.range k)
    (fun i _ => mul_nonneg (hs i).1.le (tail_nonneg hpos (hs i).1))).trans ht'
  simp only [mul_add, Finset.sum_add_distrib, s]
  linarith only [h₁, h₂, mul_nonneg hr.1.le (tail_nonneg hpos hr.1)]

end SurfaceEnergies
