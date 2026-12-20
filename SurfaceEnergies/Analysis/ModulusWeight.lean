module

public import SurfaceEnergies.Analysis.Modulus
public import SurfaceEnergies.Supporting.WeightLeBracket
import SurfaceEnergies.Analysis.WeightMonotone
import SurfaceEnergies.Analysis.WeightMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the oscillation weight to the four-term modulus

After applying (3.4) the two error integrals have powers α − 1 and α − 2.
The latter produces the logarithmic correction when α = 1.
-/

open MeasureTheory Set
namespace SurfaceEnergies

variable {p r α : ℝ} {σ : ℝ → ℝ} {n : ℕ+}

private theorem sqrt_weight_le {t w b : ℝ} (hα : 0 < α) (ht : 0 < t) (hb : 0 ≤ b)
    (hw : w ≤ 1 / α * t⁻¹ * b + t ^ (2 * α - 2)) :
    Real.sqrt w ≤ Real.sqrt (1 / α) * (Real.sqrt b / Real.sqrt t) + t ^ (α - 1) := by
  have hx := mul_nonneg (Real.sqrt_nonneg (1 / α))
    (div_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg t))
  have hy := Real.rpow_nonneg ht.le (α - 1)
  have he : (t ^ (α - 1)) ^ 2 = t ^ (2 * α - 2) := by
    rw [← Real.rpow_mul_natCast ht.le, Nat.cast_ofNat]
    congr 1
    ring
  have he' : (Real.sqrt (1 / α) * (Real.sqrt b / Real.sqrt t)) ^ 2 = 1 / α * t⁻¹ * b := by
    rw [mul_pow, div_pow, Real.sq_sqrt (one_div_pos.mpr hα).le, Real.sq_sqrt hb,
      Real.sq_sqrt ht.le]
    ring
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hx hy, hw.trans ?_⟩
  rw [add_sq, he', he]
  exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hx) hy)) _

private theorem sqrt_weight_le_of_bracket {t w b : ℝ} (h : admissible_at σ p)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : has_weight n σ p t w)
    (hb : has_bracket σ p (t ^ min (1 / p) 1) b) :
    let α := min (1 / p) 1
    Real.sqrt w ≤ Real.sqrt (1 / α) * (Real.sqrt b / Real.sqrt t) + t ^ (α - 1) := by
  obtain ⟨_, _, hw', hb', hle⟩ := weight_le_bracket n p σ h t ht
  rw [hw'.unique hw, hb'.unique hb] at hle
  exact sqrt_weight_le (lt_min (one_div_pos.mpr h.1) zero_lt_one) ht.1 (hb.nonneg h) hle

private theorem modulus_head_error (ha : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1)) (Ioo 0 r) ∧
    (∫ t in Ioo (0 : ℝ) r, t ^ (α - 1)) = (1 / α) * r ^ α := by
  have h : -1 < α - 1 := by linarith only [ha]
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) h
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl h), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
  ring

/-- The head is integrable all the way to one. On the tail the additional
factor 1/t is bounded by 1/r. Values outside the unit interval are irrelevant. -/
public theorem admissible_at.integrable_weight_modulus (h : admissible_at σ p)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Ioo (0 : ℝ) 1, has_weight n σ p t (w t))
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    let g := fun t => Real.sqrt (w t)
    IntegrableOn g (Ioo 0 r) ∧ IntegrableOn (fun t => g t / t) (Ioo r 1) := by
  intro g
  let α := min (1 / p) 1
  let I := Ioo (0 : ℝ) 1
  have ha : 0 < α := lt_min (one_div_pos.mpr h.1) zero_lt_one
  obtain ⟨_, _, _, _, S, hS, hF, _, _⟩ :=
    h.exists_modulus (r := 1) ⟨zero_lt_one, le_rfl⟩
  have hm : Measurable (I.indicator g) := by
    apply measurable_of_restrict_of_restrict_compl (s := I) measurableSet_Ioo
    · apply Antitone.measurable
      intro x y hxy
      change I.indicator g y ≤ I.indicator g x
      rw [indicator_of_mem x.property, indicator_of_mem y.property]
      exact Real.sqrt_le_sqrt ((hw _ x.property).antitone h (hw _ y.property) hxy)
    · have he : Iᶜ.domRestrict (I.indicator g) = fun _ => 0 := by
        funext t
        exact indicator_of_notMem t.property g
      rw [he]
      exact measurable_const
  have hi := (Integrable.const_mul hF (Real.sqrt (1 / α))).add
    (modulus_head_error ha zero_lt_one).1
  have hg : IntegrableOn g I := by
    have he : EqOn (I.indicator g) g I := fun _ ht => indicator_of_mem ht g
    refine ((integrableOn_Ioo_of_le hi hm ?_).1.congr_fun he measurableSet_Ioo)
    intro t ht
    rw [he ht]
    exact ⟨Real.sqrt_nonneg _, sqrt_weight_le_of_bracket h ht (hw t ht) (hS t ht).1⟩
  refine ⟨hg.mono_set (Ioo_subset_Ioo_right hr.2), ?_⟩
  simp only [div_eq_mul_inv]
  apply Integrable.mul_bdd (c := r⁻¹) (hg.mono_set (Ioo_subset_Ioo_left hr.1.le))
    measurable_id.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ‖t⁻¹‖ ≤ r⁻¹
  rw [Real.norm_of_nonneg (inv_pos.mpr (hr.1.trans ht.1)).le]
  exact inv_anti₀ hr.1 ht.1.le

private theorem modulus_tail_error (ha : α ≤ 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ => t ^ (α - 2)) (Ioo r 1) ∧
    r * (∫ t in Ioo r 1, t ^ (α - 2)) ≤ 1 / (1 - α) * r ^ α + r * Real.log r⁻¹ := by
  have hn : (0 : ℝ) ∉ uIcc r 1 := by
    rw [uIcc_of_le hr.2]
    exact fun ht => hr.1.not_ge ht.1
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (α - 2)) volume r 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hn)
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2]
  rcases ha.eq_or_lt with rfl | ha
  · simp_rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
    rw [integral_inv_of_pos hr.1 zero_lt_one, sub_self, div_zero, zero_mul, zero_add, one_div]
  have hlog : 0 ≤ Real.log r⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hr.1.le hlog)
  rw [integral_rpow (Or.inr ⟨by linarith only [ha], hn⟩), show α - 2 + 1 = α - 1 by ring,
    Real.one_rpow, show (1 - r ^ (α - 1)) / (α - 1) = (r ^ (α - 1) - 1) / (1 - α) by
      rw [← neg_sub α 1, div_neg, ← neg_div, neg_sub]]
  calc
    _ ≤ r * (r ^ (α - 1) / (1 - α)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr ha.le)) hr.1.le
    _ = _ := by
      rw [Real.rpow_sub_one hr.1.ne', ← mul_div_assoc, mul_div_cancel₀ _ hr.1.ne']
      ring

private theorem integral_le_linear_combination {a b : ℝ} {f g u : ℝ → ℝ} {k : ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b))
    (hu : IntegrableOn u (Ioo a b)) (hle : ∀ t ∈ Ioo a b, f t ≤ k * g t + u t) :
    (∫ t in Ioo a b, f t) ≤ k * (∫ t in Ioo a b, g t) + ∫ t in Ioo a b, u t := by
  have hk := Integrable.const_mul hg k
  have h := setIntegral_mono_on hf (hk.add hu) measurableSet_Ioo hle
  simp only [Pi.add_apply, integral_add hk hu, integral_const_mul] at h
  exact h

private theorem combine_modulus_bounds {F G X Y u v k A B C : ℝ}
    (hr : 0 < r) (hF : 0 ≤ F) (hG : 0 ≤ G) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : k ≤ C) (hAB : A + B ≤ C) (hC : 1 ≤ C)
    (hx : X ≤ k * F + A * u) (hy : r * Y ≤ r * (k * G) + (B * u + v)) :
    X + r * Y ≤ C * (F + r * G + u + v) := by
  calc
    _ ≤ k * F + A * u + (r * (k * G) + (B * u + v)) := add_le_add hx hy
    _ = k * (F + r * G) + (A + B) * u + 1 * v := by ring
    _ ≤ _ := by
      rw [mul_add C, mul_add C]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hk (add_nonneg hF (mul_nonneg hr.le hG)))
        (mul_le_mul_of_nonneg_right hAB hu)) (mul_le_mul_of_nonneg_right hC hv)

/-- The comparison constant is independent of the dimension,
the admissible potential and the radius. -/
public theorem exists_weight_modulus_bound (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (σ : ℝ → ℝ), admissible_at σ p →
      ∀ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s) ∧ 1 ≤ w s) →
      ∀ r ∈ Ioc (0 : ℝ) 1, let g := fun t => Real.sqrt (w t)
      IntegrableOn g (Ioo 0 r) → IntegrableOn (fun t => g t / t) (Ioo r 1) →
      ∃ m, has_modulus σ p r m ∧
        (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t) ≤ C * m := by
  let α := min (1 / p) 1
  have ha₂ : 1 / 2 < α := lt_min (div_lt_div_of_pos_left zero_lt_one hp hp₂)
    (half_lt_self zero_lt_one)
  have ha := (half_pos zero_lt_one).trans ha₂
  have ha' : α ≤ 1 := min_le_right _ _
  let k := Real.sqrt (1 / α)
  let C := max (max k (1 / α + 1 / (1 - α))) 1
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro n σ h w hw r hr g hi hj
  obtain ⟨m, hm⟩ := h.exists_modulus hr
  refine ⟨m, hm, ?_⟩
  obtain ⟨_, _, _, S, hS, hF, hG, he⟩ := hm
  let F := fun t : ℝ => Real.sqrt (S t) / Real.sqrt t
  let G := fun t : ℝ => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g t ≤ k * F t + t ^ (α - 1) :=
    sqrt_weight_le_of_bracket h ht (hw t ht).1 (hS t ht).1
  obtain ⟨hfi, hfv⟩ := modulus_head_error ha hr.1
  obtain ⟨hgi, hgv⟩ := modulus_tail_error ha' hr
  have hx := integral_le_linear_combination hi hF hfi
    (fun t ht => hpoint t (Ioo_subset_Ioo_right hr.2 ht))
  rw [hfv] at hx
  have hy := integral_le_linear_combination (k := k) hj hG hgi (by
    intro t ht
    have ht0 := hr.1.trans ht.1
    have hle := div_le_div_of_nonneg_right (hpoint t ⟨ht0, ht.2⟩) ht0.le
    rw [add_div, mul_div_assoc] at hle
    have hdiv : F t / t = G t := by
      dsimp only [F, G]
      rw [div_div, Real.sqrt_eq_rpow t,
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [hdiv, ← Real.rpow_sub_one ht0.ne', show α - 1 - 1 = α - 2 by ring] at hle
    exact hle)
  have hy' := mul_le_mul_of_nonneg_left hy hr.1.le
  rw [mul_add] at hy'
  have hy'' := hy'.trans (add_le_add_right hgv _)
  have hF0 : 0 ≤ ∫ t in Ioo 0 r, F t := setIntegral_nonneg measurableSet_Ioo
    fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hG0 : 0 ≤ ∫ t in Ioo r 1, G t := setIntegral_nonneg measurableSet_Ioo
    fun _ ht => div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hr.1.trans ht.1).le _)
  have hlog : 0 ≤ Real.log r⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  rw [he]
  exact combine_modulus_bounds hr.1 hF0 hG0 (Real.rpow_nonneg hr.1.le α)
    (mul_nonneg hr.1.le hlog) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) hC hx hy''

/-- The comparison including integrability and uniqueness of the nonnegative modulus.
No measurability assumption on the extension of w outside (0,1) is needed. -/
public theorem exists_weight_modulus_comparison (p : ℝ) (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (σ : ℝ → ℝ), admissible_at σ p →
      ∀ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s) ∧ 1 ≤ w s) →
      ∀ r ∈ Ioc (0 : ℝ) 1, let g := fun t => Real.sqrt (w t)
      ∃! m, has_modulus σ p r m ∧ 0 ≤ m ∧
        (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t) ≤ C * m := by
  obtain ⟨C, hC, H⟩ := exists_weight_modulus_bound p hp hp₂
  refine ⟨C, hC, ?_⟩
  intro n σ h w hw r hr g
  obtain ⟨hi, hj⟩ := h.integrable_weight_modulus (w := w) (n := n) (fun t ht => (hw t ht).1) hr
  obtain ⟨m, hm, hle⟩ := H n σ h w hw r hr hi hj
  exact ⟨m, ⟨hm, hm.nonneg, hle⟩, fun _ h' => h'.1.unique hm⟩

end SurfaceEnergies
