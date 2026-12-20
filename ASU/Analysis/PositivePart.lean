/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

public import ASU.Frozen.WpZero
import ASU.Analysis.SmoothTrace
import ASU.Analysis.ZeroClosure
import ASU.Background.STU.Analysis.LpDominatedConvergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The strict superlevel test for Lemma 4.1

A smooth scalar ramp vanishes up to the threshold and equals the affine
branch outside a shrinking interval. Its derivative also vanishes at the
threshold. Both limits preserve the zero trace. -/

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal Topology

namespace ASU

noncomputable section

/- Adapted from ASU at 93fbea6d, with the smoothing function written inline. -/

private theorem ramp_smooth : ContDiff ℝ ∞ (fun t : ℝ => t * smoothTransition t) :=
  contDiff_id.mul smoothTransition.contDiff

private theorem ramp_left {t : ℝ} (h : t ≤ 0) : (fun t : ℝ => t * smoothTransition t) t = 0 ∧ deriv (fun t : ℝ => t * smoothTransition t) t = 0 := by
  have he (s : ℝ) (hs : s ≤ 0) : (fun t : ℝ => t * smoothTransition t) s = 0 := by
    dsimp only
    rw [smoothTransition.zero_of_nonpos hs, mul_zero]
  have hm : IsLocalMin (fun t : ℝ => t * smoothTransition t) t := by
    refine .of_forall fun s => ?_
    rw [he t h]
    rcases le_total s 0 with hs | hs
    · exact (he s hs).ge
    exact mul_nonneg hs (smoothTransition.nonneg s)
  exact ⟨he t h, hm.deriv_eq_zero⟩

private theorem ramp_right {t : ℝ} (h : 1 < t) : (fun t : ℝ => t * smoothTransition t) t = t ∧ deriv (fun t : ℝ => t * smoothTransition t) t = 1 := by
  have he : (fun t : ℝ => t * smoothTransition t) =ᶠ[𝓝 t] id := by
    filter_upwards [lt_mem_nhds h] with s hs
    rw [smoothTransition.one_of_one_le hs.le, mul_one, id_eq]
  exact ⟨he.eq_of_nhds, ((hasDerivAt_id t).congr_of_eventuallyEq he).deriv⟩

private theorem ramp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv (fun t : ℝ => t * smoothTransition t) t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ramp_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, zero_le_one.trans (le_max_right _ _), fun t => ?_⟩
  rcases le_total t 0 with h | h
  · rw [(ramp_left h).2, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt t 1 with h' | h'
  · rw [← Real.norm_eq_abs]
    exact (hC t ⟨h,h'⟩).trans (le_max_left _ _)
  rw [(ramp_right h').2, abs_one]
  exact le_max_right _ _

private theorem exists_positive_ramps {k : ℝ} (hk : 0 ≤ k) :
    ∃ (Φ : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i, ContDiff ℝ ∞ (Φ i)) ∧ (∀ i, Φ i 0 = 0) ∧
      (∀ i t, |deriv (Φ i) t| ≤ C) ∧
      ∀ t, ∀ᶠ i in atTop, Φ i t = max 0 (t-k) ∧
        deriv (Φ i) t = if k < t then 1 else 0 := by
  obtain ⟨C, hC, hbound⟩ := ramp_bound
  let a : ℕ → ℝ := fun i => (i : ℝ) + 1
  have ha (i : ℕ) : 0 < a i := by unfold a; positivity
  let Φ (i : ℕ) (t : ℝ) := (a i)⁻¹ * (fun t : ℝ => t * smoothTransition t) (a i * (t-k))
  have hd (i : ℕ) (t : ℝ) : deriv (Φ i) t = deriv (fun t : ℝ => t * smoothTransition t) (a i * (t-k)) := by
    have h := (ramp_smooth.differentiable (by simp) (a i * (t-k))).hasDerivAt
    have hd := (h.comp t (((hasDerivAt_id' t).sub_const k).const_mul (a i))).const_mul (a i)⁻¹
    exact hd.deriv.trans (by rw [mul_one, mul_comm (deriv (fun t : ℝ => t * smoothTransition t) _), inv_mul_cancel_left₀ (ha i).ne'])
  refine ⟨Φ, C, hC, ?_, ?_, ?_, ?_⟩
  · intro i
    exact contDiff_const.mul (ramp_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · intro i
    have h := ramp_left (mul_nonpos_of_nonneg_of_nonpos (ha i).le (sub_nonpos.mpr hk))
    unfold Φ
    rw [h.1, mul_zero]
  · intro i t
    rw [hd]
    exact hbound _
  intro t
  rcases lt_or_ge k t with h | h
  · have ht := sub_pos.mpr h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (t-k))] with i hi
    have hl : 1 < a i * (t-k) :=
      (div_lt_iff₀ ht).mp (hi.trans_lt (lt_add_one _))
    obtain ⟨h₁,h₂⟩ := ramp_right hl
    rw [hd, h₂, ite_eq_left h, max_eq_right ht.le]
    unfold Φ
    rw [h₁, inv_mul_cancel_left₀ (ha i).ne']
    exact ⟨rfl, rfl⟩
  refine .of_forall fun i => ?_
  have ht := sub_nonpos.mpr h
  obtain ⟨h₁,h₂⟩ := ramp_left (mul_nonpos_of_nonneg_of_nonpos (ha i).le ht)
  rw [hd, h₂, ite_eq_right (not_lt.mpr h), max_eq_left ht]
  unfold Φ
  rw [h₁, mul_zero]
  exact ⟨rfl, rfl⟩

variable {n : ℕ} {p : ℝ}

/-- Domination and eventual pointwise equality suffice in each of the two norms. -/
private theorem ramp_limit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure (E n)} {f : ℕ → E n → Y} {g b : E n → Y} (hp : 0 < p)
    (hb : MemLp b (ENNReal.ofReal p) μ) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hle : ∀ i x, ‖f i x‖ ≤ ‖b x‖) (he : ∀ x, ∀ᶠ i in atTop, f i x = g x) :
    MemLp g (ENNReal.ofReal p) μ ∧
    Tendsto (fun i => eLpNorm (f i - g) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hf i).aestronglyMeasurable)
    (.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hi => hi.symm))
  have hbound (x : E n) : ‖g x‖ ≤ ‖b x‖ := by
    obtain ⟨i, hi⟩ := (he x).exists
    rw [← hi]
    exact hle i x
  refine ⟨hb.of_le hg (.of_forall hbound), ?_⟩
  refine STU.tendsto_eLpNorm_of_ae_tendsto_of_norm_bound hp
    (fun i => (hf i).aestronglyMeasurable.sub hg) (hb.const_smul (2 : ℝ))
    (fun i => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Pi.sub_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hle i x) (hbound x))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with i hi
    rw [Pi.sub_apply, hi, sub_self]

/-- The weak gradient is the original field on the strict superlevel set
and vanishes everywhere else, including the contact level. -/
public theorem wp_zero.positive_part {U : Set (E n)} {w : E n → ℝ} {W : E n → E n}
    (hw : wp_zero p U w W) (hμ : volume U < ⊤) {k : ℝ} (hk : 0 ≤ k) :
    wp_zero p U (fun x => max 0 (w x - k)) (fun x => if k < w x then W x else 0) := by
  obtain ⟨Φ, C, hC, hs, hz, hb, he⟩ := exists_positive_ramps hk
  let V := fun i x => deriv (Φ i) (w x) • W x
  have hp := zero_lt_two.trans_le hw.1.1
  have hzero : wp p U 0 0 := by
    refine ⟨hw.1.1, hw.1.2.1, MemLp.zero, MemLp.zero, ?_⟩
    intro φ _ d
    simp
  have hdiff : wp_zero p U (w - 0) (W - 0) := by simpa only [sub_zero] using hw
  have htrace (i : ℕ) : wp_zero p U (Φ i ∘ w) (V i) := by
    have h := hdiff.smooth_comp_sub hw.1 hzero hμ (hs i) (hb i)
    have hz' : Φ i ∘ (0 : E n → ℝ) = 0 := funext fun _ => hz i
    have hg : (fun x : E n => deriv (Φ i) ((0 : E n → ℝ) x) • (0 : E n → E n) x) = 0 :=
      funext fun _ => smul_zero _
    rw [hz', hg, sub_zero, sub_zero] at h
    exact h
  have hval := ramp_limit (g := fun x => max 0 (w x - k)) (f := fun i => Φ i ∘ w)
    hp (hw.1.2.2.1.const_smul C) (fun i => (htrace i).1.2.2.1) (by
      intro i x
      have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => (hs i).differentiable (by simp) y)
        (fun y _ => by rw [Real.norm_eq_abs]; exact hb i y) (mem_univ 0) (mem_univ (w x))
      simpa only [Function.comp_apply, hz, sub_zero, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg hC] using h)
    (fun x => (he (w x)).mono fun _ hi => hi.1)
  have hgrad := ramp_limit (g := fun x => if k < w x then W x else 0) (f := V)
    hp (hw.1.2.2.2.1.const_smul C) (fun i => (htrace i).1.2.2.2.1) (by
      intro i x
      unfold V
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hC, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb i _) (norm_nonneg _)) (by
      intro x
      filter_upwards [he (w x)] with i hi
      unfold V
      rw [hi.2, ite_smul, one_smul, zero_smul])
  exact wp_zero.of_tendsto htrace hval.1 hgrad.1 hval.2 hgrad.2

end
end ASU
