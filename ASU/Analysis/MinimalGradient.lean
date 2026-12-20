module

public import ASU.Frozen.E
import ASU.Analysis.PowerConvex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Minimizing sequences for the gradient energy of a replacement -/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ASU

variable {n : ℕ} {p : ℝ} {μ : Measure (E n)} {s : Set (E n → E n)}

private theorem gradient_energy_eq_lpNorm (hp : 0 < p) {F : E n → E n}
    (hF : MemLp F (ENNReal.ofReal p) μ) :
    (∫ x, ‖F x‖ ^ p ∂μ) = lpNorm F (ENNReal.ofReal p) μ ^ p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    Real.rpow_inv_rpow _ hp.ne']
  exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _

/-- Strong Lᵖ convergence preserves the gradient energy, also for a shifted field. -/
public theorem tendsto_gradient_energy (hp : 2 ≤ p) {F : ℕ → E n → E n} {H : E n → E n}
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) μ) (hH : MemLp H (ENNReal.ofReal p) μ)
    (h : Tendsto (fun i => eLpNorm (F i - H) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖F i x‖ ^ p ∂μ) atTop (𝓝 (∫ x, ‖H x‖ ^ p ∂μ)) := by
  have hp₀ := zero_lt_two.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_two.trans hp)⟩
  have ht := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF H hH).mpr h).norm.rpow_const
    (Or.inr hp₀.le)
  rw [gradient_energy_eq_lpNorm hp₀ hH, ← toReal_eLpNorm, ← Lp.norm_toLp H hH]
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [Lp.norm_toLp, toReal_eLpNorm, ← gradient_energy_eq_lpNorm hp₀ (hF i)]

private theorem midpoint_gradient_energy (hp : 2 ≤ p) {F G : E n → E n}
    (hF : MemLp F (ENNReal.ofReal p) μ) (hG : MemLp G (ENNReal.ofReal p) μ) :
    (∫ x, ‖(1 / 2 : ℝ) • (F x + G x)‖ ^ p ∂μ) +
      ((1 / 2 : ℝ) * lpNorm (F - G) (ENNReal.ofReal p) μ) ^ p ≤
      ((∫ x, ‖F x‖ ^ p ∂μ) + (∫ x, ‖G x‖ ^ p ∂μ)) / 2 := by
  have hp₀ := zero_lt_two.trans_le hp
  have hI {H : E n → E n} (hH : MemLp H (ENNReal.ofReal p) μ) :
      Integrable (fun x => ‖H x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using
      hH.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  have hM := hI ((hF.add hG).const_smul (1 / 2 : ℝ))
  have hD := (hF.sub hG).const_smul (1 / 2 : ℝ)
  have hi := integral_mono (hM.add (hI hD)) (((hI hF).add (hI hG)).div_const 2)
    (fun x => power_midpoint hp (F x) (G x))
  rw [integral_add' hM (hI hD), integral_div, integral_add' (hI hF) (hI hG),
    gradient_energy_eq_lpNorm hp₀ hD, lpNorm_const_smul, coe_nnnorm,
    Real.norm_of_nonneg one_half_pos.le] at hi
  exact hi

/-- A nonempty family of Lᵖ fields closed under midpoints has a Cauchy minimizing sequence.
Every strong limit of this sequence has energy at most that of each field in the family. -/
public theorem exists_minimal_gradient (hp : 2 ≤ p) (hs : s.Nonempty)
    (hlp : ∀ G ∈ s, MemLp G (ENNReal.ofReal p) μ)
    (hmid : ∀ F ∈ s, ∀ G ∈ s, (fun x => (1 / 2 : ℝ) • (F x + G x)) ∈ s) :
    ∃ F : ℕ → E n → E n, (∀ i, F i ∈ s) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        eLpNorm (F i - F j) (ENNReal.ofReal p) μ < ε) ∧
      (∀ G ∈ s, ∀ H : E n → E n, MemLp H (ENNReal.ofReal p) μ →
        Tendsto (fun i => eLpNorm (F i - H) (ENNReal.ofReal p) μ) atTop (𝓝 0) →
        (∫ x, ‖H x‖ ^ p ∂μ) ≤ ∫ x, ‖G x‖ ^ p ∂μ) := by
  let J (F : E n → E n) := ∫ x, ‖F x‖ ^ p ∂μ
  have hb : BddBelow (J '' s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hmin (G : E n → E n) (hG : G ∈ s) : sInf (J '' s) ≤ J G :=
    csInf_le hb (mem_image_of_mem J hG)
  obtain ⟨a, _, ha, ha'⟩ := exists_seq_tendsto_sInf (hs.image J) hb
  choose F hF haF using ha'
  have ht : Tendsto (fun i => J (F i)) atTop (𝓝 (sInf (J '' s))) :=
    ha.congr' (Eventually.of_forall fun i => (haF i).symm)
  have hf (i : ℕ) := hlp _ (hF i)
  refine ⟨F, hF, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    have hδ' : δ ≠ ⊤ := (hδε.trans_le le_top).ne
    have hpos := mul_pos one_half_pos (ENNReal.toReal_pos hδ.ne' hδ')
    have he := Real.rpow_pos_of_pos hpos p
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (ht.eventually (Iio_mem_nhds (lt_add_of_pos_right (sInf (J '' s)) he)))
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hM := hmin _ (hmid _ (hF i) _ (hF j))
    have hJ : J (fun x => (1 / 2 : ℝ) • (F i x + F j x)) +
        ((1 / 2 : ℝ) * lpNorm (F i - F j) (ENNReal.ofReal p) μ) ^ p ≤
        (J (F i) + J (F j)) / 2 :=
      midpoint_gradient_energy hp (hf i) (hf j)
    have hdiff : (1 / 2 : ℝ) * lpNorm (F i - F j) (ENNReal.ofReal p) μ <
        (1 / 2 : ℝ) * δ.toReal := by
      apply (Real.rpow_lt_rpow_iff (mul_nonneg one_half_pos.le lpNorm_nonneg)
        hpos.le (zero_lt_two.trans_le hp)).mp
      linarith only [hM, hJ, mem_Iio.mp (hN i hi), mem_Iio.mp (hN j hj)]
    refine lt_of_le_of_lt ?_ hδε
    rw [← ofReal_lpNorm ((hf i).sub (hf j)), ← ENNReal.ofReal_toReal hδ']
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hdiff.le one_half_pos)
  · intro G hG H hH hlim
    exact (tendsto_nhds_unique (tendsto_gradient_energy hp hf hH hlim) ht).trans_le (hmin G hG)

end ASU
