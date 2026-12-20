module

public import SurfaceEnergies.Analysis.WeightEndpoint
public import SurfaceEnergies.Analysis.Energy
import SurfaceEnergies.Analysis.BarrierCost
import SurfaceEnergies.Analysis.BarrierComparison
import SurfaceEnergies.Frozen.HarmonicReplacementOscillationDecay

/-! # The first oscillation estimate on centered interior balls

The constants are chosen before the potential and minimizer. The weight is
chosen once, including its integral value at the outer scale.
-/

open MeasureTheory Metric Set
namespace SurfaceEnergies

private theorem oscillation_congr {n : ℕ+} {U : Set (Point n)} {G H : Point n → Point n}
    (h : G =ᵐ[volume.restrict U] H) :
    (∫ x in U, ‖G x - (volume.real U)⁻¹ • ∫ y in U, G y‖ ^ 2) =
      ∫ x in U, ‖H x - (volume.real U)⁻¹ • ∫ y in U, H y‖ ^ 2 := by
  rw [integral_congr_ae h]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The cost of the competitor controls the harmonic comparison error and
hence the smaller-scale oscillation. This step uses compact containment. -/
public theorem exists_centered_oscillation_estimate (n : ℕ+) (p : ℝ)
    (hp : 0 < p) (hp₂ : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ → ℝ, admissible_at σ p →
      ∃ w : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (w s)) ∧
        (∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ w s) ∧ AntitoneOn w (Ioc 0 1) ∧
        (let α := min (1 / p) 1
         let g := fun t : ℝ => σ ((1 : ℝ) ^ α * t ^ α) * (1 - t) ^ (n.val - 1)
         IntegrableOn g (Ioo 0 1) ∧ w 1 = (∫ t in Ioo 0 1, g t) + 1) ∧
        ∀ (Ω : Set (Point n)) (f : Point n → ℝ) (H : Point n → Point n),
          local_minimizer σ Ω f H → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x) →
          let B := fun s : ℝ => ball (0 : Point n) s
          let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, H x)
          let osc := fun s => ∫ x in B s, ‖H x - avg s‖ ^ 2
          ∀ R ∈ Ioc (0 : ℝ) 1, ASU.interior_region (B R) Ω →
            ∀ r : ℝ, 0 < r → r ≤ R →
              osc r ≤ C * ((r / R) ^ (n.val + 1) * osc R + R ^ n.val * w R) := by
  obtain ⟨D, hD, hd⟩ := harmonicReplacement_oscillation_decay n (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨K, hK, hk⟩ := exists_barrier_cost n p hp hp₂
  let C := max D (D * (2 * K))
  refine ⟨C, hD.trans_le (le_max_left _ _), ?_⟩
  intro σ hσ
  obtain ⟨w, hw, hw₁, hw₂, hw₃⟩ := hσ.exists_weight n
  refine ⟨w, hw, hw₁, hw₂, ?_, ?_⟩
  · simpa only [Real.one_rpow] using hw₃ 1 ⟨zero_lt_one, le_rfl⟩
  intro Ω f H hm hf B avg osc R hR hU r hr hrR
  obtain ⟨u, hu, hH⟩ := hm.exists_h1 hU
  have hpos : ∀ᵐ x ∂volume.restrict (B R), 0 ≤ u.val.1 x := by
    filter_upwards [hu, ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hU.2.2) hf] with x hx hp'
    exact hx ▸ hp'
  obtain ⟨G, hz, hi, hcost⟩ := hk σ hσ R hR
  have he := hm.replacement_error hσ hR.1 hU hu hH hpos hz (by
    intro x hx
    exact Real.rpow_pos_of_pos (sub_pos.mpr (by simpa only [mem_ball, dist_zero_right] using hx)) _) hi
  rw [← (hw₃ R hR).2] at hcost
  have hG : 0 ≤ ∫ x in B R, ‖G x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have herr := he.trans (show _ ≤ 2 * K * (R ^ n.val * w R) by
    linarith only [hcost, hG])
  have hdec := hd R hR.1 u r hr hrR
  have hHr : H =ᵐ[volume.restrict (B r)] u.val.2 :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hH
  have heq : ((n : ℝ) + 2 * (1 / 2)) = ((n.val + 1 : ℕ) : ℝ) := by push_cast; ring
  dsimp only at hdec
  rw [heq, Real.rpow_natCast, ← oscillation_congr hHr, ← oscillation_congr hH] at hdec
  have hosc : 0 ≤ osc R := integral_nonneg fun _ => sq_nonneg _
  have hwt := zero_le_one.trans (hw₁ R hR)
  refine hdec.trans ?_
  rw [mul_add, mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
      (pow_nonneg (div_pos hr hR.1).le _) hosc)
  · refine (mul_le_mul_of_nonneg_left herr hD.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (pow_nonneg hR.1.le _) hwt)

end SurfaceEnergies
