module

public import SurfaceEnergies.Analysis.ExcessLayer
import SurfaceEnergies.Analysis.LogLaplacian
import ASU.Analysis.EulerVariation
import ASU.Analysis.SobolevLocality
import ASU.Background.STU.Analysis.L2InnerPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Subharmonicity of the excess for a continuous log minimizer

Pass to the limit in the thin-layer tests above the cutoff. For each
fixed point in the open superlevel set the multiplier is eventually one.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U : Set (Point n)} {u φ : Point n → ℝ} {G : Point n → Point n}

private theorem excess_limit_of_layer_tests {V : Set (Point n)} {F : Point n → ℝ}
    (ho : IsOpen V) (hv : ∀ x ∈ V, 1 < u x) (hi : IntegrableOn F V)
    (h : ∀ d : ℝ, 0 < d →
      let q := fun x => max (u x - (1 + d)) 0 - max (u x - (1 + 2*d)) 0
      IntegrableOn (fun x => q x * F x) V ∧ (∫ x in V, q x * F x) ≤ 0) :
    (∫ x in V, F x) ≤ 0 := by
  let δ := fun i : ℕ => 1 / (i + 1 : ℝ)
  have hd (i : ℕ) : 0 < δ i := by unfold δ; positivity
  let q := fun i x => max (u x - (1 + δ i)) 0 - max (u x - (1 + 2*δ i)) 0
  let Ψ := fun i x => (δ i)⁻¹ * (q i x * F x)
  have hs (i : ℕ) : IntegrableOn (Ψ i) V ∧ (∫ x in V, Ψ i x) ≤ 0 := by
    obtain ⟨hiq, hb⟩ := h _ (hd i)
    refine ⟨hiq.const_mul (δ i)⁻¹, ?_⟩
    unfold Ψ
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hd i)).le hb
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun i => ∫ x in V, Ψ i x) atTop (𝓝 (∫ x in V, F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun i => (hs i).1.aestronglyMeasurable) hi.norm ?_ ?_
    · intro i
      refine .of_forall fun x => ?_
      have hb : 0 ≤ q i x ∧ q i x ≤ δ i :=
        ⟨(excess_layer_bounds (hd i) (u x)).1, (excess_layer_bounds (hd i) (u x)).2.1⟩
      unfold Ψ
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.mpr (hd i)).le,
        Real.norm_of_nonneg hb.1, ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) ((inv_mul_le_iff₀ (hd i)).mpr
        (by rw [mul_one]; exact hb.2))
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hx' : 1 < u x := hv x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htδ.eventually (gt_mem_nhds
      (by linarith : 0 < (u x - 1) / 2))] with i hi
    have hq : q i x = δ i := (excess_layer_bounds (hd i) (u x)).2.2 (by linarith)
    unfold Ψ
    rw [hq, inv_mul_cancel_left₀ (hd i).ne']
  exact le_of_tendsto hlim (.of_forall fun i => (hs i).2)

private theorem integrable_flux (h : ASU.wp 2 U u G) (ht : ASU.test U φ) :
    IntegrableOn (fun x => ⟪G x, gradient φ x⟫) U := by
  have hG := h.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  exact STU.integrable_inner_of_memLp_two hG (ht.memLp_gradient 2)

private theorem excess_limit
    (h : local_minimizer logPotential Ω u G) (hc : ContinuousOn u Ω)
    (hU : ASU.interior_region U Ω) (ht : is_test U φ) (hp : ∀ x ∈ U, 0 ≤ φ x) :
    (∫ x in U ∩ {x | 1 < u x}, ⟪G x, gradient φ x⟫) ≤ 0 := by
  let V := U ∩ {x | 1 < u x}
  let F := fun x => ⟪G x, gradient φ x⟫
  have ho : IsOpen V := (hc.mono hU.subset).isOpen_inter_preimage hU.1 isOpen_Ioi
  have hi : IntegrableOn F V :=
    (integrable_flux (h.1.2.2 U hU) ht).mono_set inter_subset_left
  exact excess_limit_of_layer_tests (u := u) (F := F) ho (fun x hx => hx.2) hi
    (fun _ hd => h.excess_layer_flux hc hU ht hp hi hd)

private theorem excess_integral_eq (hΩ : IsOpen Ω)
    (hU : ASU.interior_region U Ω) (ht : is_test U φ) (hc : ContinuousOn u Ω) :
    (∫ x in Ω, ⟪if 1 < u x then G x else 0, gradient φ x⟫) =
      (∫ x in U ∩ {x | 1 < u x}, ⟪G x, gradient φ x⟫) := by
  let V := U ∩ {x | 1 < u x}
  let F := fun x => ⟪G x, gradient φ x⟫
  have ho : IsOpen V := (hc.mono hU.subset).isOpen_inter_preimage hU.1 isOpen_Ioi
  have hsub : V ⊆ Ω := inter_subset_left.trans hU.subset
  calc
    _ = ∫ x in Ω, V.indicator F x := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro x _
      dsimp only
      by_cases hx : x ∈ U
      · by_cases hu : 1 < u x
        · rw [ite_eq_left hu, indicator_of_mem (show x ∈ V from ⟨hx, hu⟩)]
        · rw [ite_eq_right hu, inner_zero_left,
            indicator_of_notMem (show x ∉ V from fun hm => hu hm.2)]
      · have hg : gradient φ x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hm => hx (ht.2.2 hm)), map_zero]
        rw [hg, inner_zero_right, indicator_of_notMem (show x ∉ V from fun hm => hx hm.1)]
    _ = _ := by rw [setIntegral_indicator ho.measurableSet, inter_eq_self_of_subset_right hsub]

/-- The truncation above one is distributionally subharmonic. -/
public theorem local_minimizer.excess_subharmonic
    (h : local_minimizer logPotential Ω u G) (hc : ContinuousOn u Ω)
    (ht : is_test Ω φ) (hp : ∀ x ∈ Ω, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, max (u x - 1) 0 *
      (∑ i : Fin n, gradient (fun t => gradient φ t i) x i) := by
  obtain ⟨K, hK, ht', hsub⟩ := exists_compact_between ht.2.1 h.1.2.1 ht.2.2
  let U := interior K
  have hcl : closure U ⊆ K := closure_minimal interior_subset hK.isClosed
  have hU : ASU.interior_region U Ω :=
    ⟨isOpen_interior, hK.of_isClosed_subset isClosed_closure hcl, hcl.trans hsub⟩
  have huφ : is_test U φ := ⟨ht.1, ht.2.1, ht'⟩
  have hw := wp_loc_positive_part h.1 zero_le_one
  rw [integral_mul_laplacian_of_wp_loc hw h.1.2.1 Subset.rfl ht, neg_nonneg,
    excess_integral_eq h.1.2.1 hU huφ hc]
  exact excess_limit h hc hU huφ fun x hx => hp x (hU.subset hx)

end SurfaceEnergies
