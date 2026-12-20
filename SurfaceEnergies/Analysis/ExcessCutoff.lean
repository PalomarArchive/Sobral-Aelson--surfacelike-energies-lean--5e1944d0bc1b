module

public import SurfaceEnergies.Frozen.LocalMinimizer
import ASU.Analysis.ZeroCutoff
import ASU.Analysis.PositivePart
import ASU.Analysis.SobolevLocality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local positive parts of the weak pair

Cut off the original pair on a neighborhood of an inner region, use the
ASU zero-trace positive part there and restrict back. The weak gradient
vanishes also on the contact level.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace SurfaceEnergies

variable {n : ℕ+} {Ω U K : Set (Point n)} {u : Point n → ℝ} {G : Point n → Point n}

/-- A smooth cutoff is identically one near the specified compact set. -/
public theorem exists_inner_cutoff (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : Point n → ℝ, ASU.test U χ ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨L, hl, hkl, hlu⟩ := exists_compact_between hK ho hs
  obtain ⟨M, hm, hlm, hmu⟩ := exists_compact_between hl ho hlu
  obtain ⟨χ, hc, _, hχ, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hl.isClosed hlm
  have hsub : tsupport χ ⊆ M := closure_minimal
    (by rw [hχ]; exact interior_subset) hm.isClosed
  refine ⟨χ, ⟨hc, hm.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hmu⟩, ?_⟩
  intro x hx
  filter_upwards [isOpen_interior.mem_nhds (hkl hx)] with y hy
  exact (he y).mp (interior_subset hy)

/-- Weak positive part with the strict superlevel gradient. -/
public theorem wp_loc_positive_part (hw : ASU.wp_loc 2 Ω u G) {k : ℝ} (hk : 0 ≤ k) :
    ASU.wp_loc 2 Ω (fun x => max (u x - k) 0) (fun x => if k < u x then G x else 0) := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  intro U hU
  obtain ⟨L, hL, hsub, hLΩ⟩ := exists_compact_between hU.2.1 hw.2.1 hU.2.2
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  have hV : ASU.interior_region (interior L) Ω :=
    ⟨isOpen_interior, hL.of_isClosed_subset isClosed_closure hcl, hcl.trans hLΩ⟩
  obtain ⟨χ, hc, he⟩ := exists_inner_cutoff hU.2.1 isOpen_interior hsub
  have hμ : volume (interior L) < ⊤ := (measure_mono interior_subset).trans_lt hL.measure_lt_top
  have h := ((hw.2.2 _ hV).mul_test_zero hμ hc).positive_part hμ hk
  apply (h.1.restrict hU.1 (subset_closure.trans hsub)).congr
  · filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
    simp only [Pi.mul_apply, (he x (subset_closure hx)).eq_of_nhds, one_mul, max_comm]
  · filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
    have he' := he x (subset_closure hx)
    have hg : gradient χ x = 0 := by rw [he'.gradient_eq]; simp
    change (if k < χ x * u x then χ x • G x + u x • gradient χ x else 0) = _
    rw [he'.eq_of_nhds, hg, one_mul, one_smul, smul_zero, add_zero]

end SurfaceEnergies
