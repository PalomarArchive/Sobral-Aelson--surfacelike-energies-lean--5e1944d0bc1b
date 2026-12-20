module

public import ASU.Frozen.Replacement
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # ASU. Zero-trace tests for the shifted equation -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)}

/-- The norm of the flux is the (p − 1)-st power of the field norm, even at p = 2. -/
private theorem flux_memLp_conj {μ : Measure (E n)} {A : E n → E n} (hp : 2 ≤ p)
    (hA : MemLp A (ENNReal.ofReal p) μ) :
    MemLp (fun x => ‖A x‖ ^ (p - 2) • A x) (ENNReal.ofReal p.conjExponent) μ := by
  have hp₁ := sub_pos.mpr (one_lt_two.trans_le hp)
  have hm := hA.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun x => ‖A x‖ ^ (p - 2) • A x) μ :=
    (hm.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.smul hm
  have heq (x : E n) : ‖‖A x‖ ^ (p - 2) • A x‖ = ‖A x‖ ^ (p - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      show p - 1 = p - 2 + 1 by ring,
      Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hp) zero_le_one, Real.rpow_one]
  rw [← memLp_norm_iff hm', Real.conjExponent, ENNReal.ofReal_div_of_pos hp₁]
  simpa only [heq, ENNReal.toReal_ofReal hp₁.le] using
    hA.norm_rpow_div (ENNReal.ofReal (p - 1))

/-- Hölder controls both integrability and the integral of the scalar product. -/
private theorem flux_pairing_bound {μ : Measure (E n)} {r s : ℝ≥0∞} [r.HolderConjugate s]
    {F V : E n → E n} (hF : MemLp F r μ) (hV : MemLp V s μ) :
    Integrable (fun x => ⟪F x, V x⟫) μ ∧
      ‖∫ x, ⟪F x, V x⟫ ∂μ‖ₑ ≤ eLpNorm F r μ * eLpNorm V s μ := by
  have he : eLpNorm (fun x => ⟪F x, V x⟫) 1 μ ≤ eLpNorm F r μ * eLpNorm V s μ := by
    have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := r) (q := s) (r := 1)
      (fun u v : E n => ⟪u, v⟫) 1 (continuous_fst.inner continuous_snd)
      hF.aestronglyMeasurable hV.aestronglyMeasurable (.of_forall fun x => by
        rw [NNReal.coe_one, one_mul]
        exact norm_inner_le_norm _ _)
    simpa only [ENNReal.coe_one, one_mul] using hb
  have hi : Integrable (fun x => ⟪F x, V x⟫) μ :=
    memLp_one_iff_integrable.mp (memLp_iff.mpr
      (he.trans_lt (ENNReal.mul_lt_top hF.eLpNorm_lt_top hV.eLpNorm_lt_top)))
  rw [eLpNorm_one_eq_lintegral_enorm hi.1] at he
  exact ⟨hi, (enorm_integral_le_lintegral_enorm _).trans he⟩

/-- Passing from compactly supported smooth tests to zero-trace pairs by norm approximation. -/
private theorem flux_test_zero {r : ℝ≥0∞} [r.HolderConjugate (ENNReal.ofReal p)]
    {F W : E n → E n} {w : E n → ℝ} (hF : MemLp F r (volume.restrict U))
    (htest : ∀ φ, test U φ → (∫ x in U, ⟪F x, gradient φ x⟫) = 0)
    (hz : wp_zero p U w W) :
    IntegrableOn (fun x => ⟪F x, W x⟫) U ∧ (∫ x in U, ⟪F x, W x⟫) = 0 := by
  have hW := hz.1.2.2.2.1
  have hI := (flux_pairing_bound hF hW).1
  refine ⟨hI, enorm_eq_zero.mp (nonpos_iff_eq_zero.mp ?_)⟩
  have hlim : Tendsto (fun ε : ℝ => eLpNorm F r (volume.restrict U) * ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousWithinAt
        (x := (0 : ℝ)) (s := Ioi 0)) (.inr hF.eLpNorm_ne_top)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  obtain ⟨φ, hφ, _, herr⟩ := hz.2 ε hε
  have hd : MemLp (W - gradient φ) (ENNReal.ofReal p) (volume.restrict U) :=
    memLp_iff.mpr (herr.trans ENNReal.ofReal_lt_top)
  have hg := hW.sub hd
  rw [sub_sub_cancel] at hg
  have hbound := (flux_pairing_bound hF hd).2
  simp only [Pi.sub_apply, inner_sub_right, integral_sub hI (flux_pairing_bound hF hg).1,
    htest φ hφ, sub_zero] at hbound
  exact hbound.trans (mul_le_mul_right herr.le _)

/-- Test the shifted replacement equation by a zero-trace pair. -/
public theorem replacement.test_zero {q : E n} {ψ h w : E n → ℝ} {P H W : E n → E n}
    (hr : replacement p q U ψ P h H) (hμ : volume U ≠ ⊤) (hz : wp_zero p U w W) :
    IntegrableOn (fun x => ‖H x + q‖ ^ (p - 2) * ⟪H x + q, W x⟫) U ∧
      (∫ x in U, ‖H x + q‖ ^ (p - 2) * ⟪H x + q, W x⟫) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hμ
  have hconj : (ENNReal.ofReal p.conjExponent).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hr.1.1)).symm.ennrealOfReal
  have hA : MemLp (fun x => H x + q) (ENNReal.ofReal p) (volume.restrict U) :=
    hr.1.2.2.2.1.add (memLp_const q)
  have hF := flux_memLp_conj hr.1.1 hA
  have ht : ∀ φ, test U φ →
      (∫ x in U, ⟪‖H x + q‖ ^ (p - 2) • (H x + q), gradient φ x⟫) = 0 := by
    simpa only [real_inner_smul_left] using hr.2.2
  simpa only [real_inner_smul_left] using flux_test_zero hF ht hz

end ASU
