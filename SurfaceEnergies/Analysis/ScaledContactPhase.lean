module

public import SurfaceEnergies.Analysis.ScaledContactTrace
public import SurfaceEnergies.Analysis.SmoothPhaseVariation
public import SurfaceEnergies.Frozen.LogPotential
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ASU.Analysis.SobolevLocality

/-! # Identification of the weak Laplacian away from the cutoff -/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {D Ω : Set (Point n)} {f S F : Point n → ℝ}
  {G : Point n → Point n} {H : Fin n → Point n → Point n} {a d : ℝ}

private theorem ae_eq_of_phase_test (ho : IsOpen D)
    (hs : MemLp S 2 (volume.restrict D)) (hf : ContinuousOn F D)
    (he : ∀ φ, is_test D φ → (∫ x in D, S x * φ x) = ∫ x in D, F x * φ x) :
    ∀ᵐ x ∂volume, x ∈ D → S x = F x := by
  have h₁ := hs.locallyIntegrable one_le_two
  have hl := locallyIntegrableOn_of_locallyIntegrable_restrict h₁
  have hz : ∀ᵐ x ∂volume, x ∈ D → S x - F x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hl.sub (hf.locallyIntegrableOn ho.measurableSet))
    intro φ hφ hc ht
    have hi : IntegrableOn (fun x => φ x * F x) D := by
      have hsub : Function.support (fun x => φ x * F x) ⊆ tsupport φ :=
        fun _ hx => subset_tsupport _ fun h => hx (mul_eq_zero_of_left h _)
      exact ((integrableOn_iff_integrable_of_support_subset hsub).mp
        ((hφ.continuous.continuousOn.mul (hf.mono ht)).integrableOn_compact hc)).integrableOn
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun x hx => by
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (ht h)), zero_smul])]
    have hi' : IntegrableOn (fun x => φ x * S x) D :=
      h₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub hi' hi, sub_eq_zero]
    simpa only [mul_comm] using he φ ⟨hφ, hc, ht⟩
  exact hz.mono fun _ hx hm => sub_eq_zero.mp (hx hm)

private theorem scaled_log_smooth (ha : 0 < a) (d : ℝ) {t : ℝ}
    (ht : 0 < t) (hne : a * t ≠ 1) :
    let V := fun v => -(if a * v < 1 then d / v else 0)
    ContinuousAt V t ∧ HasDerivAt (fun v => d * logPotential (a * v)) (V t) t := by
  intro V
  have hm : ContinuousAt (fun x => a * x) t := continuousAt_const.mul continuousAt_id
  rcases lt_or_gt_of_ne hne with h | h
  · have he : ∀ᶠ x in 𝓝 t, 0 < x ∧ a * x < 1 :=
      (lt_mem_nhds ht).and (hm.eventually (gt_mem_nhds h))
    constructor
    · refine ((continuousAt_const (y := d)).div continuousAt_id ht.ne').neg.congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      simp only [V, ite_eq_left hx.2, Pi.neg_apply, Pi.div_apply, id_eq]
    · unfold V
      rw [ite_eq_left h, div_eq_mul_inv, ← mul_neg]
      refine (((Real.hasDerivAt_log ht.ne').const_add (Real.log a)).neg.const_mul d).congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      rw [logPotential, ite_eq_left ⟨mul_pos ha hx.1, hx.2⟩, Real.log_inv,
        Real.log_mul ha.ne' hx.1.ne', Pi.neg_apply]
  · have he : ∀ᶠ x in 𝓝 t, 1 < a * x := hm.eventually (lt_mem_nhds h)
    constructor
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      simp only [V, ite_eq_right hx.not_gt, neg_zero]
    · unfold V
      rw [ite_eq_right h.not_gt, neg_zero]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      rw [logPotential, ite_eq_right (fun hv => hx.not_gt hv.2), mul_zero]

/-- On the two smooth phases the trace is the classical derivative of
the scaled potential evaluated along the solution. -/
public theorem local_minimizer.scaled_trace_off_contact
    (h : local_minimizer (fun t => d * logPotential (a * t)) Ω f G)
    (ha : 0 < a) (hsub : D ⊆ Ω) (hc : ContinuousOn f D)
    (hp : ∀ x ∈ D, 0 < f x) (ho : IsOpen D)
    (hH : ∀ i, ASU.wp 2 D (fun x => G x i) (H i)) :
    ∀ᵐ x ∂volume, x ∈ D → a * f x ≠ 1 →
      (∑ i, H i x i) = -(if a * f x < 1 then d / f x else 0) := by
  let I := Ioi (0 : ℝ) ∩ {t | a * t ≠ 1}
  let P := D ∩ f ⁻¹' I
  let V := fun t => -(if a * t < 1 then d / t else 0)
  have hI : IsOpen I :=
    isOpen_Ioi.inter (isOpen_ne_fun (continuous_const.mul continuous_id) continuous_const)
  have hP : IsOpen P := hc.isOpen_inter_preimage ho hI
  have hs : P ⊆ D := inter_subset_left
  have hm : MapsTo f P I := fun _ hx => hx.2
  have hv : ContinuousOn V I :=
    fun _ hx => (scaled_log_smooth ha d hx.1 hx.2).1.continuousWithinAt
  have h' (i) := (hH i).restrict hP hs
  have ht : MemLp (fun x => ∑ i, H i x i) 2 (volume.restrict P) :=
    memLp_finsetSum (f := fun i x => H i x i) Finset.univ (fun i _ => weak_diagonal_memLp h' i)
  have he : ∀ φ, is_test P φ →
      (∫ x in P, (∑ i, H i x i) * φ x) = ∫ x in P, V (f x) * φ x := by
    intro φ hφ
    rw [weak_trace_integral h' hφ, h.first_variation hP (hs.trans hsub)
      (hc.mono hs) hI hm hv (fun _ hx => (scaled_log_smooth ha d hx.1 hx.2).2) hφ, neg_neg]
  have heq := ae_eq_of_phase_test hP ht (hv.comp' (hc.mono hs) hm) he
  exact heq.mono fun x hx hd hne => hx ⟨hd, hp x hd, hne⟩

end SurfaceEnergies
