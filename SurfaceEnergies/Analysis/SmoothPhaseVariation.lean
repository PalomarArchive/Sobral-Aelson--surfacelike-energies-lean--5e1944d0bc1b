module

public import SurfaceEnergies.Analysis.EnergyVariation
import ASU.Analysis.SobolevLocality
import ASU.Analysis.EulerVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # First variation in an open phase

The support of a test is inside a compact subset of the phase. On a slightly
larger testing region both signs of the variation stay in the same smooth
part of the potential for one common interval of parameters. -/

open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {Ω P U : Set (Point n)} {u φ : Point n → ℝ}
  {G : Point n → Point n} {I : Set ℝ} {σ D : ℝ → ℝ}

private theorem exists_phase_variation (hU : ASU.interior_region U P) (ho : IsOpen P)
    (hu : ContinuousOn u P) (hφ : Continuous φ) (hI : IsOpen I) (hm : MapsTo u P I) :
    ∃ T : Set ℝ, T ∈ 𝓝 0 ∧ IsCompact T ∧
      ∀ t ∈ T, ∀ x ∈ closure U, u x + t * φ x ∈ I := by
  let W : Set (ℝ × Point n) := univ ×ˢ P
  let v : ℝ × Point n → ℝ := fun p => u p.2 + p.1 * φ p.2
  have hc : ContinuousOn v W :=
    (hu.comp' continuous_snd.continuousOn (fun _ h => h.2)).add
      (continuous_fst.mul (hφ.comp continuous_snd)).continuousOn
  have hv : ({0} : Set ℝ) ×ˢ closure U ⊆ W ∩ v ⁻¹' I := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hx' := hU.2.2 hx
    refine ⟨⟨mem_univ t, hx'⟩, ?_⟩
    change u x + t * φ x ∈ I
    rw [show t = 0 from ht, zero_mul, add_zero]
    exact hm hx'
  obtain ⟨S, _, hS, _, h0, hK, h⟩ := generalized_tube_lemma isCompact_singleton
    hU.2.1 (hc.isOpen_inter_preimage (isOpen_univ.prod ho) hI) hv
  obtain ⟨r, hr, hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hS.mem_nhds (h0 (mem_singleton (0 : ℝ))))
  exact ⟨_, closedBall_mem_nhds _ hr, isCompact_closedBall _ _,
    fun t ht x hx => (@h (t, x) ⟨hrS ht, hK hx⟩).2⟩

private theorem smooth_potential_derivative (hU : ASU.interior_region U P) (ho : IsOpen P)
    (hu : ContinuousOn u P) (hφ : Continuous φ) (hI : IsOpen I) (hm : MapsTo u P I)
    (hD : ContinuousOn D I) (hd : ∀ v ∈ I, HasDerivAt σ (D v) v) :
    (∀ᶠ t : ℝ in 𝓝 0, IntegrableOn (fun x => σ (u x + t * φ x)) U) ∧
      HasDerivAt (fun t : ℝ => ∫ x in U, σ (u x + t * φ x))
        (∫ x in U, D (u x) * φ x) 0 := by
  obtain ⟨T, hT, hK, ht⟩ := exists_phase_variation hU ho hu hφ hI hm
  let F := fun t x => σ (u x + t * φ x)
  let H := fun t x => D (u x + t * φ x) * φ x
  have hc : ContinuousOn σ I := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hi (t : ℝ) (ht' : t ∈ T) : IntegrableOn (F t) U :=
    ((hc.comp' ((hu.mono hU.2.2).add (continuous_const.mul hφ).continuousOn)
      (fun _ hx => ht t ht' _ hx)).integrableOn_compact hU.2.1).mono_set subset_closure
  have hhi : ∀ᶠ t in 𝓝 (0 : ℝ), IntegrableOn (F t) U :=
    eventually_of_mem hT hi
  have h0 : IntegrableOn (H 0) U := by
    simp only [H, zero_mul, add_zero]
    exact (((hD.comp' hu hm).mul hφ.continuousOn).mono hU.2.2
      |>.integrableOn_compact hU.2.1).mono_set subset_closure
  have hH : ContinuousOn (fun p : ℝ × Point n => H p.1 p.2) (T ×ˢ closure U) := by
    have hv : Continuous (fun p : ℝ × Point n => φ p.2) := hφ.comp continuous_snd
    refine (hD.comp' ((hu.comp' continuous_snd.continuousOn ?_).add
      (continuous_fst.mul hv).continuousOn) ?_).mul hv.continuousOn
    · exact fun _ hx => hU.2.2 hx.2
    · exact fun p hp => ht p.1 hp.1 p.2 hp.2
  obtain ⟨C, hC⟩ := (hK.prod hU.2.1).exists_bound_of_continuousOn hH
  have hb : IntegrableOn (fun _ : Point n => C) U :=
    integrableOn_const ((measure_mono subset_closure).trans_lt hU.2.1.measure_lt_top).ne
  have hmem := ae_restrict_mem (μ := (volume : Measure (Point n))) hU.1.measurableSet
  have hd' (x : Point n) (hx : x ∈ U) (t : ℝ) (ht' : t ∈ T) :
      HasDerivAt (fun s => F s x) (H t x) t := by
    have hlin : HasDerivAt (fun s : ℝ => u x + s * φ x) (φ x) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (φ x)).const_add (u x)
    exact (hd _ (ht t ht' x (subset_closure hx))).comp t hlin
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    hT (hhi.mono fun _ h => h.aestronglyMeasurable) (hi 0 (mem_of_mem_nhds hT))
    h0.aestronglyMeasurable
    (hmem.mono fun x hx t ht' => hC (t, x) ⟨ht', subset_closure hx⟩)
    hb (hmem.mono hd')).2
  refine ⟨hhi, ?_⟩
  simpa only [H, zero_mul, add_zero] using he

/-- In an open phase where the potential has continuous derivative D, local
minimality gives the weak equation with right hand side −D evaluated at u. -/
public theorem local_minimizer.first_variation (h : local_minimizer σ Ω u G)
    (ho : IsOpen P) (hP : P ⊆ Ω) (hu : ContinuousOn u P)
    (hI : IsOpen I) (hm : MapsTo u P I)
    (hD : ContinuousOn D I) (hd : ∀ v ∈ I, HasDerivAt σ (D v) v)
    (hφ : is_test P φ) :
    (∫ x in P, ⟪G x, gradient φ x⟫) = -(∫ x in P, D (u x) * φ x) := by
  obtain ⟨K, hK, ht, hsub⟩ := exists_compact_between hφ.2.1 ho hφ.2.2
  let U := interior K
  have hc : closure U ⊆ K := closure_minimal interior_subset hK.isClosed
  have hU : ASU.interior_region U P :=
    ⟨isOpen_interior, hK.of_isClosed_subset isClosed_closure hc, hc.trans hsub⟩
  have hUΩ := hU.mono hP
  have htφ : is_test U φ := ⟨hφ.1, hφ.2.1, ht⟩
  obtain ⟨hi, hdσ⟩ := smooth_potential_derivative hU ho hu hφ.1.continuous hI hm hD hd
  have hi0 := hi.self_of_nhds
  simp only [zero_mul, add_zero] at hi0
  have hl : IsLocalMin (fun t : ℝ =>
      (∫ x in U, ‖G x + t • gradient φ x‖ ^ 2 / 2) + ∫ x in U, σ (u x + t * φ x)) 0 := by
    filter_upwards [hi] with t hit
    simpa only [zero_smul, zero_mul, add_zero] using h.energy_add_test hUΩ htφ t hi0 hit
  have hG := (h.1.2.2 _ hUΩ).2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hG
  have hdG := hasDerivAt_quadratic_integral hG
    ((show ASU.test U φ from htφ).memLp_gradient 2)
  have hzero := hl.hasDerivAt_eq_zero (hdG.add hdσ)
  have left (V : Set (Point n)) (hs : tsupport φ ⊆ V) :
      (∫ x in V, ⟪G x, gradient φ x⟫) = ∫ x, ⟪G x, gradient φ x⟫ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hg : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hm => hx (hs hm)), map_zero]
    rw [hg, inner_zero_right]
  have right (V : Set (Point n)) (hs : tsupport φ ⊆ V) :
      (∫ x in V, D (u x) * φ x) = ∫ x, D (u x) * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hm => hx (hs hm)), mul_zero]
  rw [left _ hφ.2.2, ← left U ht, right _ hφ.2.2, ← right U ht]
  exact eq_neg_of_add_eq_zero_left hzero

end SurfaceEnergies
