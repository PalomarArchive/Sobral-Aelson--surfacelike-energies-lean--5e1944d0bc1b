module

public import SurfaceEnergies.Frozen.IsReplacement
public import SurfaceEnergies.Frozen.LocalMinimizer
import ASU.Analysis.EulerVariation
import ASU.Analysis.SobolevLinear
import ASU.Analysis.WeakGradientUniqueness

/-! # Sobolev classes and their weak representatives

The paper uses a graph in L² × L². The local variational theory uses functions
and tests in every direction. Both identifications are on the restricted measure.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {U Ω : Set (Point n)} {f : Point n → ℝ} {G : Point n → Point n}

/-- A coordinate weak gradient pairs correctly with every direction. -/
theorem H1.wp (u : H1 U) : ASU.wp 2 U u.val.1 u.val.2 := by
  refine ⟨le_rfl, u.property.1, ?_, ?_, ?_⟩
  · rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp _
  · rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp _
  intro φ hφ d
  have ht : ASU.test U φ := hφ
  have ha : Integrable (fun x => u.val.1 x • gradient φ x) (volume.restrict U) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u.val.1).smul (ht.memLp_gradient 2))
  have hb : Integrable (fun x => φ x • u.val.2 x) (volume.restrict U) :=
    memLp_one_iff_integrable.mp ((ht.memLp 2).smul (Lp.memLp u.val.2))
  have hv : (∫ x in U, u.val.1 x • gradient φ x) = -(∫ x in U, φ x • u.val.2 x) := by
    apply PiLp.ext
    intro i
    let πi := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
    change πi _ = πi (-_)
    rw [map_neg, ← πi.integral_comp_comm ha, ← πi.integral_comp_comm hb]
    simpa only [πi, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      u.property.2 φ hφ i
  have paired := congrArg (fun v : Point n => ⟪d, v⟫) hv
  simp only [inner_neg_right, ← integral_inner ha, ← integral_inner hb, real_inner_smul_right] at paired
  simpa only [real_inner_comm _ d, inner_gradient_left, mul_comm] using paired

/-- Pass to the two L² classes without choosing a pointwise version of either field. -/
theorem exists_h1_of_wp (h : ASU.wp 2 U f G) :
    ∃ u : H1 U, f =ᵐ[volume.restrict U] u.val.1 ∧ G =ᵐ[volume.restrict U] u.val.2 := by
  have hf := h.2.2.1
  have hg := h.2.2.2.1
  rw [ENNReal.ofReal_ofNat] at hf hg
  have hw := h.congr hf.coeFn_toLp.symm hg.coeFn_toLp.symm
  refine ⟨⟨⟨hf.toLp f, hg.toLp G⟩, h.2.1, ?_⟩, hf.coeFn_toLp.symm, hg.coeFn_toLp.symm⟩
  intro φ hφ i
  simpa only [← inner_gradient_left, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using
    hw.2.2.2.2 φ hφ (EuclideanSpace.single i (1 : ℝ))

/-- Equivalence on actual representatives, in both coordinates. -/
theorem wp_iff_exists_h1 :
    ASU.wp 2 U f G ↔ ∃ u : H1 U, f =ᵐ[volume.restrict U] u.val.1 ∧
      G =ᵐ[volume.restrict U] u.val.2 := by
  refine ⟨exists_h1_of_wp, ?_⟩
  rintro ⟨u, hf, hg⟩
  exact u.wp.congr hf.symm hg.symm

/-- The scalar trace determines simultaneous approximation of the specified
weak gradient. In the reverse direction one test controls both errors. -/
theorem zero_trace_iff_wp_zero (h : ASU.wp 2 U f G) :
    zero_trace U f ↔ ASU.wp_zero 2 U f G := by
  constructor
  · rintro ⟨w, hf, approx⟩
    have hg := h.unique_ae w.wp hf
    refine ⟨h, ?_⟩
    intro ε hε
    obtain ⟨φ, hφ, he⟩ := approx ε hε
    refine ⟨φ, hφ, ?_⟩
    rw [ENNReal.ofReal_ofNat,
      eLpNorm_congr_ae (hf.sub (ae_eq_rfl (f := φ))),
      eLpNorm_congr_ae (hg.sub (ae_eq_rfl (f := gradient φ)))]
    exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right bot_le) he,
      lt_of_le_of_lt (le_add_of_nonneg_left bot_le) he⟩
  · intro hz
    obtain ⟨w, hf, hg⟩ := exists_h1_of_wp h
    refine ⟨w, hf, ?_⟩
    intro ε hε
    have hp := half_pos hε
    obtain ⟨φ, hφ, h₁, h₂⟩ := hz.2 (ε / 2) hp
    refine ⟨φ, hφ, ?_⟩
    rw [ENNReal.ofReal_ofNat, eLpNorm_congr_ae (hf.sub (ae_eq_rfl (f := φ)))] at h₁
    rw [ENNReal.ofReal_ofNat,
      eLpNorm_congr_ae (hg.sub (ae_eq_rfl (f := gradient φ)))] at h₂
    have he := ENNReal.add_lt_add h₁ h₂
    rw [← ENNReal.ofReal_add hp.le hp.le, add_halves] at he
    exact he

/-- Every replacement supplies precisely the variation required by local minimality. -/
theorem is_replacement_iff_wp_zero (u h : H1 U) :
    is_replacement u h ↔
      (∀ φ, is_test U φ → (∫ x in U, ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
        ASU.wp_zero 2 U (fun x => h.val.1 x - u.val.1 x)
          (fun x => h.val.2 x - u.val.2 x) := by
  exact and_congr_right' (zero_trace_iff_wp_zero (h.wp.sub u.wp))

variable {σ : ℝ → ℝ}

/-- Local minimality produces a Sobolev class for each inner region. -/
theorem local_minimizer.exists_h1 (h : local_minimizer σ Ω f G)
    (hU : ASU.interior_region U Ω) :
    ∃ u : H1 U, f =ᵐ[volume.restrict U] u.val.1 ∧ G =ᵐ[volume.restrict U] u.val.2 :=
  exists_h1_of_wp (h.1.2.2 U hU)

/-- A change of representative cannot alter the local weak gradient on a set of
positive measure, even if the potentials differ. -/
theorem local_minimizer.gradient_unique_ae {τ : ℝ → ℝ} {g : Point n → ℝ}
    {H : Point n → Point n} (h : local_minimizer σ Ω f G) (k : local_minimizer τ Ω g H)
    (e : f =ᵐ[volume.restrict Ω] g) : G =ᵐ[volume.restrict Ω] H :=
  h.1.unique_ae k.1 e

end SurfaceEnergies
end
end
