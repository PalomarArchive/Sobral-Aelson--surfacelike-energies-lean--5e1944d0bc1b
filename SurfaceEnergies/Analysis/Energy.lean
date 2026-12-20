module

public import SurfaceEnergies.Analysis.Sobolev
public import ASU.Frozen.Representative
import ASU.Analysis.SobolevLocality
import ASU.Analysis.SobolevLinear

/-! # Signed energy and comparison on inner regions

The comparison is in EReal, even when the minimizer has a finite value.
The changes of representative and restriction adapt ASU.Analysis.MinRepresentative
to the signed graph and the separate Sobolev requirement on competitors.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SurfaceEnergies

variable {n : ℕ+} {U Ω : Set (Point n)} {f g : Point n → ℝ}
  {G H : Point n → Point n} {σ : ℝ → ℝ} {a b : EReal}

/-- The two nonnegative integrals determine at most one signed value. -/
theorem has_energy.unique (ha : has_energy σ U f G a) (hb : has_energy σ U f G b) : a = b :=
  ha.2.2.trans hb.2.2.symm

/-- Preserve the measurability and the exclusion of infinity minus infinity. -/
theorem has_energy.congr (h : has_energy σ U f G a)
    (e : f =ᵐ[volume.restrict U] g) (d : G =ᵐ[volume.restrict U] H) :
    has_energy σ U g H a := by
  have he : (fun x => ‖G x‖ ^ 2 / 2 + σ (f x)) =ᵐ[volume.restrict U]
      (fun x => ‖H x‖ ^ 2 / 2 + σ (g x)) := by
    filter_upwards [e, d] with x hx dx
    rw [hx, dx]
  have hp := lintegral_congr_ae (he.fun_comp ENNReal.ofReal)
  have hm := lintegral_congr_ae (he.fun_comp (fun t => ENNReal.ofReal (-t)))
  refine ⟨h.1.congr he, ?_⟩
  simp only [Function.comp_def] at hp hm
  rw [← hp, ← hm]
  exact h.2

/-- Scalar trace is a property of the restricted a.e. class. -/
theorem zero_trace.congr (h : zero_trace U f) (e : f =ᵐ[volume.restrict U] g) :
    zero_trace U g := by
  obtain ⟨u, hf, hu⟩ := h
  exact ⟨u, e.symm.trans hf, hu⟩

/-- The old competitors remain admissible after changing both representatives. -/
theorem local_minimizer.congr (h : local_minimizer σ Ω f G)
    (e : f =ᵐ[volume.restrict Ω] g) (d : G =ᵐ[volume.restrict Ω] H) :
    local_minimizer σ Ω g H := by
  refine ⟨h.1.congr e d, ?_⟩
  intro V hV
  have ef : f =ᵐ[volume.restrict V] g := ae_restrict_of_ae_restrict_of_subset hV.subset e
  have eg : G =ᵐ[volume.restrict V] H := ae_restrict_of_ae_restrict_of_subset hV.subset d
  obtain ⟨J, hJ, cmp⟩ := h.2 V hV
  refine ⟨J, hJ.congr ef eg, ?_⟩
  intro v W hv hz
  have ht := (zero_trace_iff_wp_zero hz.1).mpr hz
  have hw := hv.sub (h.1.2.2 V hV)
  exact cmp v W hv ((zero_trace_iff_wp_zero hw).mp (ht.congr (ae_eq_rfl.sub ef.symm)))

/-- The continuous representative is itself a local minimizer. -/
theorem local_minimizer.of_representative (h : local_minimizer σ Ω f G)
    (hg : ASU.representative Ω f g) : local_minimizer σ Ω g G :=
  h.congr hg.1.symm ae_eq_rfl

/-- Restrict to any open subdomain, with no boundary integrability condition. -/
theorem local_minimizer.restrict (h : local_minimizer σ Ω f G)
    (ho : IsOpen U) (hs : U ⊆ Ω) : local_minimizer σ U f G :=
  ⟨h.1.restrict ho hs, fun V hV => h.2 V (hV.mono hs)⟩

/-- The same finite energy compares to all graph competitors with the prescribed
scalar trace. The competitor energy may be infinite. -/
theorem local_minimizer.compare_h1 (h : local_minimizer σ Ω f G)
    (hU : ASU.interior_region U Ω) (u : H1 U)
    (hf : f =ᵐ[volume.restrict U] u.val.1) (hg : G =ᵐ[volume.restrict U] u.val.2) :
    ∃ J : ℝ, has_energy σ U u.val.1 u.val.2 J ∧
      ∀ v : H1 U, zero_trace U (fun x => v.val.1 x - u.val.1 x) →
        ∃ K : EReal, has_energy σ U v.val.1 v.val.2 K ∧ (J : EReal) ≤ K := by
  obtain ⟨J, hJ, cmp⟩ := h.2 U hU
  refine ⟨J, hJ.congr hf hg, ?_⟩
  intro v ht
  apply cmp v.val.1 v.val.2 v.wp
  apply (zero_trace_iff_wp_zero (v.wp.sub (h.1.2.2 U hU))).mp
  exact ht.congr (ae_eq_rfl.sub hf.symm)

/-- One class and one finite value work for every harmonic replacement on U.
This comparison needs no existence or uniqueness assumption. -/
theorem local_minimizer.compare_replacements (h : local_minimizer σ Ω f G)
    (hU : ASU.interior_region U Ω) :
    ∃ u : H1 U, f =ᵐ[volume.restrict U] u.val.1 ∧ G =ᵐ[volume.restrict U] u.val.2 ∧
      ∃ J : ℝ, has_energy σ U u.val.1 u.val.2 J ∧
        ∀ v : H1 U, is_replacement u v →
          ∃ K : EReal, has_energy σ U v.val.1 v.val.2 K ∧ (J : EReal) ≤ K := by
  obtain ⟨u, hf, hg⟩ := h.exists_h1 hU
  obtain ⟨J, hJ, cmp⟩ := h.compare_h1 hU u hf hg
  exact ⟨u, hf, hg, J, hJ, fun v hv => cmp v hv.2⟩

end SurfaceEnergies
end
end
