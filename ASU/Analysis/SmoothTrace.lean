module

public import ASU.Frozen.WpZero
import ASU.Analysis.BoundedMultiplier
import ASU.Analysis.EulerVariation
import ASU.Analysis.SmoothTestDiff
import ASU.Analysis.SmoothApproxOn
import ASU.Analysis.ZeroClosure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth functions preserve equal boundary data

First approximate a single background field on the support of a fixed perturbation.
Then approximate the zero-trace difference. The same indices control both fields.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
namespace ASU

variable {n : ℕ} {U : Set (E n)} {p C : ℝ} {Φ : ℝ → ℝ}
  {u v : E n → ℝ} {G H : E n → E n}

private theorem tendsto_sub_pair {V : Type*} [NormedAddCommGroup V]
    {f g : ℕ → E n → V} {a b : E n → V} (hp : 2 ≤ p)
    (hf : Tendsto (fun i => eLpNorm (f i - a) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (hg : Tendsto (fun i => eLpNorm (g i - b) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - g i - (a - b)) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0) := by
  have h := hf.add hg
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro i
  dsimp only
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr (one_le_two.trans hp))

private theorem tendsto_smooth_comp {f : ℕ → E n → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ t, |deriv Φ t| ≤ C)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) (volume.restrict U))
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict U))
    (hl : Tendsto (fun i => eLpNorm (f i - u) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (Φ ∘ f i - Φ ∘ u) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hl (.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro i
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hΦ.continuous.comp_aestronglyMeasurable (hf i).aestronglyMeasurable).sub
      (hΦ.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable))
  exact .of_forall fun x => (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hΦ.differentiable (by simp) t) (fun t _ => by simpa using hb t)
    (mem_univ (u x)) (mem_univ (f i x))

private theorem limit_chain_diff {f g : ℕ → E n → ℝ} {F K : ℕ → E n → E n}
    (hp : 2 ≤ p) (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ t, |deriv Φ t| ≤ C)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) (volume.restrict U))
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal p) (volume.restrict U))
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal p) (volume.restrict U))
    (hK : ∀ i, MemLp (K i) (ENNReal.ofReal p) (volume.restrict U))
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict U))
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict U))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict U))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict U))
    (lf : Tendsto (fun i => eLpNorm (f i - u) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (lg : Tendsto (fun i => eLpNorm (g i - v) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (lF : Tendsto (fun i => eLpNorm (F i - G) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (lK : Tendsto (fun i => eLpNorm (K i - H) (ENNReal.ofReal p) (volume.restrict U))
      atTop (𝓝 0))
    (hz : ∀ i, wp_zero p U (Φ ∘ f i - Φ ∘ g i)
      ((fun x => deriv Φ (f i x) • F i x) - (fun x => deriv Φ (g i x) • K i x))) :
    wp_zero p U (Φ ∘ u - Φ ∘ v)
      ((fun x => deriv Φ (u x) • G x) - (fun x => deriv Φ (v x) • H x)) := by
  have hc := hΦ.continuous_deriv (by simp)
  obtain ⟨h₁, l₁⟩ := tendsto_bounded_multiplier hp hc hb hf hu hF hG lf lF
  obtain ⟨h₂, l₂⟩ := tendsto_bounded_multiplier hp hc hb hg hv hK hH lg lK
  refine wp_zero.of_tendsto hz ?_ (h₁.sub h₂) (tendsto_sub_pair hp
    (tendsto_smooth_comp hΦ hb hf hu lf) (tendsto_smooth_comp hΦ hb hg hv lg))
    (tendsto_sub_pair hp l₁ l₂)
  apply (hu.sub hv).of_le_mul (c := C)
    ((hΦ.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      (hΦ.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable))
  exact .of_forall fun x => (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hΦ.differentiable (by simp) t) (fun t _ => by simpa using hb t)
    (mem_univ (v x)) (mem_univ (u x))

private theorem smooth_test_trace (hv : wp p U v H) (hμ : volume U < ⊤)
    (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ t, |deriv Φ t| ≤ C) {φ : E n → ℝ} (ht : test U φ) :
    wp_zero p U (Φ ∘ (v + φ) - Φ ∘ v)
      ((fun x => deriv Φ ((v + φ) x) • (H + gradient φ) x) -
        (fun x => deriv Φ (v x) • H x)) := by
  obtain ⟨f, F, hs, he, hf, hF, lf, lF⟩ := hv.smooth_approx_on hμ ht.2.1 ht.2.2
  have hφ := ht.memLp (ENNReal.ofReal p)
  have hD := ht.memLp_gradient (ENNReal.ofReal p)
  refine limit_chain_diff (f := fun i => f i + φ) (F := fun i => F i + gradient φ)
    hv.1 hΦ hb (fun i => (hf i).add hφ) hf (fun i => (hF i).add hD) hF
    (hv.2.2.1.add hφ) hv.2.2.1 (hv.2.2.2.1.add hD) hv.2.2.2.1
    ?_ lf ?_ lF (fun i => ht.smooth_diff hv.1 hv.2.1 hΦ (hs i) (he i))
  · simpa only [add_sub_add_right_eq_sub] using lf
  · simpa only [add_sub_add_right_eq_sub] using lF

/-- Smooth functions with bounded derivative preserve the common Sobolev trace.
No extension property of the region is required. -/
public theorem wp_zero.smooth_comp_sub (hu : wp p U u G) (hv : wp p U v H)
    (hz : wp_zero p U (u - v) (G - H)) (hμ : volume U < ⊤)
    (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ t, |deriv Φ t| ≤ C) :
    wp_zero p U (Φ ∘ u - Φ ∘ v)
      ((fun x => deriv Φ (u x) • G x) - (fun x => deriv Φ (v x) • H x)) := by
  obtain ⟨φ, ht, lf, lF⟩ := hz.exists_test_seq
  refine limit_chain_diff (f := fun i => v + φ i) (g := fun _ => v)
    (F := fun i => H + gradient (φ i)) (K := fun _ => H) hu.1 hΦ hb
    (fun i => hv.2.2.1.add ((ht i).memLp _)) (fun _ => hv.2.2.1)
    (fun i => hv.2.2.2.1.add ((ht i).memLp_gradient _)) (fun _ => hv.2.2.2.1)
    hu.2.2.1 hv.2.2.1 hu.2.2.2.1 hv.2.2.2.1 ?_ ?_ ?_ ?_
    (fun i => smooth_test_trace hv hμ hΦ hb (ht i))
  · simpa only [sub_sub_eq_add_sub, add_comm v] using lf
  · simp
  · simpa only [sub_sub_eq_add_sub, add_comm H] using lF
  · simp

end ASU
