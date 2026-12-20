module

public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.Representative
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ExtendFrom

/-! # Extension of the modulus from Lebesgue points

In the proof of Theorem 3.1 the estimate holds on a full-measure subset of the
quarter ball. Extend both arguments simultaneously to keep the same modulus.
The representative agrees with the original function outside that ball.
-/

open MeasureTheory Metric Set Filter
open scoped Topology
namespace SurfaceEnergies

private theorem continuousOn_extension {X : Type*} [MetricSpace X] {A D : Set X}
    {u : X → ℝ} (hD : D ⊆ closure A) (hu : UniformContinuousOn u A) :
    ContinuousOn (extendFrom A u) D := by
  refine continuousOn_extendFrom hD ?_
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp (hD hx)
  exact cauchy_map_iff_exists_tendsto.mp
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hu inf_le_right)

private theorem modulus_of_dense {X : Type*} [MetricSpace X] {A D : Set X}
    {f : X → ℝ} {W : ℝ → ℝ} (hc : ContinuousOn W (Icc 0 1))
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x y ∈ Icc (0 : ℝ) 1)
    (hA : A ⊆ D) (hD : D ⊆ closure A) (hf : ContinuousOn f D)
    (h : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ W (dist x y)) :
    ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ W (dist x y) := by
  have hl : ContinuousOn (fun p : X × X => |f p.1 - f p.2|) (D ×ˢ D) :=
    ((hf.comp' continuousOn_fst (fun _ hp => hp.1)).sub
      (hf.comp' continuousOn_snd (fun _ hp => hp.2))).abs
  have hr : ContinuousOn (fun p : X × X => W (dist p.1 p.2)) (D ×ˢ D) :=
    hc.comp' continuous_dist.continuousOn (fun _ hp => hd _ hp.1 _ hp.2)
  intro x hx y hy
  have hxy : (x, y) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨hD hx, hD hy⟩
  exact ContinuousWithinAt.closure_le hxy
    ((hl _ ⟨hx, hy⟩).mono (prod_mono hA hA)) ((hr _ ⟨hx, hy⟩).mono (prod_mono hA hA))
    (fun _ hp => h _ hp.1 _ hp.2)

/-- A common modulus on a full-measure set passes to one continuous
representative on the quarter ball, preserving the scalar class on the unit ball. -/
public theorem exists_modulus_representative {n : ℕ+} {u : Point n → ℝ} {W : ℝ → ℝ}
    (hc : ContinuousOn W (Icc 0 1)) (h0 : W 0 = 0) {E : Set (Point n)}
    (he : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) (1/4)), x ∈ E)
    (h : ∀ x ∈ ball (0 : Point n) (1/4), x ∈ E →
      ∀ y ∈ ball (0 : Point n) (1/4), y ∈ E → |u x - u y| ≤ W (dist x y)) :
    ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict (ball (0 : Point n) 1)] u) ∧
      ASU.representative (ball (0 : Point n) (1/4)) u f ∧
      ∀ x ∈ ball (0 : Point n) (1/4), ∀ y ∈ ball (0 : Point n) (1/4),
        |f x - f y| ≤ W (dist x y) := by
  classical
  let D := ball (0 : Point n) (1/4)
  let A := D ∩ E
  have hD : D ⊆ closure A := by
    have hd : Dense {x | x ∈ D → x ∈ E} := Measure.dense_of_ae (ae_imp_of_ae_restrict he)
    have hsub : D ∩ {x | x ∈ D → x ∈ E} ⊆ A := fun _ hy => ⟨hy.1, hy.2 hy.1⟩
    exact fun x hx => closure_mono hsub (isOpen_ball.inter_closure ⟨hx, hd x⟩)
  have hd (x : Point n) (hx : x ∈ D) (y : Point n) (hy : y ∈ D) :
      dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨dist_nonneg, (dist_triangle_right x y 0).trans
      ((add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le).trans (by norm_num))⟩
  have hu : UniformContinuousOn u A := by
    refine Metric.uniformContinuousOn_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hW⟩ := Metric.continuousWithinAt_iff.mp (hc 0 ⟨le_rfl, zero_le_one⟩) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx y hy hxy
    have hw := hW (hd x hx.1 y hy.1) (by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hxy)
    rw [Real.dist_eq, h0, sub_zero] at hw
    rw [Real.dist_eq]
    exact (h x hx.1 hx.2 y hy.1 hy.2).trans_lt ((le_abs_self _).trans_lt hw)
  let f := D.piecewise (extendFrom A u) u
  have hf : ContinuousOn f D :=
    (continuousOn_extension hD hu).congr (D.piecewise_eqOn _ _)
  have hfu (x : Point n) (hx : x ∈ A) : f x = u x :=
    (D.piecewise_eqOn _ _ hx.1).trans (extendFrom_extends hu.continuousOn x hx)
  have heq : f =ᵐ[volume] u := by
    filter_upwards [ae_imp_of_ae_restrict he] with x hx
    by_cases hxd : x ∈ D
    · exact hfu x ⟨hxd, hx hxd⟩
    · exact D.piecewise_eqOn_compl _ _ hxd
  refine ⟨f, ae_restrict_of_ae heq, ⟨ae_restrict_of_ae heq, hf⟩,
    modulus_of_dense hc hd inter_subset_left hD hf ?_⟩
  intro x hx y hy
  rw [hfu x hx, hfu y hy]
  exact h x hx.1 hx.2 y hy.1 hy.2

end SurfaceEnergies
