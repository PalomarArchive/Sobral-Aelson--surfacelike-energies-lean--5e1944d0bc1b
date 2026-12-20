module

public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.FreeBoundary
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith

/-! # Geometry of a positive ball at the relative free boundary

The free boundary need only be relatively closed. We find a nearest point in
its closure and then check that the point lies in the domain. The proof of
vanishing adapts ASU.Analysis.FreeBoundaryData at 93fbea6d. -/

open Set Metric Filter
open scoped Topology
namespace SurfaceEnergies

variable {n : ℕ+} {Ω : Set (Point n)} {f : Point n → ℝ} {z y : Point n}

private theorem mem_interior_positive (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hy : y ∈ Ω) (hfy : 0 < f y) : y ∈ interior {x | x ∈ Ω ∧ 0 < f x} :=
  mem_interior_iff_mem_nhds.mpr (inter_mem (ho.mem_nhds hy)
    ((hf.continuousAt (ho.mem_nhds hy)).eventually (lt_mem_nhds hfy)))

/-- Every interior free-boundary point is a zero of the continuous version. -/
public theorem eq_zero_of_mem_free_boundary (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hz : z ∈ ASU.free_boundary Ω f) : f z = 0 := by
  apply le_antisymm
  · by_contra! hpos
    exact hz.1.2 (mem_interior_positive ho hf hz.2 hpos)
  · by_contra! hneg
    have h := mem_closure_iff_frequently.mp hz.1.1
    have hc := hf.continuousAt (ho.mem_nhds hz.2)
    exact h ((hc.eventually (gt_mem_nhds hneg)).mono fun _ hy hp => hy.not_gt hp.2)

/-- Any ball about a free-boundary point contains a positive point of the domain. -/
public theorem exists_pos_of_mem_free_boundary (hz : z ∈ ASU.free_boundary Ω f)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ y ∈ ball z ρ ∩ Ω, 0 < f y := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hz.1.1 ρ hρ
  exact ⟨y, ⟨mem_ball'.mpr hd, hy.1⟩, hy.2⟩

private theorem closure_free_boundary_subset :
    closure (ASU.free_boundary Ω f) ⊆ frontier {x | x ∈ Ω ∧ 0 < f x} :=
  closure_minimal inter_subset_left isClosed_frontier

/-- Positive points have strictly positive distance to a nonempty free boundary. -/
public theorem infDist_free_boundary_pos (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hz : z ∈ ASU.free_boundary Ω f) (hy : y ∈ Ω) (hfy : 0 < f y) :
    0 < infDist y (ASU.free_boundary Ω f) :=
  (infDist_pos_iff_notMem_closure ⟨z, hz⟩).mp fun h =>
    (closure_free_boundary_subset h).2 (mem_interior_positive ho hf hy hfy)

private theorem positive_contact_ball (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hfy : 0 < f y) (hpos : 0 < infDist y (ASU.free_boundary Ω f))
    (hΩ : ball y (infDist y (ASU.free_boundary Ω f)) ⊆ Ω) :
    ball y (infDist y (ASU.free_boundary Ω f)) ⊆ {x | x ∈ Ω ∧ 0 < f x} := by
  let V := {x | x ∈ Ω ∧ 0 < f x}
  have hdis : Disjoint (interior V) (closure V)ᶜ :=
    disjoint_left.mpr fun _ hi hc => hc (subset_closure (interior_subset hi))
  apply Subset.trans _ (interior_subset (s := V))
  apply isPreconnected_ball.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl hdis
  · intro x hx
    by_cases h : x ∈ closure V
    · exact Or.inl (by
        by_contra hn
        exact ball_infDist_subset_compl hx ⟨⟨h, hn⟩, hΩ hx⟩)
    · exact Or.inr h
  · exact ⟨y, mem_ball_self hpos, mem_interior_positive ho hf (hΩ (mem_ball_self hpos)) hfy⟩

/-- A ball centered at a nearby positive point stays in the phase 0 < f < 1
up to its first contact with the interior free boundary. -/
public theorem contact_ball_geometry (ho : IsOpen Ω) (hf : ContinuousOn f Ω) :
    let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
    let F := ASU.free_boundary Ω f
    ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
      (∀ x ∈ ball z r, f x < 1) ∧
      ∀ y ∈ ball z (r/4), 0 < f y →
        let τ := infDist y F
        0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
        ∃ b ∈ F, dist y b = τ := by
  intro P F z hz
  have hlt : f z < 1 := (eq_zero_of_mem_free_boundary ho hf hz).trans_lt zero_lt_one
  have hU : Ω ∩ {x | f x < 1} ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hz.2) ((hf.continuousAt (ho.mem_nhds hz.2)).eventually
      (gt_mem_nhds hlt))
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let r := min s (1/4)
  have hr : 0 < r := lt_min hs (by norm_num)
  have hsub := (closedBall_subset_closedBall (min_le_left s (1/4))).trans hball
  have hrΩ : closedBall z r ⊆ Ω := hsub.trans inter_subset_left
  refine ⟨r, ⟨hr, (min_le_right _ _).trans_lt (by norm_num)⟩, hrΩ,
    fun _ hx => (hsub (ball_subset_closedBall hx)).2, ?_⟩
  intro y hy hfy τ
  have hτ : τ < r/4 := (infDist_le_dist_of_mem hz).trans_lt (mem_ball.mp hy)
  have hhalf : closedBall y τ ⊆ ball z (r/2) :=
    closedBall_subset_ball' (by linarith only [hτ, mem_ball.mp hy])
  have hfull : closedBall y τ ⊆ closedBall z r :=
    hhalf.trans ((ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall)
  have hΩ := hfull.trans hrΩ
  have hpos : 0 < τ :=
    infDist_free_boundary_pos ho hf hz (hΩ (mem_closedBall_self infDist_nonneg)) hfy
  refine ⟨hpos, hτ, ?_, ?_⟩
  · intro x hx
    have hx' := ball_subset_closedBall hx
    exact ⟨⟨hΩ hx', (positive_contact_ball ho hf hfy hpos
      (ball_subset_closedBall.trans hΩ) hx).2, (hsub (hfull hx')).2⟩, hhalf hx'⟩
  · obtain ⟨b, hb, hd⟩ := exists_mem_closure_infDist_eq_dist (show F.Nonempty from ⟨z, hz⟩) y
    have hbΩ : b ∈ Ω := hΩ (mem_closedBall.mpr ((dist_comm b y).trans hd.symm).le)
    exact ⟨b, ⟨closure_free_boundary_subset hb, hbΩ⟩, hd.symm⟩

end SurfaceEnergies
