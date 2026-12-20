module

public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.Representative
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

/-! # Continuous representatives on open sets

The patching argument follows ASU.Analysis.BallRepresentative, at revision
93fbea6d, using the countable-subcover argument of ASU.Analysis.SobolevLocality
to allow arbitrary centers and open domains. -/

open Set Metric MeasureTheory
namespace SurfaceEnergies

variable {n : ℕ+} {Ω V U : Set (Point n)} {u f g : Point n → ℝ}

/-- Local versions of the same datum coincide everywhere on any open overlap. -/
public theorem representative_eqOn (hf : ASU.representative Ω u f)
    (hg : ASU.representative V u g) (ho : IsOpen U) (hΩ : U ⊆ Ω) (hV : U ⊆ V) :
    EqOn f g U := by
  have hf' : f =ᵐ[volume.restrict U] u := ae_restrict_of_ae_restrict_of_subset hΩ hf.1
  have hg' : g =ᵐ[volume.restrict U] u := ae_restrict_of_ae_restrict_of_subset hV hg.1
  exact Measure.eqOn_open_of_ae_eq (hf'.trans hg'.symm) ho (hf.2.mono hΩ) (hg.2.mono hV)

/-- Choose local values pointwise, then use a countable subcover for a.e. agreement. -/
public theorem exists_representative_of_local (ho : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∃ f : Point n → ℝ, ASU.representative (ball x r) u f) :
    ∃ f, ASU.representative Ω u f := by
  classical
  have hl (x : Ω) : ∃ r : ℝ, ∃ f : Point n → ℝ,
      0 < r ∧ ASU.representative (ball x.val r) u f := by
    obtain ⟨r, hr, v, hv⟩ := h x x.property
    exact ⟨r, v, hr, hv⟩
  choose r v hv using hl
  let U (i : Ω) := ball i.val (r i) ∩ Ω
  have hU (i : Ω) : IsOpen (U i) := isOpen_ball.inter ho
  have hcover : Ω = ⋃ i : Ω, U i :=
    Subset.antisymm
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hv ⟨x, hx⟩).1, hx⟩)
      (iUnion_subset fun _ => inter_subset_right)
  let w : Point n → ℝ := fun x => if hx : x ∈ Ω then v ⟨x, hx⟩ x else u x
  have he (i : Ω) : EqOn w (v i) (U i) := by
    intro x hx
    let j : Ω := ⟨x, hx.2⟩
    dsimp only [w]
    rw [dite_eq_left hx.2]
    exact representative_eqOn (hv j).2 (hv i).2 (isOpen_ball.inter isOpen_ball)
      inter_subset_left inter_subset_right ⟨mem_ball_self (hv j).1, hx.1⟩
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
      U hU hcover.subset
    apply ae_restrict_of_ae_restrict_of_subset hs'
    apply (ae_restrict_biUnion_iff U hs (fun x => w x = u x)).mpr
    intro i _
    have hi : w =ᵐ[volume.restrict (U i)] v i :=
      (ae_restrict_mem (hU i).measurableSet).mono fun _ hx => he i hx
    exact hi.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hv i).2.1)
  · rw [hcover]
    exact ContinuousOn.iUnion_of_isOpen
      (fun i => ((hv i).2.2.mono inter_subset_left).congr (he i)) hU

end SurfaceEnergies
