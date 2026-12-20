module

public import ASU.Frozen.WpLoc
import Mathlib.Topology.Compactness.Lindelof

/-! # Restriction and locality for the Sobolev pair -/

public section
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
namespace ASU

variable {n : ℕ} {p : ℝ} {Ω U : Set (E n)}
  {u v : E n → ℝ} {G H : E n → E n}

/-- The comparison region itself is contained in the ambient set. -/
theorem interior_region.subset (h : interior_region U Ω) : U ⊆ Ω :=
  subset_closure.trans h.2.2

theorem interior_region.mono {V : Set (E n)} (h : interior_region V U) (hU : U ⊆ Ω) :
    interior_region V Ω :=
  ⟨h.1, h.2.1, h.2.2.trans hU⟩

/-- A null exceptional set on each inner region gives one null exceptional set on Ω. -/
theorem ae_of_forall_interior_region (hΩ : IsOpen Ω) {P : E n → Prop}
    (h : ∀ V, interior_region V Ω → ∀ᵐ x ∂volume.restrict V, P x) :
    ∀ᵐ x ∂volume.restrict Ω, P x := by
  let I := {V : Set (E n) // interior_region V Ω}
  have cover : Ω ⊆ ⋃ i : I, i.val := by
    intro x hx
    obtain ⟨K, hK, hi, hs⟩ :=
      exists_compact_between (isCompact_singleton (x := x)) hΩ (singleton_subset_iff.mpr hx)
    have hc := closure_minimal interior_subset hK.isClosed
    have hV : interior_region (interior K) Ω :=
      ⟨isOpen_interior, hK.of_isClosed_subset isClosed_closure hc, hc.trans hs⟩
    exact mem_iUnion.mpr ⟨⟨_, hV⟩, hi (mem_singleton x)⟩
  obtain ⟨s, hs, hu⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    (fun i : I => i.val) (fun i => i.property.1) cover
  apply ae_restrict_of_ae_restrict_of_subset hu
  exact (ae_restrict_biUnion_iff _ hs P).mpr fun i _ => h i.val i.property

theorem test.mono {φ : E n → ℝ} (h : test U φ) (hs : U ⊆ Ω) : test Ω φ :=
  ⟨h.1, h.2.1, h.2.2.trans hs⟩

/-- A smooth test and its derivative vanish outside the smaller open set. -/
theorem wp.restrict (hu : wp p Ω u G) (ho : IsOpen U) (hs : U ⊆ Ω) : wp p U u G := by
  have hm := Measure.restrict_mono_set (volume : Measure (E n)) hs
  refine ⟨hu.1, ho, hu.2.2.1.mono_measure hm, hu.2.2.2.1.mono_measure hm, ?_⟩
  intro φ hφ d
  have left : ∀ V : Set (E n), U ⊆ V →
      (∫ x in V, u x * fderiv ℝ φ x d) = ∫ x, u x * fderiv ℝ φ x d := by
    intro V hV
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd : (fun y => fderiv ℝ φ y d) x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y d)
        (fun ht => hx (hV (hφ.2.2 (tsupport_fderiv_apply_subset ℝ d ht))))
    exact mul_eq_zero_of_right _ hd
  have right : ∀ V : Set (E n), U ⊆ V →
      (∫ x in V, ⟪G x, d⟫ * φ x) = ∫ x, ⟪G x, d⟫ * φ x := by
    intro V hV
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun ht => hx (hV (hφ.2.2 ht))))
  rw [left U Subset.rfl, right U Subset.rfl, ← left Ω hs, ← right Ω hs]
  exact hu.2.2.2.2 φ (hφ.mono hs) d

theorem wp.to_wp_loc (hu : wp p Ω u G) : wp_loc p Ω u G :=
  ⟨hu.1, hu.2.1, fun _ h => hu.restrict h.1 h.subset⟩

theorem wp_loc.restrict (hu : wp_loc p Ω u G) (ho : IsOpen U) (hs : U ⊆ Ω) :
    wp_loc p U u G :=
  ⟨hu.1, ho, fun V hV => hu.2.2 V (hV.mono hs)⟩

/-- The distributional identity is unchanged by replacing either field a.e. -/
theorem wp.congr (hu : wp p Ω u G) (e : u =ᵐ[volume.restrict Ω] v)
    (g : G =ᵐ[volume.restrict Ω] H) : wp p Ω v H := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1.ae_eq e, hu.2.2.2.1.ae_eq g, ?_⟩
  intro φ hφ d
  refine Eq.trans (integral_congr_ae ?_) ((hu.2.2.2.2 φ hφ d).trans (congrArg Neg.neg
    (integral_congr_ae ?_)))
  · exact e.mono fun x hx => congrArg (· * fderiv ℝ φ x d) hx.symm
  · exact g.mono fun x hx => congrArg (fun y => ⟪y, d⟫ * φ x) hx

theorem wp_loc.congr (hu : wp_loc p Ω u G) (e : u =ᵐ[volume.restrict Ω] v)
    (g : G =ᵐ[volume.restrict Ω] H) : wp_loc p Ω v H :=
  ⟨hu.1, hu.2.1, fun V hV => (hu.2.2 V hV).congr
    (ae_restrict_of_ae_restrict_of_subset hV.subset e)
    (ae_restrict_of_ae_restrict_of_subset hV.subset g)⟩

end ASU
