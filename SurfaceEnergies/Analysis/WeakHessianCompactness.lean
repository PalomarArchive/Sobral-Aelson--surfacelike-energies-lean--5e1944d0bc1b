/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
SPDX-License-Identifier: Apache-2.0
-/

module

public import SurfaceEnergies.Frozen.Point
public import ASU.Frozen.Test
import ASU.Analysis.EulerVariation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak compactness for real Hilbert spaces

Adapted from `PDE/Analysis/WeakCompactness.lean` in PDEAtlas, commit
`69b65dd04186182aa355898ce14a82f2ba3a8834`.
Source SHA256: `fc53704510eca5a23d58d46846abbdd9e2329ddb215eb735f20e2ad0d5e5e934`.
Source and license:
https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Analysis/WeakCompactness.lean
https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/LICENSE

Adapted from ASU.Background.STU.Analysis.HilbertWeakCompactness at 93fbea6d.
The weak limit and evaluation arguments here are private. The application
uses the raw vector field and pairs it against scalar tests times directions.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace SurfaceEnergies.WeakHessian

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Every continuous linear functional converges along a weakly convergent family. -/
private theorem tendsto_evaluation
    {ι : Type*} {l : Filter ι} {u : ι → WeakSpace ℝ H} {w : WeakSpace ℝ H}
    (hu : Tendsto u l (nhds w)) (ell : StrongDual ℝ H) :
    Tendsto (fun i ↦ ell ((toWeakSpace ℝ H).symm (u i))) l
      (nhds (ell ((toWeakSpace ℝ H).symm w))) := by
  change Tendsto
    (((WeakBilin.eval (topDualPairing ℝ H).flip ell) :
      WeakSpace ℝ H → ℝ) ∘ u) l
    (nhds (WeakBilin.eval (topDualPairing ℝ H).flip ell w))
  exact
    (WeakBilin.eval (topDualPairing ℝ H).flip ell).continuous.continuousAt.tendsto.comp hu

end NormedSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

private theorem inclusionInDoubleDual_surjective :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro F
  let e := InnerProductSpace.toDual ℝ H
  let h : StrongDual ℝ H := F.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let x : H := e.symm h
  refine ⟨x, ContinuousLinearMap.ext (fun f ↦ ?_)⟩
  let y : H := e.symm f
  have hfy : e y = f := e.apply_symm_apply f
  change f x = F f
  rw [← hfy]
  change inner ℝ y x = F (e y)
  rw [real_inner_comm]
  rw [show x = e.symm h from rfl, InnerProductSpace.toDual_symm_apply]
  rfl

private theorem inclusionInDoubleDualWeak_surjective :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
  intro F
  obtain ⟨x, hx⟩ := inclusionInDoubleDual_surjective (WeakDual.toStrongDual F)
  refine ⟨toWeakSpace ℝ H x, ?_⟩
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro f
  exact congrArg (fun G : StrongDual ℝ (StrongDual ℝ H) ↦ G f) hx

private theorem isCompact_closure_of_isBounded
    (S : Set (WeakSpace ℝ H))
    (hS : Bornology.IsBounded ((toWeakSpace ℝ H) ⁻¹' S)) :
    IsCompact (closure S) := by
  apply NormedSpace.isCompact_closure_of_isBounded ℝ H S hS
  intro F _
  exact inclusionInDoubleDualWeak_surjective F

/-- A bounded family in a real Hilbert space has a weakly convergent ultrafilter
refining any prescribed nontrivial filter. -/
private theorem exists_ultrafilter_tendsto_of_isBounded_range_filter
    {ι : Type*} (l : Filter ι) [l.NeBot]
    (u : ι → H) (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (w : WeakSpace ℝ H) (U : Ultrafilter ι),
      (U : Filter ι) ≤ l ∧
      Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) U (nhds w) := by
  let weakSeq : ι → WeakSpace ℝ H := fun i ↦ toWeakSpace ℝ H (u i)
  let S : Set (WeakSpace ℝ H) := Set.range weakSeq
  have hpre : (toWeakSpace ℝ H) ⁻¹' S = Set.range u := by
    ext x
    simp [S, weakSeq]
  have hbounded : Bornology.IsBounded ((toWeakSpace ℝ H) ⁻¹' S) := by
    rwa [hpre]
  have hcompact := isCompact_closure_of_isBounded S hbounded
  have hmap : Filter.map weakSeq l ≤ Filter.principal (closure S) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun i ↦ subset_closure ⟨i, rfl⟩
  obtain ⟨w, _, hw⟩ := hcompact.exists_mapClusterPt hmap
  obtain ⟨U, hU, htendsto⟩ := mapClusterPt_iff_ultrafilter.mp hw
  exact ⟨w, U, hU, htendsto⟩

/-- The weak cluster limit can be given as an actual element of the Hilbert space. -/
private theorem exists_ultrafilter_tendsto_weak_of_isBounded_range_filter
    {ι : Type*} (l : Filter ι) [l.NeBot]
    (u : ι → H) (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (uLimit : H) (U : Ultrafilter ι),
      (U : Filter ι) ≤ l ∧
      Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) U
        (nhds (toWeakSpace ℝ H uLimit)) := by
  obtain ⟨w, U, hU, huWeak⟩ :=
    exists_ultrafilter_tendsto_of_isBounded_range_filter l u hu
  exact ⟨(toWeakSpace ℝ H).symm w, U, hU, by simpa using huWeak⟩

end HilbertSpace

variable {n : ℕ+} {D : Set (Point n)}

/-- Extract one common weak limit for every scalar test and every direction. -/
public theorem exists_weak_limit {G : ℕ → Point n → Point n}
    (hg : ∀ j, MemLp (G j) 2 (volume.restrict D))
    {C : ℝ} (hb : ∀ j, (∫ x in D, ‖G j x‖ ^ 2) ≤ C) :
    ∃ (H : Point n → Point n) (l : Ultrafilter ℕ),
      MemLp H 2 (volume.restrict D) ∧ (l : Filter ℕ) ≤ atTop ∧
      ∀ φ, ASU.test D φ → ∀ d : Point n,
        Tendsto (fun j => ∫ x in D, ⟪G j x, d⟫ * φ x)
          l (𝓝 (∫ x in D, ⟪H x, d⟫ * φ x)) := by
  let V := Lp (Point n) 2 (volume.restrict D)
  let u : ℕ → V := fun j => (hg j).toLp (G j)
  have hu (j : ℕ) : (⇑(u j)) =ᵐ[volume.restrict D] G j := (hg j).coeFn_toLp
  have huB : Bornology.IsBounded (range u) := by
    apply (Metric.isBounded_closedBall (x := (0 : V)) (r := Real.sqrt C)).subset
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hb j)
    filter_upwards [hu j] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  obtain ⟨H, l, hl, ht⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter atTop u huB
  refine ⟨H, l, Lp.memLp H, hl, ?_⟩
  intro φ hφ d
  let v := fun x => φ x • d
  have hv : MemLp v 2 (volume.restrict D) := (hφ.memLp 2).smul (memLp_top_const d)
  let L := InnerProductSpace.toDual ℝ V (hv.toLp v)
  have he (w : V) (W : Point n → Point n) (hw : (⇑w) =ᵐ[volume.restrict D] W) :
      L w = ∫ x in D, ⟪W x, d⟫ * φ x := by
    change ⟪hv.toLp v, w⟫ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp, hw] with x hx hy
    rw [hx, hy, real_inner_comm]
    exact (real_inner_smul_right _ _ _).trans (mul_comm _ _)
  rw [← he H H ae_eq_rfl]
  exact (show Tendsto (fun j => L (u j)) l (𝓝 (L H)) from tendsto_evaluation ht L).congr
    (fun j => he (u j) (G j) (hu j))

end SurfaceEnergies.WeakHessian
