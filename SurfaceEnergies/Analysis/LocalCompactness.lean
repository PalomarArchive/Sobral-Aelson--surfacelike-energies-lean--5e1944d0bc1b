module

public import SurfaceEnergies.Analysis.LocalRepresentatives
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Linarith

/-! # Compactness from local half-Hölder bounds

A bound on the scalar L² norms controls each point after localization.
The uniform modulus needs only a neighborhood of the point in question.
Arzelà–Ascoli then applies directly to the compact-open topology. -/

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal
namespace SurfaceEnergies

private theorem compact_closure_of_local_control {X : Type} [MetricSpace X]
    (F : ℕ → C(X, ℝ)) (hb : ∀ x, ∃ M : ℝ, ∀ i, |F i x| ≤ M)
    (h : ∀ x, ∃ r A : ℝ, 0 < r ∧ ∀ y, dist x y < r →
      ∀ i, |F i x - F i y| ≤ A * Real.sqrt (dist x y)) :
    IsCompact (closure (range F)) := by
  have he : Equicontinuous ((↑) : range F → X → ℝ) := by
    intro x
    obtain ⟨r, A, hr, hm⟩ := h x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hd : ContinuousAt (fun y => dist x y) x :=
      continuousAt_const.dist continuousAt_id
    have hsmall : ∀ᶠ y in 𝓝 x, A * Real.sqrt (dist x y) < ε :=
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hd)).eventually_lt
        continuousAt_const (by
          simpa only [Pi.mul_apply, Function.comp_apply, dist_self, Real.sqrt_zero, mul_zero]
            using hε)
    filter_upwards [hd.eventually_lt continuousAt_const (by simpa only [dist_self] using hr),
      hsmall] with y hyr hy
    rintro ⟨f, i, rfl⟩
    rw [Real.dist_eq]
    exact (hm y hyr i).trans_lt hy
  have hclosed : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : C(X, ℝ) → _) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := ((↑) : C(X, ℝ) → X → ℝ)) (𝔖 := {K | IsCompact K})
    (fun _ hK => hK) hclosed (fun K _ => he.equicontinuousOn K) ?_
  intro K _ x _
  obtain ⟨M, hm⟩ := hb x
  refine ⟨Icc (-M) M, isCompact_Icc, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact abs_le.mp (hm i)

variable {n : ℕ+}

private theorem point_bound_from_lp {x : Point n} {r M A : ℝ}
    (hr : 0 < r) (hA : 0 < A) {B : Set (Point n)} (hB : ball x r ⊆ B)
    {v : Point n → ℝ} (hb : eLpNorm v 2 (volume.restrict B) ≤ ENNReal.ofReal M)
    (hm : ∀ y ∈ ball x r, |v x - v y| ≤ A * Real.sqrt (dist x y)) :
    |v x| ≤ max M 0 / (volume.real (ball x r)) ^ (1 / (2 : ℝ)) + A * Real.sqrt r := by
  let m := max (|v x| - A * Real.sqrt r) 0
  have hle : eLpNorm (fun _ => m) 2 (volume.restrict (ball x r)) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ ((eLpNorm_mono_measure v (Measure.restrict_mono_set volume hB)).trans hb)
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hs : dist x y ≤ r := (dist_comm x y).le.trans (mem_ball.mp hy).le
    exact max_le (by linarith [abs_sub_abs_le_abs_sub (v x) (v y), hm y hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hA.le]) (abs_nonneg _)
  rw [eLpNorm_const' m (by norm_num) (by norm_num), Measure.restrict_apply_univ,
    ENNReal.toReal_ofNat] at hle
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal'] at h
  have hp : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  apply sub_le_iff_le_add.mp
  exact (le_max_left _ _).trans ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr h)

/-- The representatives live on the full open unit ball. Their sequence has compact
closure for convergence uniform on compact subsets of this ball. -/
public theorem exists_compact_representatives {u : ℕ → Point n → ℝ} {M : ℝ}
    (hb : ∀ k, eLpNorm (u k) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal M)
    (h : ∀ x ∈ ball (0 : Point n) 1, ∃ r A : ℝ, 0 < r ∧ 0 < A ∧
      ∀ k, ∃ v : Point n → ℝ, ASU.representative (ball x r) (u k) v ∧
        ∀ y ∈ ball x r, ∀ z ∈ ball x r, |v y - v z| ≤ A * Real.sqrt (dist y z)) :
    let B := ball (0 : Point n) 1
    ∃ f : ℕ → Point n → ℝ, ∃ hf : ∀ k, ASU.representative B (u k) (f k),
      IsCompact (closure (Set.range (fun k =>
        (⟨B.domRestrict (f k), continuousOn_iff_continuous_domRestrict.mp (hf k).2⟩ :
          C(↥B, ℝ))))) := by
  intro B
  have ho : IsOpen B := isOpen_ball
  have hex (k : ℕ) : ∃ v, ASU.representative B (u k) v := by
    apply exists_representative_of_local ho
    intro x hx
    obtain ⟨r, _, hr, _, hv⟩ := h x hx
    obtain ⟨v, hrep, _⟩ := hv k
    exact ⟨r, hr, v, hrep⟩
  choose f hf using hex
  refine ⟨f, hf, ?_⟩
  have hloc (x : B) : ∃ r A : ℝ, 0 < r ∧ 0 < A ∧ ball x.val r ⊆ B ∧
      ∀ k, ∀ y ∈ ball x.val r, |f k x - f k y| ≤ A * Real.sqrt (dist x.val y) := by
    obtain ⟨R, A, hR, hA, hv⟩ := h x x.property
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp ho _ x.property
    let r := min R s
    have hr : 0 < r := lt_min hR hs
    have hrR : ball x.val r ⊆ ball x.val R := ball_subset_ball (min_le_left R s)
    have hrB : ball x.val r ⊆ B := (ball_subset_ball (min_le_right R s)).trans hsub
    refine ⟨r, A, hr, hA, hrB, ?_⟩
    intro k y hy
    obtain ⟨v, hrep, hm⟩ := hv k
    have he := representative_eqOn (hf k) hrep isOpen_ball hrB hrR
    rw [he (mem_ball_self hr), he hy]
    exact hm x (mem_ball_self hR) y (hrR hy)
  apply compact_closure_of_local_control
  · intro x
    obtain ⟨r, A, hr, hA, hsub, hm⟩ := hloc x
    refine ⟨max M 0 / volume.real (ball x.val r) ^ (1 / (2 : ℝ)) + A * Real.sqrt r, ?_⟩
    intro k
    exact point_bound_from_lp hr hA hsub ((eLpNorm_congr_ae (hf k).1).le.trans (hb k)) (hm k)
  · intro x
    obtain ⟨r, A, hr, _, _, hm⟩ := hloc x
    refine ⟨r, A, hr, ?_⟩
    intro y hy i
    exact hm i y (mem_ball.mpr ((dist_comm y.val x.val).trans_lt hy))

end SurfaceEnergies
