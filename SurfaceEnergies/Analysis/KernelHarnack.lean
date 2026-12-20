module

public import SurfaceEnergies.Analysis.KernelMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior comparison of nonnegative harmonic values

Normalize the kernel to two fixed radii. The support at the smaller scale
lies strictly inside the larger ball, even at maximal center separation. -/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace
namespace SurfaceEnergies

variable {n : ℕ+} {η ψ g : Point n → ℝ}

public theorem harmonic_kernel_average (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hsη : tsupport η ⊆ closedBall 0 1) (hsψ : tsupport ψ ⊆ closedBall 0 1)
    (he : ∀ y v, fderiv ℝ ψ y v = -η y * ⟪y, v⟫)
    {U : Set (Point n)} (hg : ContinuousOn g U)
    (h : ∀ φ, is_test U φ →
      (∫ y in U, g y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) = 0)
    {x : Point n} {R : ℝ} (hR : 0 < R) (hU : closedBall x R ⊆ U) :
    (∫ y in closedBall (0 : Point n) 1, η y) * g x =
      ∫ y in closedBall (0 : Point n) 1, η y * g (x + R • y) := by
  simpa using kernel_representation hη hψ hsη hsψ he hg
    (g := fun _ => 0) continuousOn_const (fun φ hφ => by simp [h φ hφ]) hR hU

private theorem kernel_domination (hc : Continuous η) (hn : ∀ x, 0 ≤ η x)
    (hs : tsupport η ⊆ closedBall 0 1) (hp : ∀ y ∈ ball 0 1, 0 < η y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z y : Point n, dist x z ≤ 1/5 →
      (1/64 : ℝ)⁻¹ ^ n.val * η ((1/64 : ℝ)⁻¹ • (y - x)) ≤
        C * ((15/64 : ℝ)⁻¹ ^ n.val * η ((15/64 : ℝ)⁻¹ • (y - z))) := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : Point n) (14/15)).exists_isMinOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hc.continuousOn
  have hw₀ := hp w (closedBall_subset_ball (by norm_num) hw)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Point n) 1).exists_bound_of_continuousOn
    hc.continuousOn
  have hA₀ := (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one))
  let m := (15/64 : ℝ)⁻¹ ^ n.val * η w
  have hm : 0 < m := by unfold m; positivity
  let C := ((1/64 : ℝ)⁻¹ ^ n.val * (1 + A)) / m
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro x z y hxz
  by_cases hy : y ∈ closedBall x (1/64)
  · have hxy := mem_closedBall.mp hy
    have h₁ : (1/64 : ℝ)⁻¹ • (y - x) ∈ closedBall (0 : Point n) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      norm_num
      linarith
    have h₂ : (15/64 : ℝ)⁻¹ • (y - z) ∈ closedBall (0 : Point n) (14/15) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      norm_num
      linarith [dist_triangle y x z]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmin h₂) (by positivity)) hC.le)
    change _ ≤ C * m
    unfold C
    rw [div_mul_cancel₀ _ hm.ne']
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hA _ h₁).trans (le_add_of_nonneg_left zero_le_one))) (by positivity)
  have hz : η ((1/64 : ℝ)⁻¹ • (y - x)) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun u => η ((1/64 : ℝ)⁻¹ • (u - x))) (x := y)
      (fun ht => hy (kernel_support hs x (by norm_num : (0 : ℝ) < 1/64) ht))
  rw [hz, mul_zero]
  exact mul_nonneg hC.le (mul_nonneg (by positivity) (hn _))

/-- Interior Harnack comparison between B⅛ and B¼ for the continuous replacement. -/
public theorem exists_harmonic_harnack (n : ℕ+) :
    ∃ H : ℝ, 0 < H ∧ ∀ g : Point n → ℝ,
      let U := ball (0 : Point n) (1/2)
      ContinuousOn g U → (∀ y ∈ U, 0 ≤ g y ∧ g y ≤ 1) →
      (∀ φ, is_test U φ →
        (∫ y in U, g y * ∑ i : Fin n, gradient (fun t => gradient φ t i) y i) = 0) →
      ∀ x ∈ ball (0 : Point n) (1/8), ∀ z ∈ ball (0 : Point n) (1/4), g x ≤ H * g z := by
  obtain ⟨η, ψ, hη, hψ, hsη, hsψ, hn, _, hp, he⟩ := exists_radial_kernel_pair n
  obtain ⟨C, hC, hc⟩ := kernel_domination hη.continuous hn hsη hp
  refine ⟨C * C, mul_pos hC hC, ?_⟩
  intro g U hg hpos hh
  let V := closedBall (0 : Point n) (31/64)
  have hv : V ⊆ U := closedBall_subset_ball (by norm_num)
  let F := fun (s : ℝ) (z y : Point n) => s⁻¹ ^ n.val * η (s⁻¹ • (y - z)) * g y
  have hi (s : ℝ) (z : Point n) : IntegrableOn (F s z) V :=
    (ContinuousOn.mul (show Continuous (fun y => s⁻¹ ^ n.val * η (s⁻¹ • (y - z))) by
      have := hη.continuous
      fun_prop).continuousOn (hg.mono hv)).integrableOn_compact (isCompact_closedBall _ _)
  let m := ∫ y in closedBall (0 : Point n) 1, η y
  have hm : 0 < m := kernel_mass_pos hη.continuous hsη hn hp
  have heq (s : ℝ) (hs : 0 < s) (hb : s ≤ 15/64)
      (z : Point n) (hz : z ∈ ball (0 : Point n) (1/4)) :
      (∫ y in V, F s z y) = m * g z := by
    have hsub : closedBall z s ⊆ V := by
      intro y hy
      apply mem_closedBall.mpr
      linarith [dist_triangle y z 0, mem_closedBall.mp hy, mem_ball.mp hz]
    exact (normalized_kernel_integral hsη hs hsub g).trans
      (harmonic_kernel_average hη hψ hsη hsψ he hg hh hs (hsub.trans hv)).symm
  have step (x z : Point n) (hx : x ∈ ball (0 : Point n) (1/4))
      (hz : z ∈ ball (0 : Point n) (1/4)) (h : dist x z ≤ 1/5) :
      g x ≤ C * g z := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm m C, ← heq (1/64) (by norm_num) (by norm_num) x hx,
      ← heq (15/64) (by norm_num) le_rfl z hz, ← integral_const_mul]
    apply setIntegral_mono_on (hi _ _) ((hi _ _).const_mul _) measurableSet_closedBall
    intro y hy
    dsimp only [F]
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (hc x z y h) (hpos y (hv hy)).1
  intro x hx z hz
  have hx' : x ∈ ball (0 : Point n) (1/4) := ball_subset_ball (by norm_num) hx
  let w := midpoint ℝ x z
  have hw := (convex_ball (0 : Point n) (1/4)).midpoint_mem hx' hz
  have hd : dist x z < 3/8 := by
    linarith [dist_triangle x 0 z, mem_ball.mp hx, mem_ball.mp hz, dist_comm z 0]
  rw [mul_assoc]
  refine (step x w hx' hw ?_).trans (mul_le_mul_of_nonneg_left (step w z hw hz ?_) hC.le)
  · unfold w
    rw [dist_left_midpoint]
    norm_num
    linarith
  · unfold w
    rw [dist_midpoint_right]
    norm_num
    linarith

end SurfaceEnergies
