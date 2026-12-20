/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/-
Adapted for ASU from the Sobral–Teixeira–Urbano project, STU/Analysis/DirectionalGradientBound.lean.

The ASU version includes p = 2 and uses the standing dimension condition where needed.
-/
module
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Adapted from ASU at 93fbea6d to include every positive dimension. -/
public import ASU.Background.STU.Analysis.DirectionalBernstein
public import ASU.Harmonic.DirectionalMaximum

/-! A classical Bernstein estimate for globally smooth functions satisfying
the fixed-direction equation on an open ball. Global smoothness is an internal
condition appropriate for actual mollifications, not an assumption on the
original viscosity solution. No derivative equation is assumed separately. -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology BigOperators
open STU
namespace ASU.Harmonic

private theorem hessian_add_const_mul {n : ℕ} {f g : E n → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (c : ℝ) (x d : E n) :
    fderiv ℝ (fderiv ℝ (fun y => f y + c * g y)) x d d =
      fderiv ℝ (fderiv ℝ f) x d d + c * fderiv ℝ (fderiv ℝ g) x d d := by
  have ha := congrArg (fun T : E n [×2]→L[ℝ] ℝ => T ![d, d])
    (fun_iteratedFDeriv_add_apply (x := x) (g := fun y => c * g y)
      (hf.of_le (by simp)).contDiffAt ((contDiff_const.mul hg).of_le (by simp)).contDiffAt)
  have hm := congrArg (fun T : E n [×2]→L[ℝ] ℝ => T ![d, d])
    (iteratedFDeriv_const_smul_apply' (x := x) (a := c) (hg.of_le (by simp)).contDiffAt)
  simp only [smul_eq_mul, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_apply] at hm
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, hm] using ha

private theorem directional_quadratic_bounds {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (e : {e : E n // ‖e‖ = 1}) (q : E n →L[ℝ] ℝ) :
    let Q : (E n →L[ℝ] ℝ) → ℝ := fun t =>
      (∑ i : Fin n, (t (EuclideanSpace.single i 1)) ^ 2) + (p - 2) * (t e.val) ^ 2
    ‖q‖ ^ 2 ≤ Q q ∧ Q q ≤ (p - 1) * ‖q‖ ^ 2 := by
  intro Q
  have hs : (∑ i : Fin n, (q (EuclideanSpace.single i 1)) ^ 2) = ‖q‖ ^ 2 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).norm_dual q).symm
  have he : |q e.val| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs, e.property, mul_one] using q.le_opNorm e.val
  have he2 : (q e.val) ^ 2 ≤ ‖q‖ ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr he
  dsimp only [Q]
  rw [hs]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hp]) (sq_nonneg _))
  · have hh := mul_le_mul_of_nonneg_left he2 (by linarith only [hp] : 0 ≤ p - 2)
    nlinarith only [hh]

/-- A unit directional derivative has a uniform interior bound. Its equation
is derived from smooth commutation; the maximum principle is used only on the
strictly smaller ball of radius `3*R/2`. -/
theorem abs_fderiv_apply_le_of_constant_direction_harmonic
    {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) (e : {e : E n // ‖e‖ = 1})
    {w : E n → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w)
    {a : E n} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hL : ∀ y ∈ Metric.ball a (2 * R),
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ w) y e.val e.val = 0)
    (hbound : ∀ y ∈ Metric.ball a (2 * R), |w y| ≤ M)
    (d : E n) (hd : ‖d‖ = 1) {x : E n} (hx : x ∈ Metric.ball a R) :
    |fderiv ℝ w x d| ≤ 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1) * M / R := by
  let τ : ℝ := (n : ℝ) + p - 2
  let Λ : ℝ := p - 1
  let K : ℝ := 2 * τ + 12 * Λ
  let r : ℝ := 3 * R / 2
  let η : E n → ℝ := fun y => r ^ 2 - ‖y - a‖ ^ 2
  let v : E n → ℝ := fun y => fderiv ℝ w y d
  let L : (E n → ℝ) → E n → ℝ := fun f y =>
    (∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      (p - 2) * fderiv ℝ (fderiv ℝ f) y e.val e.val
  let Q : (E n →L[ℝ] ℝ) → ℝ := fun q =>
    (∑ i : Fin n, (q (EuclideanSpace.single i 1)) ^ 2) + (p - 2) * (q e.val) ^ 2
  let F : E n → ℝ := fun y => η y ^ 2 * v y ^ 2 + K * r ^ 2 * w y ^ 2
  have hτ : 0 < τ := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [τ]
    linarith only [hp, hnR]
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith only [hp]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr2R : r < 2 * R := by dsimp only [r]; linarith only [hR]
  have hsub : Metric.closedBall a r ⊆ Metric.ball a (2 * R) :=
    Metric.closedBall_subset_ball hr2R
  have hη : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    ((hη.pow 2).mul (hv.pow 2)).add (contDiff_const.mul (hw.pow 2))
  have hvzero : ∀ y ∈ Metric.ball a (2 * R), L v y = 0 :=
    constant_direction_operator_fderiv_eq_zero hw p e.val d
      (Ω := ⟨Metric.ball a (2 * R), Metric.isOpen_ball⟩) hL
  have hQ (q : E n →L[ℝ] ℝ) : ‖q‖ ^ 2 ≤ Q q ∧ Q q ≤ Λ * ‖q‖ ^ 2 :=
    directional_quadratic_bounds hp e q
  have hQpos (q : E n →L[ℝ] ℝ) : 0 ≤ Q q := (sq_nonneg ‖q‖).trans (hQ q).1
  have hηbounds {y : E n} (hy : y ∈ Metric.closedBall a r) :
      0 ≤ η y ∧ η y ≤ r ^ 2 := by
    have hdist : ‖y - a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hsq := (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hdist
    dsimp only [η]
    constructor <;> linarith only [hsq, sq_nonneg ‖y - a‖]
  have hQη {y : E n} (hy : y ∈ Metric.closedBall a r) :
      Q (fderiv ℝ η y) ≤ 4 * Λ * r ^ 2 := by
    have hdist : ‖y - a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hinnernorm : ‖innerSL ℝ (y - a)‖ = ‖y - a‖ := (toDual ℝ (E n)).norm_map _
    have hn : ‖fderiv ℝ η y‖ = 2 * ‖y - a‖ := by
      rw [(quadratic_cutoff_hasFDerivAt a y r).fderiv, norm_smul, hinnernorm]
      norm_num
    have hh := (hQ (fderiv ℝ η y)).2
    rw [hn] at hh
    have hs := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hdist) (by positivity : 0 ≤ 4 * Λ)
    linarith only [hh, hs]
  have htrace : ∀ y ∈ Metric.ball a r, 0 ≤ L F y := by
    intro y hy
    have hyc := Metric.ball_subset_closedBall hy
    have hybig := hsub hyc
    have hLy : L w y = 0 := hL y hybig
    have hLvy : L v y = 0 := hvzero y hybig
    have hLη : L η y = -2 * τ := constant_direction_operator_quadratic_cutoff a y r p e
    have hlin : L F y = L (fun z => η z ^ 2 * v z ^ 2) y + K * r ^ 2 * L (fun z => w z ^ 2) y := by
      dsimp only [L, F]
      simp_rw [hessian_add_const_mul ((hη.pow 2).mul (hv.pow 2)) (hw.pow 2)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hweighted : L (fun z => η z ^ 2 * v z ^ 2) y =
        (2 * η y * L η y - 6 * Q (fderiv ℝ η y)) * v y ^ 2 +
        2 * Q (η y • fderiv ℝ v y + (2 * v y) • fderiv ℝ η y) +
        2 * η y ^ 2 * v y * L v y :=
      constant_direction_operator_weighted_sq hη hv p e.val y
    have hsquare : L (fun z => w z ^ 2) y = 2 * w y * L w y + 2 * Q (fderiv ℝ w y) :=
      constant_direction_operator_sq hw p e.val y
    have hdir : v y ^ 2 ≤ Q (fderiv ℝ w y) := by
      have hh : |v y| ≤ ‖fderiv ℝ w y‖ := by
        simpa only [Real.norm_eq_abs, hd, mul_one] using (fderiv ℝ w y).le_opNorm d
      exact ((by simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hh) :
        v y ^ 2 ≤ ‖fderiv ℝ w y‖ ^ 2).trans (hQ _).1
    have hcoef : -2 * K * r ^ 2 ≤ 2 * η y * (-2 * τ) - 6 * Q (fderiv ℝ η y) := by
      have h1 := mul_le_mul_of_nonneg_left (hηbounds hyc).2 (by positivity : 0 ≤ 4 * τ)
      have h2 := hQη hyc
      dsimp only [K]
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (v y))
    have h2 := mul_le_mul_of_nonneg_left hdir (by positivity : 0 ≤ 2 * K * r ^ 2)
    have h3 := hQpos (η y • fderiv ℝ v y + (2 * v y) • fderiv ℝ η y)
    rw [hlin, hweighted, hsquare, hLy, hLvy, hLη]
    linarith only [h1, h2, h3]
  have hboundary : ∀ y ∈ Metric.sphere a r, F y ≤ K * r ^ 2 * M ^ 2 := by
    intro y hy
    have hdist : ‖y - a‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hy
    have hηy : η y = 0 := by dsimp only [η]; rw [hdist]; ring
    have hb := hbound y (hsub (Metric.sphere_subset_closedBall hy))
    have hs : w y ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hb
    dsimp only [F]
    rw [hηy]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add] using
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K * r ^ 2)
  have hxR : ‖x - a‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hxr : x ∈ Metric.closedBall a r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [r]
    linarith only [hxR, hR]
  have hmax := le_boundary_bound_of_directional_trace_nonneg hn hp e hr
    hF.continuous.continuousOn ((hF.of_le (by simp)).contDiffOn) htrace hboundary x hxr
  have hηx : R ^ 2 ≤ η x := by
    have hh := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hxR.le
    dsimp only [η, r]
    linarith only [hh, sq_nonneg R]
  have hηsq : (R ^ 2) ^ 2 ≤ η x ^ 2 :=
    (sq_le_sq₀ (sq_nonneg R) (hηbounds hxr).1).mpr hηx
  have haux : η x ^ 2 * v x ^ 2 ≤ K * r ^ 2 * M ^ 2 := by
    have hh : 0 ≤ K * r ^ 2 * w x ^ 2 := by positivity
    dsimp only [F] at hmax
    linarith only [hmax, hh]
  have hR4 := (mul_le_mul_of_nonneg_right hηsq (sq_nonneg (v x))).trans haux
  have hr4 : r ^ 2 ≤ 4 * R ^ 2 := by dsimp only [r]; linarith only [sq_nonneg R]
  have hupper := mul_le_mul_of_nonneg_left hr4 (by positivity : 0 ≤ K * M ^ 2)
  have hmul : R ^ 2 * (R * v x) ^ 2 ≤ R ^ 2 * (4 * K * M ^ 2) := by
    linarith only [hR4, hupper]
  have hs : (R * v x) ^ 2 ≤ 4 * K * M ^ 2 :=
    le_of_mul_le_mul_left hmul (sq_pos_of_pos hR)
  have hKsq : K ≤ (K + 1) ^ 2 := by linarith only [sq_nonneg K, hK]
  have hu := mul_le_mul_of_nonneg_left hKsq (by positivity : 0 ≤ 4 * M ^ 2)
  have hfinalsq : (R * v x) ^ 2 ≤ (2 * (K + 1) * M) ^ 2 := by
    linarith only [hs, hu]
  have hfinal : R * |v x| ≤ 2 * (K + 1) * M := by
    have hh := (sq_le_sq₀ (abs_nonneg (R * v x))
      (by positivity : 0 ≤ 2 * (K + 1) * M)).mp (by simpa only [sq_abs] using hfinalsq)
    simpa only [abs_mul, abs_of_pos hR] using hh
  change |v x| ≤ 2 * (K + 1) * M / R
  exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hfinal)

/-- The actual gradient bound, uniform in the smooth solution, radius and
amplitude. The explicit constant depends only on the dimension and `p`. -/
theorem norm_gradient_le_of_constant_direction_harmonic
    {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) (e : {e : E n // ‖e‖ = 1})
    {w : E n → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) w)
    {a : E n} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hL : ∀ y ∈ Metric.ball a (2 * R),
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (p - 2) * fderiv ℝ (fderiv ℝ w) y e.val e.val = 0)
    (hbound : ∀ y ∈ Metric.ball a (2 * R), |w y| ≤ M)
    {x : E n} (hx : x ∈ Metric.ball a R) :
    ‖gradient w x‖ ≤ 2 * (2 * ((n : ℝ) + p - 2) + 12 * (p - 1) + 1) * M / R := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  have hτ : 0 < (n : ℝ) + p - 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hp, hnR]
  have hΛ : 0 < p - 1 := by linarith only [hp]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun d hd => ?_
  simpa only [Real.norm_eq_abs] using
    abs_fderiv_apply_le_of_constant_direction_harmonic hn hp e hw hR hM hL hbound d hd hx

end ASU.Harmonic
