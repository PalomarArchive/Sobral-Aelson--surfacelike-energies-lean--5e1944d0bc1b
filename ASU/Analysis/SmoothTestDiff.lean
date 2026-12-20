module

public import ASU.Frozen.WpZero
import ASU.Analysis.ZeroVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Compactly supported smooth differences for the barrier tests -/

open MeasureTheory Set
open scoped ContDiff
namespace ASU

variable {n : ℕ} {U : Set (E n)} {p : ℝ} {φ v : E n → ℝ} {Φ : ℝ → ℝ}

private theorem gradient_comp (hΦ : ContDiff ℝ ∞ Φ) (hv : ContDiff ℝ ∞ v) (x : E n) :
    gradient (Φ ∘ v) x = deriv Φ (v x) • gradient v x := by
  have h := ((hΦ.differentiable (by simp) (v x)).hasDerivAt.comp_hasFDerivAt x
    (hv.differentiable (by simp) x).hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left, h]
  rfl

/-- The gradient formula needs information about the smooth approximation v only
on the compact support of φ. Outside it, the two terms cancel. -/
public theorem test.smooth_diff (hφ : test U φ) (hp : 2 ≤ p) (ho : IsOpen U)
    (hΦ : ContDiff ℝ ∞ Φ) (hv : ContDiff ℝ ∞ v) {V : E n → E n}
    (he : ∀ x ∈ tsupport φ, gradient v x = V x) :
    wp_zero p U ((Φ ∘ (v + φ)) - (Φ ∘ v))
      ((fun x => deriv Φ ((v + φ) x) • (V + gradient φ) x) -
        (fun x => deriv Φ (v x) • V x)) := by
  have hs : Function.support ((Φ ∘ (v + φ)) - (Φ ∘ v)) ⊆ Function.support φ := by
    intro x hx
    exact fun h => hx (by simp [h])
  have ht : test U ((Φ ∘ (v + φ)) - (Φ ∘ v)) :=
    ⟨(hΦ.comp (hv.add hφ.1)).sub (hΦ.comp hv),
      HasCompactSupport.of_support_subset_isCompact hφ.2.1 (hs.trans subset_closure),
      (closure_mono hs).trans hφ.2.2⟩
  have hg : gradient ((Φ ∘ (v + φ)) - (Φ ∘ v)) =
      ((fun x => deriv Φ ((v + φ) x) • (V + gradient φ) x) -
        (fun x => deriv Φ (v x) • V x)) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have hd : gradient (v + φ) x = V x + gradient φ x := by
        rw [← he x hx]
        apply ext_inner_right ℝ
        intro d
        rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
          fderiv_add (hv.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
        rfl
      rw [Pi.sub_apply, show (V + gradient φ) x = V x + gradient φ x from rfl, ← hd, ← he x hx, ← gradient_comp hΦ hv,
        ← gradient_comp (v := v + φ) hΦ (hv.add hφ.1)]
      apply ext_inner_right ℝ
      intro d
      rw [inner_sub_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
        fderiv_sub (f := Φ ∘ (v + φ)) ((hΦ.comp (hv.add hφ.1)).differentiable (by simp) x)
          ((hΦ.comp hv).differentiable (by simp) x)]
      rfl
    · have hz := image_eq_zero_of_notMem_tsupport hx
      have ht' := mt (show x ∈ tsupport ((Φ ∘ (v + φ)) - (Φ ∘ v)) → x ∈ tsupport φ
        from fun h => closure_mono hs h) hx
      simp only [Pi.sub_apply, Pi.add_apply, hz, add_zero, gradient, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ ht', map_zero, sub_self]
  rw [← hg]
  exact ht.to_wp_zero hp ho

end ASU
