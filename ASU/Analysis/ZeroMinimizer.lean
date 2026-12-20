/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
module

/- Adapted from ASU at 93fbea6d. Use the test Poincaré bound directly in any dimension. -/

public import ASU.Frozen.WpZero
import ASU.Analysis.EulerVariation
import ASU.Analysis.MinimalGradient
import ASU.Analysis.ScaleTrace
import ASU.Analysis.TestLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Module

/-! # Minimization over gradients with zero boundary data -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ASU

variable {n : ℕ} {p : ℝ} {U : Set (E n)} {φ ψ : E n → ℝ}

public theorem test.add (hφ : test U φ) (hψ : test U ψ) : test U (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

public theorem test.gradient_add (hφ : test U φ) (hψ : test U ψ) :
    gradient (φ + ψ) = gradient φ + gradient ψ := by
  funext x
  apply ext_inner_right ℝ
  intro d
  rw [Pi.add_apply, inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
    fderiv_add (hφ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)]
  rfl

private theorem gradient_energy_le_of_tests {F Φ : E n → E n} {J : ℝ}
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) (hz : wp_zero p U φ Φ)
    (hJ : ∀ ψ, test U ψ → J ≤ ∫ x in U, ‖F x + gradient ψ x‖ ^ p) :
    J ≤ ∫ x in U, ‖F x + Φ x‖ ^ p := by
  choose v hv _ hv' using fun i : ℕ => hz.2 (1 / ((i : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd : Tendsto (fun i => eLpNorm ((F + gradient (v i)) - (F + Φ)) (ENNReal.ofReal p)
      (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro i
    dsimp only
    rw [add_sub_add_left_eq_sub, eLpNorm_sub_comm]
    exact (hv' i).le
  exact ge_of_tendsto' (tendsto_gradient_energy hz.1.1
    (fun i => hF.add ((hv i).memLp_gradient _)) (hF.add hz.1.2.2.2.1) hd)
    (fun i => hJ _ (hv i))

/-- Adding the prescribed field to test gradients preserves closure under midpoints. -/
private theorem midpoint_shifted_tests (F : E n → E n) (hφ : test U φ) (hψ : test U ψ) :
    ∃ v, test U v ∧
      (fun x => (1 / 2 : ℝ) • ((F + gradient φ) x + (F + gradient ψ) x)) = F + gradient v := by
  refine ⟨_, (hφ.add hψ).const_mul (1 / 2), ?_⟩
  funext x
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, (hφ.add hψ).gradient_const_mul,
    hφ.gradient_add hψ, Pi.add_apply]
  module

/-- Minimize the gradient energy after adding the prescribed Lᵖ field. The same
zero-trace pair realizes the minimum against every zero-trace competitor. -/
public theorem exists_zero_minimizer_all_of_poincare {C : NNReal}
    (hC : ∀ φ : E n → ℝ, test U φ →
      eLpNorm φ (ENNReal.ofReal p) (volume.restrict U) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) (ENNReal.ofReal p) (volume.restrict U)) (hp : 2 ≤ p)
    (ho : IsOpen U) {F : E n → E n}
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict U)) :
    ∃ u G, wp_zero p U u G ∧ ∀ φ Φ, wp_zero p U φ Φ →
      (∫ x in U, ‖F x + G x‖ ^ p) ≤ ∫ x in U, ‖F x + Φ x‖ ^ p := by
  let s := {A : E n → E n | ∃ φ, test U φ ∧ A = F + gradient φ}
  have hs : s.Nonempty := by
    have hzero : test U 0 :=
      ⟨contDiff_zero_fun, .zero, by simp only [tsupport_zero, empty_subset]⟩
    exact ⟨_, _, hzero, rfl⟩
  have hlp : ∀ A ∈ s, MemLp A (ENNReal.ofReal p) (volume.restrict U) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact hF.add (hφ.memLp_gradient _)
  have hmid : ∀ A ∈ s, ∀ B ∈ s, (fun x => (1 / 2 : ℝ) • (A x + B x)) ∈ s := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact midpoint_shifted_tests F hφ hψ
  obtain ⟨A, hA, hc, hmin⟩ := exists_minimal_gradient hp hs hlp hmid
  choose v hv heq using hA
  simp only [heq, add_sub_add_left_eq_sub] at hc
  obtain ⟨u, G, hu, hG⟩ := exists_test_limit_of_poincare hC hp ho hv hc
  refine ⟨u, G, hu, ?_⟩
  intro φ Φ hz
  refine gradient_energy_le_of_tests hF hz ?_
  intro ψ hψ
  refine hmin (F + gradient ψ) ⟨ψ, hψ, rfl⟩ (F + G) (hF.add hu.1.2.2.2.1) ?_
  simpa only [heq, add_sub_add_left_eq_sub] using hG

end ASU
