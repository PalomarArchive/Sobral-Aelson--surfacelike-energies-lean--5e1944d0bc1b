module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint iteration for the excess

Divide by the target power of the radius.
The recurrence bounds all radii in the outer annulus directly. Contraction
then propagates that bound through the smaller annuli. -/

open Filter
open scoped Topology

namespace ASU

private theorem exists_excess_fraction {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ C * θ ^ b ≤ 1 / 2 := by
  have ht : Tendsto (fun t : ℝ => C * t ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.const_mul C
    simpa only [Real.zero_rpow hb.ne', mul_zero] using
      h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  suffices ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < 1 ∧ C * θ ^ b ≤ 1 / 2 from this.exists
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    ht.eventually (ge_mem_nhds (half_pos zero_lt_one))] with θ hθ h
  exact ⟨hθ.1, hθ.2, h⟩

private theorem excess_step {d b C K r s θ P Q : ℝ}
    (hd : 0 ≤ d) (hθ : 0 < θ) (hK : 0 ≤ K) (hr : 0 < r) (hs : 0 < s)
    (hrs : θ * s ≤ r) (hrec : P ≤ C * (r / s) ^ (d + b) * Q + K * s ^ d) :
    P / r ^ d ≤ C * (r / s) ^ b * (Q / s ^ d) + (1 / θ) ^ d * K := by
  have hratio : s / r ≤ 1 / θ := (div_le_div_iff₀ hr hθ).mpr (by rwa [mul_comm, one_mul])
  calc
    _ ≤ (C * (r / s) ^ (d + b) * Q + K * s ^ d) / r ^ d :=
      div_le_div_of_nonneg_right hrec (Real.rpow_nonneg hr.le _)
    _ = C * (r / s) ^ b * (Q / s ^ d) + (s / r) ^ d * K := by
      rw [Real.rpow_add (div_pos hr hs), Real.div_rpow hr.le hs.le, Real.div_rpow hs.le hr.le]
      field_simp
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hs.le hr.le) hratio hd) hK)

private theorem propagate_excess_bound {θ R : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    (P : ℝ → Prop) (hbase : ∀ r, θ * R ≤ r → r ≤ R → P r)
    (hstep : ∀ s, 0 < s → s ≤ R → P s → P (θ * s)) :
    ∀ r, 0 < r → r ≤ R → P r := by
  have aux (m : ℕ) : ∀ r, θ ^ m * R ≤ r → r ≤ R → P r := by
    induction m with
    | zero =>
      intro r hr hrR
      rw [pow_zero, one_mul] at hr
      exact hbase r ((mul_le_of_le_one_left hR.le hθ1.le).trans hr) hrR
    | succ m ih =>
      intro r hr hrR
      rcases le_total (θ * R) r with h | h
      · exact hbase r h hrR
      have hs : r / θ ≤ R := (div_le_iff₀ hθ).mpr (by rwa [mul_comm])
      have hm : θ ^ m * R ≤ r / θ := by
        rw [le_div_iff₀ hθ, mul_right_comm, ← pow_succ]
        exact hr
      have hs0 := (mul_pos (pow_pos hθ m) hR).trans_le hm
      simpa only [mul_div_cancel₀ _ hθ.ne'] using hstep _ hs0 hs (ih _ hm hs)
  intro r hr hrR
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hr hR) hθ1
  exact aux m r ((lt_div_iff₀ hR).mp hm).le hrR

/-- Iteration for a real target exponent. Use the recurrence on the entire
outer annulus so no separate monotonicity assumption on the excess is needed. -/
public theorem excess_iteration_rpow (d b C : ℝ) (hd : 0 ≤ d) (hb : 0 < b) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Φ : ℝ → ℝ) (K R : ℝ), 0 ≤ K → 0 < R →
      (∀ r, 0 < r → r ≤ R → 0 ≤ Φ r) →
      (∀ r s, 0 < r → r ≤ s → s ≤ R →
        Φ r ≤ C * (r / s) ^ (d + b) * Φ s + K * s ^ d) →
      ∀ r, 0 < r → r ≤ R → Φ r ≤ A * ((r / R) ^ d * Φ R + K * r ^ d) := by
  obtain ⟨θ, hθ, hθ1, hsmall⟩ := exists_excess_fraction hb C
  let D := (1 / θ) ^ d
  have hD : 0 < D := Real.rpow_pos_of_pos (one_div_pos.mpr hθ) _
  let A := C + 2 * D
  have hA : 0 < A := add_pos hC (mul_pos zero_lt_two hD)
  have hCA : C ≤ A := le_add_of_nonneg_right (by positivity)
  have hDA : 2 * D ≤ A := le_add_of_nonneg_left hC.le
  refine ⟨A, hA, ?_⟩
  intro Φ K R hK hR hpos hrec
  let Ψ := fun s => Φ s / s ^ d
  have hΨ (s) (hs : 0 < s) (hsR : s ≤ R) : 0 ≤ Ψ s :=
    div_nonneg (hpos s hs hsR) (Real.rpow_nonneg hs.le _)
  have hΨR := hΨ R hR le_rfl
  let M := A * (Ψ R + K)
  have hm : ∀ r, 0 < r → r ≤ R → Ψ r ≤ M := by
    apply propagate_excess_bound hθ hθ1 hR (fun r => Ψ r ≤ M)
    · intro r hθR hrR
      have hr := (mul_pos hθ hR).trans_le hθR
      have hc : C * (r / R) ^ b ≤ A :=
        (mul_le_of_le_one_right hC.le (Real.rpow_le_one (div_nonneg hr.le hR.le)
          ((div_le_one hR).mpr hrR) hb.le)).trans hCA
      refine (excess_step hd hθ hK hr hR hθR (hrec r R hr hrR le_rfl)).trans ?_
      unfold M
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hc hΨR)
        (mul_le_mul_of_nonneg_right (show D ≤ A by linarith only [hDA, hD]) hK)
    · intro s hs hsR hprev
      have hr := mul_pos hθ hs
      have hrs := mul_le_of_le_one_left hs.le hθ1.le
      have h := excess_step hd hθ hK hr hs le_rfl (hrec _ s hr hrs hsR)
      rw [mul_div_cancel_right₀ _ hs.ne'] at h
      have hc : C * θ ^ b * Ψ s ≤ 1 / 2 * M :=
        mul_le_mul hsmall hprev (hΨ s hs hsR) (by positivity)
      have he : 2 * D * K ≤ M :=
        (mul_le_mul_of_nonneg_right hDA hK).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hΨR) hA.le)
      exact h.trans (show C * θ ^ b * Ψ s + D * K ≤ M by linarith only [hc, he])
  intro r hr hrR
  refine ((div_le_iff₀ (Real.rpow_pos_of_pos hr d)).mp (hm r hr hrR)).trans_eq ?_
  unfold M Ψ
  rw [Real.div_rpow hr.le hR.le]
  ring

/-- The endpoint exponent is the dimension. -/
public theorem excess_iteration (n : ℕ) (b C : ℝ) (hb : 0 < b) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Φ : ℝ → ℝ) (K R : ℝ), 0 ≤ K → 0 < R →
      (∀ r, 0 < r → r ≤ R → 0 ≤ Φ r) →
      (∀ r s, 0 < r → r ≤ s → s ≤ R →
        Φ r ≤ C * (r / s) ^ ((n : ℝ) + b) * Φ s + K * s ^ n) →
      ∀ r, 0 < r → r ≤ R → Φ r ≤ A * ((r / R) ^ n * Φ R + K * r ^ n) := by
  simpa only [Real.rpow_natCast] using
    excess_iteration_rpow (n : ℝ) b C (Nat.cast_nonneg n) hb hC

end ASU
