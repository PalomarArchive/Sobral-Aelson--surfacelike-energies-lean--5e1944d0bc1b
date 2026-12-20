module

import ASU.Frozen.E
import ASU.Frozen.InteriorRegion
import ASU.Frozen.Test
import ASU.Frozen.Wp
import ASU.Frozen.WpLoc
import ASU.Frozen.WpZero
import ASU.Frozen.Representative
import ASU.Frozen.FreeBoundary
import SurfaceEnergies.Frozen.Point
import SurfaceEnergies.Frozen.IsTest
import SurfaceEnergies.Frozen.H1
import SurfaceEnergies.Frozen.ZeroTrace
import SurfaceEnergies.Frozen.IsReplacement
import SurfaceEnergies.Frozen.HasEnergy
import SurfaceEnergies.Frozen.LocalMinimizer
import SurfaceEnergies.Frozen.SmoothDomain
import SurfaceEnergies.Frozen.HasBracket
import SurfaceEnergies.Frozen.AdmissibleAt
import SurfaceEnergies.Frozen.HasModulus
import SurfaceEnergies.Frozen.HasWeight
import SurfaceEnergies.Frozen.LogPotential
import SurfaceEnergies.Frozen.ExtendedOscillation
import SurfaceEnergies.Frozen.PowerPotential
import SurfaceEnergies.Frozen.ExistsUniqueReplacement
import SurfaceEnergies.Frozen.ReplacementEnergyIdentity
import SurfaceEnergies.Frozen.OscillationDecay
import SurfaceEnergies.Frozen.UniversalRegularity
import SurfaceEnergies.Frozen.HolderAndPrecompact
import SurfaceEnergies.Frozen.ExponentRange
import SurfaceEnergies.Frozen.BarrierNotMem
import SurfaceEnergies.Frozen.PowerModulus
import SurfaceEnergies.Frozen.NoLinearGrowth
import SurfaceEnergies.Frozen.SmallOrBoundedGradient
import SurfaceEnergies.Frozen.LogLipschitz
import SurfaceEnergies.Frozen.HarmonicReplacement
import SurfaceEnergies.Frozen.IsReplacementIffEqHarmonicReplacement
import SurfaceEnergies.Frozen.HarmonicReplacementEnergyIdentity
import SurfaceEnergies.Frozen.HarmonicReplacementOscillationDecay
import SurfaceEnergies.Supporting.H1Ext
import SurfaceEnergies.Supporting.LogMoment
import SurfaceEnergies.Supporting.ScaledLogMoment
import SurfaceEnergies.Supporting.WeightLeBracket
import SurfaceEnergies.Supporting.ExtendedOscillationSpec
import SurfaceEnergies.Supporting.GradientEstimates
import SurfaceEnergies.Supporting.BallAverageEstimates
import SurfaceEnergies.Supporting.WeightModulus
import SurfaceEnergies.Supporting.AnnularBarrier
import SurfaceEnergies.Supporting.PhaseAndContactRay
import SurfaceEnergies.Supporting.UnboundedFreeBoundaryRatio
import SurfaceEnergies.Supporting.ScaledComparison
import SurfaceEnergies.Supporting.SubharmonicExcess
import SurfaceEnergies.Supporting.EighthScaleEstimate


/-! # Public interfaces

Check the equations defining the eight background and sixteen paper notions by
reflexivity. For every theorem, assign the public proof to the full expected type.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal
namespace ASU

example (n : ℕ) : E n =
  (EuclideanSpace ℝ (Fin n)) := rfl

example {n : ℕ} (U Ω : Set (E n)) : interior_region U Ω =
  (IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ Ω) := rfl

example {n : ℕ} (U : Set (E n)) (φ : E n → ℝ) : test U φ =
  (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U) := rfl

example {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : wp p U u G =
  (2 ≤ p ∧ IsOpen U ∧
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
  MemLp G (ENNReal.ofReal p) (volume.restrict U) ∧
  ∀ φ : E n → ℝ, test U φ → ∀ d : E n,
    (∫ x in U, u x * (fderiv ℝ φ x) d) = -(∫ x in U, ⟪G x, d⟫ * φ x)) := rfl

example {n : ℕ} (p : ℝ) (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : wp_loc p Ω u G =
  (2 ≤ p ∧ IsOpen Ω ∧ ∀ U, interior_region U Ω → wp p U u G) := rfl

example {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : wp_zero p U u G =
  (wp p U u G ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, test U φ ∧
    eLpNorm (u - φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε ∧
    eLpNorm (G - gradient φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε) := rfl

example {n : ℕ} (Ω : Set (E n)) (u v : E n → ℝ) : representative Ω u v =
  (v =ᵐ[volume.restrict Ω] u ∧ ContinuousOn v Ω) := rfl

example {n : ℕ} (Ω : Set (E n)) (v : E n → ℝ) : free_boundary Ω v =
  (frontier {x | x ∈ Ω ∧ 0 < v x} ∩ Ω) := rfl

end ASU
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace SurfaceEnergies

example (n : ℕ+) : Point n =
  (EuclideanSpace ℝ (Fin n)) := rfl

example {n : ℕ+} (U : Set (Point n)) (φ : Point n → ℝ) : is_test U φ =
  (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U) := rfl

example {n : ℕ+} (U : Set (Point n)) : H1 U =
  ({z : Lp ℝ 2 (volume.restrict U) × Lp (Point n) 2 (volume.restrict U) //
    IsOpen U ∧ ∀ φ, is_test U φ → ∀ i : Fin n,
      (∫ x in U, z.1 x * gradient φ x i) = -(∫ x in U, z.2 x i * φ x)}) := rfl

example :
    ∀ (n : ℕ+) (U : Set (Point n)) (u v : H1 U), u.val.1 = v.val.1 → u = v := SurfaceEnergies.h1_ext

example {n : ℕ+} (U : Set (Point n)) (f : Point n → ℝ) : zero_trace U f =
  (∃ w : H1 U, (f =ᵐ[volume.restrict U] w.val.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ, is_test U φ ∧
      eLpNorm (fun x => w.val.1 x - φ x) 2 (volume.restrict U) +
      eLpNorm (fun x => w.val.2 x - gradient φ x) 2 (volume.restrict U) < ENNReal.ofReal ε) := rfl

example {n : ℕ+} {U : Set (Point n)} (u h : H1 U) : is_replacement u h =
  ((∀ φ, is_test U φ → (∫ x in U, ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
  zero_trace U (fun x => h.val.1 x - u.val.1 x)) := rfl

example {n : ℕ+} (σ : ℝ → ℝ) (U : Set (Point n))
    (f : Point n → ℝ) (g : Point n → Point n) (e : EReal) : has_energy σ U f g e =
  (let F := fun x => ‖g x‖ ^ 2 / 2 + σ (f x)
  let pos := ∫⁻ x in U, ENNReal.ofReal (F x)
  let neg := ∫⁻ x in U, ENNReal.ofReal (-F x)
  AEMeasurable F (volume.restrict U) ∧ (pos ≠ ⊤ ∨ neg ≠ ⊤) ∧
    e = (pos : EReal) - (neg : EReal)) := rfl

example {n : ℕ+} (σ : ℝ → ℝ) (Ω : Set (Point n))
    (u : Point n → ℝ) (G : Point n → Point n) : local_minimizer σ Ω u G =
  (ASU.wp_loc 2 Ω u G ∧
  ∀ U, ASU.interior_region U Ω →
    ∃ J : ℝ, has_energy σ U u G (J : EReal) ∧
      ∀ (v : Point n → ℝ) (H : Point n → Point n),
        ASU.wp 2 U v H → ASU.wp_zero 2 U (v - u) (H - G) →
          ∃ K : EReal, has_energy σ U v H K ∧ (J : EReal) ≤ K) := rfl

example {n : ℕ+} (Ω : Set (Point n)) : smooth_domain Ω =
  (IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ W : Set (Point n), IsOpen W ∧ x ∈ W ∧
      ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g W ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
        ∀ y ∈ W, y ∈ Ω ↔ g y < 0) := rfl

example :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ), 0 < R → ∀ u : H1 (ball z R),
      ∃! h : H1 (ball z R), is_replacement u h := SurfaceEnergies.existsUnique_replacement

example :
    ∀ (n : ℕ+) (R : ℝ), 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
      ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
        (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
          ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) := SurfaceEnergies.replacement_energy_identity

example :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
        ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
          ∀ r : ℝ, 0 < r → r ≤ R →
            let B := fun s : ℝ => ball (0 : Point n) s
            let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
            let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
            osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
              C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) := SurfaceEnergies.oscillation_decay

example (σ : ℝ → ℝ) (p r b : ℝ) : has_bracket σ p r b =
  (let f := fun t : ℝ => σ t / t * t ^ p
  0 < r ∧ r ≤ 1 ∧ IntegrableOn f (Ioo 0 r) ∧ b = ∫ t in Ioo 0 r, f t) := rfl

example (σ : ℝ → ℝ) (p : ℝ) : admissible_at σ p =
  (0 < p ∧ p < 2 ∧ (∀ t, 0 ≤ σ t) ∧ AntitoneOn σ (Ioi 0) ∧
    (∀ t, t ≤ 0 → σ t = 0) ∧ ∃ b, has_bracket σ p 1 b) := rfl

example (σ : ℝ → ℝ) (p r m : ℝ) : has_modulus σ p r m =
  (let α := min (1 / p) 1
  0 < p ∧ 0 < r ∧ r ≤ 1 ∧
  ∃ S : ℝ → ℝ,
    (∀ t ∈ Ioo (0 : ℝ) 1, has_bracket σ p (t ^ α) (S t) ∧ 0 ≤ S t) ∧
    let f := fun t => Real.sqrt (S t) / Real.sqrt t
    let g := fun t => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)
    IntegrableOn f (Ioo 0 r) ∧ IntegrableOn g (Ioo r 1) ∧
    m = (∫ t in Ioo 0 r, f t) + r * (∫ t in Ioo r 1, g t) +
      r ^ α + r * Real.log r⁻¹) := rfl

example (n : ℕ+) (σ : ℝ → ℝ) (p s w : ℝ) : has_weight n σ p s w =
  (let α := min (1 / p) 1
  let f := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
  0 < p ∧ 0 < s ∧ s < 1 ∧ IntegrableOn f (Ioo 0 1) ∧
    w = (∫ t in Ioo 0 1, f t) + s ^ (2 * α - 2)) := rfl

example :
    ∀ (n : ℕ+) (p : ℝ) (σ : ℝ → ℝ), admissible_at σ p →
      ∀ s ∈ Ioo (0 : ℝ) 1,
        let α := min (1 / p) 1
        ∃ w b : ℝ, has_weight n σ p s w ∧ has_bracket σ p (s ^ α) b ∧
          w ≤ (1 / α) * s⁻¹ * b + s ^ (2 * α - 2) := SurfaceEnergies.weight_le_bracket

example :
    ∀ (n : ℕ+) (p : ℝ), 0 < p →
      IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 1) ∧
      (p < 2 →
        (∀ σ : ℝ → ℝ, admissible_at σ p →
          ∃ w : ↥(Ioo (0 : ℝ) 1) → ℝ, (∀ s : ↥(Ioo (0 : ℝ) 1), has_weight n σ p s.val (w s)) ∧ Antitone w) ∧
        (∀ R : ℝ, 0 < R →
          let B := ball (0 : Point n) R
          let ψ := fun x : Point n => (R - ‖x‖) ^ min (1 / p) 1
          zero_trace B ψ ∧
          ∀ u : H1 B, ∃ h v : H1 B, (∀ k, is_replacement u k ↔ k = h) ∧
            (∀ᵐ x ∂volume.restrict B, v.val.1 x = h.val.1 x + ψ x) ∧
            zero_trace B (fun x => v.val.1 x - u.val.1 x))) := SurfaceEnergies.exponent_range

example :
    ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ R : ℝ, 0 < R →
      let B := ball (0 : Point n) R
      ¬ ∃ w : H1 B, ∀ᵐ x ∂volume.restrict B, w.val.1 x = (R - ‖x‖) ^ min (1 / p) 1 := SurfaceEnergies.barrier_not_mem

example {n : ℕ+} (G : Point n → Point n)
    (x : Point n) (s : {r : ℝ // 0 < r}) : extended_oscillation G x s =
  (⨅ a : Point n, (eLpNorm (fun y => G y - a) 2 (volume.restrict (ball x s.val))) ^ 2) := rfl

example :
    ∀ (n : ℕ+) (x : Point n) (s : ℝ) (hs : 0 < s), ∀ G : Point n → Point n,
      let B := ball x s
      let μ := volume.restrict B
      (MemLp G 2 μ →
        let m := (volume.real B)⁻¹ • (∫ y in B, G y)
        IntegrableOn G B ∧ IntegrableOn (fun y => ‖G y - m‖ ^ 2) B ∧
          extended_oscillation G x ⟨s, hs⟩ = ENNReal.ofReal (∫ y in B, ‖G y - m‖ ^ 2)) ∧
      (¬ MemLp G 2 μ → extended_oscillation G x ⟨s, hs⟩ = ⊤) := SurfaceEnergies.extended_oscillation_spec

example :
    ∀ n : ℕ+, ∃ A : ℝ, 0 < A ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
        ∀ σ : ℝ → ℝ, admissible_at σ p →
          let B := fun (x : Point n) (s : ℝ) => ball x s
          let D := B 0 1
          let α := min (1 / p) 1
          ∃ wt : ℝ → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, has_weight n σ p s (wt s)) ∧
            (let g := fun t : ℝ => σ (t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
             IntegrableOn g (Ioo 0 1) ∧ wt 1 = (∫ t in Ioo 0 1, g t) + 1) ∧
            ∀ (u : Point n → ℝ) (G : Point n → Point n),
              (∀ᵐ y ∂volume.restrict D, 0 ≤ u y) → local_minimizer σ D u G →
              let m := fun x s => (volume.real (B x s))⁻¹ • (∫ y in B x s, G y)
              let Φ := fun x s => ∫ y in B x s, ‖G y - m x s‖ ^ 2
              (∀ x ∈ B 0 (1/2), ∀ (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R),
                R ≤ 1 → B x R ⊆ D →
                extended_oscillation G x ⟨r, hr⟩ ≤ ENNReal.ofReal C *
                  (ENNReal.ofReal ((r / R) ^ ((n : ℕ) + 1)) * extended_oscillation G x ⟨R, lt_of_lt_of_le hr hrR⟩ +
                   ENNReal.ofReal (R ^ (n : ℕ) * wt R))) ∧
              (∀ x ∈ B 0 (1/2), ∀ M : ℝ, 0 ≤ M →
                eLpNorm G 2 (volume.restrict (B x (1/2))) ≤ ENNReal.ofReal M →
                let H := Real.sqrt ((volume.real D)⁻¹ * K * (M ^ 2 + 1))
                (∀ r ∈ Ioc (0 : ℝ) (1/2),
                  Φ x r ≤ K * (M ^ 2 + 1) * r ^ (n : ℕ) * wt r) ∧
                (x ∈ B 0 (1/4) → ∀ s ∈ Ioc (0 : ℝ) (1/2),
                  Real.sqrt ((volume.real (B x s))⁻¹ * Φ x s) ≤ H * Real.sqrt (wt s) ∧
                  (∃ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2)) ∧
                  ∀ N : ℕ, 2 ^ N * s ∈ Icc (1/4 : ℝ) (1/2) →
                    ‖m x s‖ ≤ A * (M +
                      H * ∑ j ∈ Finset.range N, Real.sqrt (wt (2 ^ j * s))))) := SurfaceEnergies.gradient_estimates

example :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      ∀ (x : Point n) (s : ℝ), 0 < s → ∀ u : H1 (ball x s),
        let B := fun r : ℝ => ball x r
        let V := fun r => (volume.real (B r))⁻¹
        let m := fun r => V r * (∫ y in B r, u.val.1 y)
        let G := V s * (∫ y in B s, ‖u.val.2 y‖)
        V s * (∫ y in B s, V s * (∫ z in B s, |u.val.1 z - u.val.1 y|)) ≤ C * s * G ∧
        |m s - m (s/2)| ≤ C * s * G := SurfaceEnergies.ball_average_estimates

example :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ → ℝ, admissible_at σ p →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∃ w : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, has_weight n σ p t (w t) ∧ 1 ≤ w t) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
                ∀ x ∈ D, ∀ y ∈ D,
                  let r := dist x y
                  let g := fun t => Real.sqrt (w t)
                  let W := (∫ t in Ioo 0 r, g t) + r * (∫ t in Ioo r 1, g t / t)
                  (x = y ∧ |f x - f y| ≤ 0) ∨
                  (x ≠ y ∧ IntegrableOn g (Ioo 0 r) ∧ IntegrableOn (fun t => g t / t) (Ioo r 1) ∧
                    |f x - f y| ≤ C * (1 + L) * W) := SurfaceEnergies.weight_modulus

example :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ σ : ℝ → ℝ, admissible_at σ p →
        let B := ball (0 : Point n) 1
        let I := ball (0 : Point n) (3/4)
        let D := ball (0 : Point n) (1/4)
        ∀ (u : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
            ∃ L : ℝ, 0 ≤ L ∧ eLpNorm G 2 (volume.restrict I) = ENNReal.ofReal L ∧
              ∀ x ∈ D, ∀ y ∈ D,
                (x = y ∧ |f x - f y| ≤ 0) ∨
                (x ≠ y ∧ ∃ m, has_modulus σ p (dist x y) m ∧
                  |f x - f y| ≤ C * (1 + L) * m) := SurfaceEnergies.universal_regularity

example :
    ∀ (n : ℕ+) (p : ℝ), 0 < p → p < 2 →
      let B := ball (0 : Point n) 1
      let D := ball (0 : Point n) (1/4)
      ∃ C : ℝ, 0 < C ∧
        (∀ σ : ℝ → ℝ, admissible_at σ p → ∃ b, has_bracket σ p 1 b ∧
          (∀ r ∈ Ioc (0 : ℝ) 1, ∃ m, has_modulus σ p r m ∧
            m ≤ C * (1 + Real.sqrt b) * Real.sqrt r) ∧
          ∀ (u : Point n → ℝ) (G : Point n → Point n),
            (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer σ B u G →
            ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
              ∃ A : ℝ, 0 ≤ A ∧
                (∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ A * Real.sqrt (dist x y)) ∧
                (∀ M : ℝ, 0 ≤ M → eLpNorm G 2 (volume.restrict B) = ENNReal.ofReal M →
                  A ≤ C * (1 + M) * (1 + Real.sqrt b))) ∧
        (∀ (σ : ℕ → ℝ → ℝ) (u : ℕ → H1 B),
          (∀ k, admissible_at (σ k) p ∧ (∀ᵐ x ∂volume.restrict B, 0 ≤ (u k).val.1 x) ∧
            local_minimizer (σ k) B (u k).val.1 (u k).val.2) →
          (∃ M : ℝ, ∀ k, ∃ b, has_bracket (σ k) p 1 b ∧
            Real.sqrt (‖(u k).val.1‖ ^ 2 + ‖(u k).val.2‖ ^ 2) + b ≤ M) →
          ∃ f : ℕ → Point n → ℝ, ∃ hf : ∀ k, ASU.representative B (u k).val.1 (f k),
            IsCompact (closure (Set.range (fun k =>
              (⟨B.domRestrict (f k), continuousOn_iff_continuous_domRestrict.mp (hf k).2⟩ :
                C(↥B, ℝ)))))) := SurfaceEnergies.holder_and_precompact

example (γ : Ioo (0 : ℝ) 2) (t : ℝ) : powerPotential γ t =
  (if 0 < t then t ^ (-γ.val) else 0) := rfl

example :
    ∀ γ : Ioo (0 : ℝ) 2,
      let σ := powerPotential γ
      let J := Ioo (max 1 γ.val) 2
      let E := fun p : ℝ => min (1 - γ.val / (2 * p)) (1 / p)
      let p₀ := 1 + γ.val / 2
      p₀ ∈ J ∧ E p₀ = 2 / (2 + γ.val) ∧
      ∀ p ∈ J, E p ≤ E p₀ ∧ (E p = E p₀ ↔ p = p₀) ∧
        admissible_at σ p ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
          has_bracket σ p s (s ^ (p - γ.val) / (p - γ.val)) ∧
          ∃ m, has_modulus σ p s m ∧
            m ≤ C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ∧
            C * (s ^ (1 - γ.val / (2 * p)) + s ^ (1 / p)) ≤ 2 * C * s ^ (E p) := SurfaceEnergies.power_modulus

example (t : ℝ) : logPotential t =
  (if 0 < t ∧ t < 1 then Real.log t⁻¹ else 0) := rfl

example :
    ∀ p : ℝ, 0 < p →
      (∀ s ∈ Ioc (0 : ℝ) 1,
        has_bracket logPotential p s
          (s ^ p / p * (1 / p + Real.log s⁻¹))) ∧
      (p < 2 → admissible_at logPotential p) := SurfaceEnergies.log_moment

example :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧ ∀ (y : Point n) (τ a : ℝ), 0 < τ → 0 < a →
      let R := τ * (1 - (Real.exp 1)⁻¹)
      let U := {x | R < dist x y ∧ dist x y < τ}
      let K := {x | R ≤ dist x y ∧ dist x y ≤ τ}
      ∃ q : Point n → ℝ, ContinuousOn q K ∧ ContDiffOn ℝ 2 q U ∧
        (∀ x ∈ sphere y R, q x = a * τ / Real.exp 1) ∧ (∀ x ∈ sphere y τ, q x = 0) ∧
        ∀ x ∈ U, let d := τ - dist x y
                 q x = a * d * Real.sqrt (Real.log (τ / d)) ∧ 0 < q x ∧
                   q x * (-(∑ i : Fin n, gradient (fun t => gradient q t i) x i)) ≤ C * a ^ 2 := SurfaceEnergies.annular_barrier

example :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) → local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let P := {x | x ∈ Ω ∧ 0 < f x ∧ f x < 1}
          let F := ASU.free_boundary Ω f
          (∀ φ, is_test P φ →
            (∫ x in P, ⟪G x, gradient φ x⟫) = ∫ x in P, φ x / f x) ∧
          ContDiffOn ℝ 2 f P ∧
          (∀ x ∈ P, (∑ i : Fin n, gradient (fun t => gradient f t i) x i) = -(f x)⁻¹) ∧
          ∀ z ∈ F, ∃ r ∈ Ioo (0 : ℝ) (1/2), closedBall z r ⊆ Ω ∧
            (∀ x ∈ ball z r, f x < 1) ∧
            ∀ y ∈ ball z (r/4), 0 < f y →
              let τ := infDist y F
              0 < τ ∧ τ < r/4 ∧ ball y τ ⊆ P ∩ ball z (r/2) ∧
              ∃ b ∈ F, dist y b = τ ∧ ∃ a : ℝ, 0 < a ∧
                ∀ s ∈ Ioo (0 : ℝ) (τ / Real.exp 1),
                  let x := b + (s / τ) • (y - b)
                  x ∈ ball z (1/2) ∩ Ω ∧ infDist x F ≤ s ∧
                    a * s * Real.sqrt (Real.log (τ / s)) ≤ f x := SurfaceEnergies.phase_and_contact_ray

example :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, 0 < L →
            ∃ x ∈ ball x₀ ρ ∩ Ω, x ≠ x₀ ∧ 0 < f x ∧
              0 < infDist x F ∧ L * infDist x F < f x := SurfaceEnergies.unbounded_free_boundary_ratio

example :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ¬ ∃ L : ℝ, 0 < L ∧
            ∀ x ∈ ball x₀ (1/2) ∩ Ω, f x ≤ L * infDist x F := SurfaceEnergies.no_linear_growth

example :
    ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
      let d := r ^ 2 / a ^ 2
      let q := d * Real.log (Real.exp 1 / r)
      let σ := fun t => d * logPotential (a * t)
      q ≤ 1 → r ≤ a ∧ admissible_at σ 1 ∧
        ∃ b, has_bracket σ 1 1 b ∧
          b ≤ d * (1 + max (Real.log a⁻¹) 0) ∧
          d * (1 + max (Real.log a⁻¹) 0) ≤ q := SurfaceEnergies.scaled_log_moment

example :
    ∀ n : ℕ+, ∃ ε C c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧ 0 < c ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a →
        let d := r ^ 2 / a ^ 2
        let q := d * Real.log (Real.exp 1 / r)
        let σ := fun t => d * logPotential (a * t)
        let B := fun s : ℝ => ball (0 : Point n) s
        let D := B (1/4)
        q ≤ ε → ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer σ (B 1) v G →
          r ≤ a ∧ (∃ b, has_bracket σ 1 1 b ∧ b ≤ ε) ∧
          ∃ h : H1 (B (1/2)),
            (∀ φ, is_test (B (1/2)) φ → (∫ x in B (1/2), ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
            zero_trace (B (1/2)) (fun x => h.val.1 x - v x) ∧
            (∫ x in B (1/2), ‖G x - h.val.2 x‖ ^ 2) ≤ C * q ∧
            eLpNorm G 2 (volume.restrict (B (3/8))) ≤ ENNReal.ofReal C ∧
            ∃ f g : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] v) ∧
              ASU.representative (B (1/3)) v f ∧ ASU.representative (B (1/2)) h.val.1 g ∧
              (∀ x ∈ B (1/2), 0 ≤ g x ∧ g x ≤ 1) ∧
              (∀ x ∈ B (1/3), ∀ y ∈ B (1/3), |f x - f y| ≤ C * Real.sqrt (dist x y)) ∧
              (∀ x ∈ D, |f x - g x| ≤ C * ε ^ (1 / (2 * (n : ℝ) + 2))) ∧
              ((∃ x ∈ B (1/8), 1/8 < f x) →
                (∀ b : ℝ, (∀ x ∈ B (1/8), g x ≤ b) → 1/16 ≤ b) ∧
                (∀ x ∈ D, c ≤ f x) ∧
                let rhs := fun x => if a * f x < 1 then d / f x else 0
                (∀ φ, is_test D φ →
                  (∫ x in D, ⟪G x, gradient φ x⟫) = ∫ x in D, rhs x * φ x) ∧
                (∃ H : Fin n → Point n → ℝ,
                  (∀ i, LocallyIntegrableOn (H i) D ∧ ∀ φ, is_test D φ →
                    (∫ x in D, H i x * φ x) = -(∫ x in D, G x i * gradient φ x i)) ∧
                  ∀ᵐ x ∂volume.restrict D, (∑ i, H i x) = -(rhs x)) ∧
                eLpNorm rhs ⊤ (volume.restrict D) ≤ ENNReal.ofReal (C * d) ∧
                C * d ≤ C ∧
                eLpNorm G ⊤ (volume.restrict (B (1/8))) ≤ ENNReal.ofReal C) := SurfaceEnergies.scaled_comparison

example :
    ∀ n : ℕ+, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C) := SurfaceEnergies.small_or_bounded_gradient

example :
    ∀ n : ℕ+, let B := ball (0 : Point n) 1
               ∀ (u : Point n → ℝ) (G : Point n → Point n),
                 (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) →
                 local_minimizer logPotential B u G →
                 ∀ φ, is_test B φ → (∀ x ∈ B, 0 ≤ φ x) →
                   0 ≤ ∫ x in B, max (u x - 1) 0 *
                     (∑ i : Fin n, gradient (fun t => gradient φ t i) x i) := SurfaceEnergies.subharmonic_excess

example :
    ∀ n : ℕ+, ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      let B := fun s : ℝ => ball (0 : Point n) s
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict (B 1), 0 ≤ u x) → local_minimizer logPotential (B 1) u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict (B 1)] u) ∧ ASU.representative (B (3/4)) u f ∧
          ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
            eLpNorm u 2 (volume.restrict (B (3/4))) = ENNReal.ofReal L ∧
            eLpNorm u 2 (volume.restrict (B (7/8))) = ENNReal.ofReal M ∧
            let A := K * (1 + L)
            eLpNorm u ⊤ (volume.restrict (B (3/4))) ≤ ENNReal.ofReal (K * (1 + M) / 8) ∧
            eLpNorm u ⊤ (volume.restrict (B (5/8))) ≤ ENNReal.ofReal (A / 8) ∧
            ∀ z ∈ B (1/2), ∀ k : ℕ, 1 ≤ k →
              let r := (8 : ℝ)⁻¹ ^ k
              let a := A * k * r
              let v := fun x => f (z + r • x) / a
              let H := fun x => (r / a) • G (z + r • x)
              ASU.wp 2 (B 1) v H ∧
              local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) (B 1) v H ∧
              ∀ x ∈ ball z r, |f x - f z| ≤ C * A * k * r := SurfaceEnergies.eighth_scale_estimate

example :
    ∀ n : ℕ+, ∃ C : ℝ, 0 < C ∧
      let B := ball (0 : Point n) 1
      let I := ball (0 : Point n) (3/4)
      let D := ball (0 : Point n) (1/2)
      ∀ (u : Point n → ℝ) (G : Point n → Point n),
        (∀ᵐ x ∂volume.restrict B, 0 ≤ u x) → local_minimizer logPotential B u G →
        ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] u) ∧ ASU.representative D u f ∧
          ∃ L : ℝ, 0 ≤ L ∧ eLpNorm u 2 (volume.restrict I) = ENNReal.ofReal L ∧
            ∀ x ∈ D, ∀ y ∈ D,
              |f x - f y| ≤ C * (1 + L) * (if x = y then 0 else
                dist x y * Real.log (Real.exp 1 / dist x y)) := SurfaceEnergies.log_lipschitz

example {n : ℕ+}
    (z : Point n) (R : ℝ) (hR : 0 < R) (u : H1 (ball z R)) : harmonicReplacement z R hR u =
  (Classical.choose (existsUnique_replacement n z R hR u).exists) := rfl

example :
    ∀ (n : ℕ+) (z : Point n) (R : ℝ) (hR : 0 < R) (u h : H1 (ball z R)),
      is_replacement u h ↔ h = harmonicReplacement z R hR u := SurfaceEnergies.is_replacement_iff_eq_harmonicReplacement

example :
    ∀ (n : ℕ+) (R : ℝ) (hR : 0 < R) (ψ : H1 (ball (0 : Point n) R)),
      let h := harmonicReplacement 0 R hR ψ
      (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
        ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) := SurfaceEnergies.harmonicReplacement_energy_identity

example :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (hR : 0 < R) (ψ : H1 (ball (0 : Point n) R)),
        let h := harmonicReplacement 0 R hR ψ
        ∀ r : ℝ, 0 < r → r ≤ R →
          let B := fun s : ℝ => ball (0 : Point n) s
          let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
          let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
          osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
            C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) := SurfaceEnergies.harmonicReplacement_oscillation_decay

end SurfaceEnergies
end
