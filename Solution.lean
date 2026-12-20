module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

public import SurfaceEnergies.Frozen.ReplacementEnergyIdentity
public import SurfaceEnergies.Frozen.OscillationDecay
public import SurfaceEnergies.Frozen.UniversalRegularity
public import SurfaceEnergies.Frozen.HolderAndPrecompact
public import SurfaceEnergies.Frozen.ExponentRange
public import SurfaceEnergies.Frozen.BarrierNotMem
public import SurfaceEnergies.Frozen.NoLinearGrowth
public import SurfaceEnergies.Supporting.UnboundedFreeBoundaryRatio
public import SurfaceEnergies.Frozen.SmallOrBoundedGradient
public import SurfaceEnergies.Frozen.LogLipschitz

/-!
# Proofs of the Palomar statements

Each proof applies the corresponding library theorem with its full type unchanged.
This module and the independent Challenge are compiled separately.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SurfaceEnergies.Palomar
@[expose] public section
namespace ASU

/-- Euclidean coordinates, with canonical volume. -/
@[reducible] def E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth compactly supported test in U. -/
def test {n : ℕ} (U : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- W¹ᵖ on U with weak gradient G, tested in every direction. -/
def wp {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  2 ≤ p ∧ IsOpen U ∧
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
  MemLp G (ENNReal.ofReal p) (volume.restrict U) ∧
  ∀ φ : E n → ℝ, test U φ → ∀ d : E n,
    (∫ x in U, u x * (fderiv ℝ φ x) d) = -(∫ x in U, ⟪G x, d⟫ * φ x)

/-- Open test region compactly contained in Ω. -/
def interior_region {n : ℕ} (U Ω : Set (E n)) : Prop :=
  IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ Ω

/-- Local Sobolev membership with the same weak gradient on all inner regions. -/
def wp_loc {n : ℕ} (p : ℝ) (Ω : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  2 ≤ p ∧ IsOpen Ω ∧ ∀ U, interior_region U Ω → wp p U u G

/-- Closure of smooth compactly supported functions in W¹ᵖ. -/
def wp_zero {n : ℕ} (p : ℝ) (U : Set (E n)) (u : E n → ℝ) (G : E n → E n) : Prop :=
  wp p U u G ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, test U φ ∧
    eLpNorm (u - φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε ∧
    eLpNorm (G - gradient φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε

/-- The same continuous representative supplies every pointwise datum. -/
def representative {n : ℕ} (Ω : Set (E n)) (u v : E n → ℝ) : Prop :=
  v =ᵐ[volume.restrict Ω] u ∧ ContinuousOn v Ω

/-- Boundary of the positivity set of the representative, restricted to Ω. -/
def free_boundary {n : ℕ} (Ω : Set (E n)) (v : E n → ℝ) : Set (E n) :=
  frontier {x | x ∈ Ω ∧ 0 < v x} ∩ Ω

end ASU
end

public section

/-- §2. Real Euclidean space in positive dimension. -/
@[expose, reducible] def Point (n : ℕ+) := EuclideanSpace ℝ (Fin n)

/-- §2. Scalar smooth tests compactly supported inside the testing domain. -/
@[expose] def is_test {n : ℕ+} (U : Set (Point n)) (φ : Point n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- §2. The graph of the distributional gradient in two Lebesgue L² spaces. -/
@[expose, reducible] def H1 {n : ℕ+} (U : Set (Point n)) :=
  {z : Lp ℝ 2 (volume.restrict U) × Lp (Point n) 2 (volume.restrict U) //
    IsOpen U ∧ ∀ φ, is_test U φ → ∀ i : Fin n,
      (∫ x in U, z.1 x * gradient φ x i) = -(∫ x in U, z.2 x i * φ x)}

/-- §2. H¹₀ membership by approximation of a Sobolev class in both L² norms. -/
@[expose] def zero_trace {n : ℕ+} (U : Set (Point n)) (f : Point n → ℝ) : Prop :=
  ∃ w : H1 U, (f =ᵐ[volume.restrict U] w.val.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ, is_test U φ ∧
      eLpNorm (fun x => w.val.1 x - φ x) 2 (volume.restrict U) +
      eLpNorm (fun x => w.val.2 x - gradient φ x) 2 (volume.restrict U) < ENNReal.ofReal ε

/-- §2. Weak Laplace equation together with the full Dirichlet condition. -/
@[expose] def is_replacement {n : ℕ+} {U : Set (Point n)} (u h : H1 U) : Prop :=
  (∀ φ, is_test U φ → (∫ x in U, ⟪h.val.2 x, gradient φ x⟫) = 0) ∧
  zero_trace U (fun x => h.val.1 x - u.val.1 x)

/-- §2, (2.1). Graph of the signed Lebesgue integral, excluding infinity minus infinity. -/
@[expose] def has_energy {n : ℕ+} (σ : ℝ → ℝ) (U : Set (Point n))
    (f : Point n → ℝ) (g : Point n → Point n) (e : EReal) : Prop :=
  let F := fun x => ‖g x‖ ^ 2 / 2 + σ (f x)
  let pos := ∫⁻ x in U, ENNReal.ofReal (F x)
  let neg := ∫⁻ x in U, ENNReal.ofReal (-F x)
  AEMeasurable F (volume.restrict U) ∧ (pos ≠ ⊤ ∨ neg ≠ ⊤) ∧
    e = (pos : EReal) - (neg : EReal)

/-- §2. Local H¹ comparison on relatively compact open sets. -/
@[expose] def local_minimizer {n : ℕ+} (σ : ℝ → ℝ) (Ω : Set (Point n))
    (u : Point n → ℝ) (G : Point n → Point n) : Prop :=
  ASU.wp_loc 2 Ω u G ∧
  ∀ U, ASU.interior_region U Ω →
    ∃ J : ℝ, has_energy σ U u G (J : EReal) ∧
      ∀ (v : Point n → ℝ) (H : Point n → Point n),
        ASU.wp 2 U v H → ASU.wp_zero 2 U (v - u) (H - G) →
          ∃ K : EReal, has_energy σ U v H K ∧ (J : EReal) ≤ K

/-- §2. A bounded smooth domain, locally given by a regular smooth sublevel set. -/
@[expose] def smooth_domain {n : ℕ+} (Ω : Set (Point n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ W : Set (Point n), IsOpen W ∧ x ∈ W ∧
      ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g W ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
        ∀ y ∈ W, y ∈ Ω ↔ g y < 0

/-- §3. The finite weighted moment, without taking a p-th root. -/
@[expose] def has_bracket (σ : ℝ → ℝ) (p r b : ℝ) : Prop :=
  let f := fun t : ℝ => σ t / t * t ^ p
  0 < r ∧ r ≤ 1 ∧ IntegrableOn f (Ioo 0 r) ∧ b = ∫ t in Ioo 0 r, f t

/-- §3, [A] with its exponent exhibited, so it can be shared. -/
@[expose] def admissible_at (σ : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ p < 2 ∧ (∀ t, 0 ≤ σ t) ∧ AntitoneOn σ (Ioi 0) ∧
    (∀ t, t ≤ 0 → σ t = 0) ∧ ∃ b, has_bracket σ p 1 b

/-- §3, (3.2). The four-term modulus at positive radii. -/
@[expose] def has_modulus (σ : ℝ → ℝ) (p r m : ℝ) : Prop :=
  let α := min (1 / p) 1
  0 < p ∧ 0 < r ∧ r ≤ 1 ∧
  ∃ S : ℝ → ℝ,
    (∀ t ∈ Ioo (0 : ℝ) 1, has_bracket σ p (t ^ α) (S t) ∧ 0 ≤ S t) ∧
    let f := fun t => Real.sqrt (S t) / Real.sqrt t
    let g := fun t => Real.sqrt (S t) / t ^ (3 / 2 : ℝ)
    IntegrableOn f (Ioo 0 r) ∧ IntegrableOn g (Ioo r 1) ∧
    m = (∫ t in Ioo 0 r, f t) + r * (∫ t in Ioo r 1, g t) +
      r ^ α + r * Real.log r⁻¹

/-- §3, (3.3). The oscillation weight on the open unit interval. -/
@[expose] def has_weight (n : ℕ+) (σ : ℝ → ℝ) (p s w : ℝ) : Prop :=
  let α := min (1 / p) 1
  let f := fun t : ℝ => σ (s ^ α * t ^ α) * (1 - t) ^ ((n : ℕ) - 1)
  0 < p ∧ 0 < s ∧ s < 1 ∧ IntegrableOn f (Ioo 0 1) ∧
    w = (∫ t in Ioo 0 1, f t) + s ^ (2 * α - 2)

/-- §5, (5.1). Both cutoff endpoints have value zero. -/
@[expose] def logPotential (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then Real.log t⁻¹ else 0

/-- Lemma 2.1. Dirichlet energy difference for the unique replacement. -/
theorem replacement_energy_identity :
    ∀ (n : ℕ+) (R : ℝ), 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
      ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
        (∫ x in ball (0 : Point n) R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) =
          ∫ x in ball (0 : Point n) R, (‖ψ.val.2 x‖ ^ 2 - ‖h.val.2 x‖ ^ 2) :=
by exact _root_.SurfaceEnergies.replacement_energy_identity

/-- Lemma 2.2. Decay of the unnormalized squared oscillation. -/
theorem oscillation_decay :
    ∀ (n : ℕ+) (β : ℝ), 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ ψ : H1 (ball (0 : Point n) R),
        ∃ h : H1 (ball (0 : Point n) R), (∀ k, is_replacement ψ k ↔ k = h) ∧
          ∀ r : ℝ, 0 < r → r ≤ R →
            let B := fun s : ℝ => ball (0 : Point n) s
            let avg := fun s => (volume.real (B s))⁻¹ • (∫ x in B s, ψ.val.2 x)
            let osc := fun s => ∫ x in B s, ‖ψ.val.2 x - avg s‖ ^ 2
            osc r ≤ C * (r / R) ^ ((n : ℝ) + 2 * β) * osc R +
              C * (∫ x in B R, ‖ψ.val.2 x - h.val.2 x‖ ^ 2) :=
by exact _root_.SurfaceEnergies.oscillation_decay

/-- Theorem 3.1. Interior estimate with the gradient norm on B₃⁄₄. -/
theorem universal_regularity :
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
                  |f x - f y| ≤ C * (1 + L) * m) :=
by exact _root_.SurfaceEnergies.universal_regularity

/-- Remark 3.1. Rough modulus, half-Hölder estimate and locally uniform precompactness. -/
theorem holder_and_precompact :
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
                C(↥B, ℝ)))))) :=
by exact _root_.SurfaceEnergies.holder_and_precompact

/-- Remark 3.2. Weight, power integrability and admissibility of the barrier. -/
theorem exponent_range :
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
            zero_trace B (fun x => v.val.1 x - u.val.1 x))) :=
by exact _root_.SurfaceEnergies.exponent_range

/-- Remark 3.2, necessity for this barrier only. -/
theorem barrier_not_mem :
    ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ R : ℝ, 0 < R →
      let B := ball (0 : Point n) R
      ¬ ∃ w : H1 B, ∀ᵐ x ∂volume.restrict B, w.val.1 x = (R - ‖x‖) ^ min (1 / p) 1 :=
by exact _root_.SurfaceEnergies.barrier_not_mem

/-- Theorem 5.1. Failure of the distance bound at each interior free-boundary point. -/
theorem no_linear_growth :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ¬ ∃ L : ℝ, 0 < L ∧
            ∀ x ∈ ball x₀ (1/2) ∩ Ω, f x ≤ L * infDist x F :=
by exact _root_.SurfaceEnergies.no_linear_growth

/-- Theorem 5.1. Unbounded positive-phase distance ratio in every neighborhood. -/
theorem unbounded_free_boundary_ratio :
    ∀ (n : ℕ+) (Ω : Set (Point n)), smooth_domain Ω →
    ∀ (u : Point n → ℝ) (G : Point n → Point n),
      ¬ (u =ᵐ[volume.restrict Ω] 0) →
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
      local_minimizer logPotential Ω u G →
        ∃ f : Point n → ℝ, ASU.representative Ω u f ∧
          let F := ASU.free_boundary Ω f
          ∀ x₀ ∈ F, ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, 0 < L →
            ∃ x ∈ ball x₀ ρ ∩ Ω, x ≠ x₀ ∧ 0 < f x ∧
              0 < infDist x F ∧ L * infDist x F < f x :=
by exact _root_.SurfaceEnergies.unbounded_free_boundary_ratio

/-- Lemma 5.1. A single dimensional pair for the rescaled alternative. -/
theorem small_or_bounded_gradient :
    ∀ n : ℕ+, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ r a : ℝ, 0 < r → r ≤ 1/2 → 0 < a → r ^ 2 / a ^ 2 * Real.log (Real.exp 1 / r) ≤ ε →
        let B := ball (0 : Point n) 1
        let D := ball (0 : Point n) (1/8)
        ∀ (v : Point n → ℝ) (G : Point n → Point n),
          (∀ᵐ x ∂volume.restrict B, 0 ≤ v x ∧ v x ≤ 1) →
          local_minimizer (fun t => r ^ 2 / a ^ 2 * logPotential (a * t)) B v G →
          ∃ f : Point n → ℝ, (f =ᵐ[volume.restrict B] v) ∧ ASU.representative D v f ∧
            ((∀ x ∈ D, f x ≤ 1/8) ∨ eLpNorm G ⊤ (volume.restrict D) ≤ ENNReal.ofReal C) :=
by exact _root_.SurfaceEnergies.small_or_bounded_gradient

/-- Theorem 5.2. Log-Lipschitz estimate with the L² norm of u on B₃⁄₄. -/
theorem log_lipschitz :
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
                dist x y * Real.log (Real.exp 1 / dist x y)) :=
by exact _root_.SurfaceEnergies.log_lipschitz

end
end SurfaceEnergies.Palomar
end
