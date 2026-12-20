/- Modified for SurfaceEnergies from ASU revision 93fbea6d. See NOTICE.md. -/
/- Adapted from Sobral–Teixeira–Urbano for ASU. Imports relocated. See NOTICE.md. -/
module
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import ASU.Background.STU.Definitions.E

/- Source reuse: STU/Analysis/LpTranslation.lean.
New public names and the premise `1 ≤ p` preserve the existing declarations. -/


/-! Strong translation continuity for the actual global Lp carrier used after
cutoff in the source weak-Sobolev approximation. No continuity of the raw
function, finite ambient volume or representative choice is assumed. -/

public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace STU

/-- The full extended Lp norm of a raw translation difference tends to zero.
The scalar and Euclidean-vector source cases use this identical theorem. -/
theorem tendsto_eLpNorm_sub_translation_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] {p : ℝ} (hp : 1 ≤ p) {f : E n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun z : E n => eLpNorm (fun x => f (x - z) - f x)
      (ENNReal.ofReal p) volume) (𝓝 0) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  let F : Lp V (ENNReal.ofReal p) (volume : Measure (E n)) := hf.toLp f
  let T : E n → C(E n, E n) := fun z =>
    ⟨fun x => x - z, continuous_id.sub continuous_const⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (continuous_snd.sub continuous_fst)
  have hpres : ∀ z : E n, MeasurePreserving (T z) volume volume := by
    intro z
    change MeasurePreserving (fun x : E n => x - z) volume volume
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  let τ : E n → Lp V (ENNReal.ofReal p) (volume : Measure (E n)) :=
    fun z => Lp.compMeasurePreserving (T z) (hpres z) F
  have hc : Continuous τ :=
    continuous_const.compMeasurePreservingLp hT hpres ENNReal.ofReal_ne_top
  have hmem : ∀ z : E n, MemLp (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume :=
    fun z => (hf.comp_measurePreserving (hpres z)).sub hf
  have hclass (z : E n) :
      (hmem z).toLp (fun x => f (x - z) - f x) = τ z - F := by
    change ((hf.comp_measurePreserving (hpres z)).sub hf).toLp
      ((f ∘ T z) - f) = τ z - F
    rw [MemLp.toLp_sub (hf.comp_measurePreserving (hpres z)) hf,
      ← Lp.toLp_compMeasurePreserving hf (hpres z)]
  have hnorm (z : E n) : eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume =
      ‖τ z - F‖ₑ := by
    rw [← Lp.enorm_toLp (hmem z), hclass z]
  have hzero : τ 0 = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hpres 0)] with x hx
    change τ 0 x = F (x - 0) at hx
    simpa only [sub_zero] using hx
  have hcsub : Continuous (fun z => τ z - F) := hc.sub continuous_const
  have hlim : Tendsto (fun z => ‖τ z - F‖ₑ) (𝓝 (0 : E n)) (𝓝 0) := by
    simpa only [hzero, sub_self, enorm_zero] using
      (hcsub.enorm.tendsto (0 : E n))
  exact hlim.congr' (Eventually.of_forall fun z => (hnorm z).symm)

end STU
