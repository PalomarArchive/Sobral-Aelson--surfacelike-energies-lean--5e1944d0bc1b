module

public import ASU.Frozen.E

/-! # ASU. Volume and function spaces under the dilation of Lemma 2.1 -/

open MeasureTheory Set
open scoped ENNReal

namespace ASU

variable {n : ℕ} {a : ℝ}

/-- The affine change of variables is a measurable embedding. -/
public theorem measurableEmbedding_scale (ha : 0 < a) (z : E n) :
    MeasurableEmbedding (fun x : E n => z + a • x) :=
  ((Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addLeft z)).measurableEmbedding

/-- Pushing forward restricted volume introduces the reciprocal Jacobian. -/
public theorem map_volume_restrict_scale (ha : 0 < a) (z : E n) (U : Set (E n)) :
    (volume.restrict U).map (fun x => z + a • x) =
      ENNReal.ofReal ((a ^ n)⁻¹) • volume.restrict ((fun x => z + a • x) '' U) := by
  let T := fun x : E n => z + a • x
  have hT : MeasurableEmbedding T := measurableEmbedding_scale ha z
  have hvol : (volume : Measure (E n)).map T = ENNReal.ofReal ((a ^ n)⁻¹) • volume := by
    change (volume : Measure (E n)).map ((z + ·) ∘ (a • ·)) = _
    rw [← Measure.map_map (measurable_const_add z) (measurable_const_smul a),
      Measure.map_addHaar_smul volume ha.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos ha n)),
      Measure.map_smul _ (measurable_const_add z).aemeasurable,
      (measurePreserving_add_left volume z).map_eq]
  have h := hT.restrict_map volume (T '' U)
  rw [hT.injective.preimage_image, hvol, Measure.restrict_smul] at h
  exact h.symm

/-- Restricted volume on the image is the scaled pushforward of restricted volume. -/
public theorem volume_restrict_image_scale (ha : 0 < a) (z : E n) (U : Set (E n)) :
    volume.restrict ((fun x => z + a • x) '' U) =
      ENNReal.ofReal (a ^ n) • (volume.restrict U).map (fun x => z + a • x) := by
  rw [map_volume_restrict_scale ha, smul_smul, ← ENNReal.ofReal_mul (pow_pos ha n).le,
    mul_inv_cancel₀ (pow_pos ha n).ne', ENNReal.ofReal_one, one_smul]

/-- Real integrals on the image acquire the factor `a ^ n`. -/
public theorem integral_image_scale (ha : 0 < a) (z : E n) (U : Set (E n)) (f : E n → ℝ) :
    (∫ y in (fun x => z + a • x) '' U, f y) =
      a ^ n * ∫ x in U, f (z + a • x) := by
  rw [volume_restrict_image_scale ha, integral_smul_measure, ENNReal.toReal_ofReal (pow_pos ha n).le,
    (measurableEmbedding_scale ha z).integral_map, smul_eq_mul]

/-- A property holds almost everywhere on the image exactly when its pullback does. -/
public theorem ae_image_scale_iff (ha : 0 < a) (z : E n) (U : Set (E n)) (P : E n → Prop) :
    (∀ᵐ y ∂volume.restrict ((fun x => z + a • x) '' U), P y) ↔
      ∀ᵐ x ∂volume.restrict U, P (z + a • x) := by
  rw [volume_restrict_image_scale ha,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)),
    (measurableEmbedding_scale ha z).ae_map_iff]

/-- The affine pullback preserves and reflects almost everywhere measurability. -/
public theorem aemeasurable_image_scale_iff (ha : 0 < a) (z : E n) (U : Set (E n))
    {F : Type*} [MeasurableSpace F] (f : E n → F) :
    AEMeasurable f (volume.restrict ((fun x => z + a • x) '' U)) ↔
      AEMeasurable (fun x => f (z + a • x)) (volume.restrict U) := by
  rw [volume_restrict_image_scale ha,
    aemeasurable_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)),
    (measurableEmbedding_scale ha z).aemeasurable_map_iff]
  rfl

variable {F : Type*} [NormedAddCommGroup F]

/-- The affine pullback preserves and reflects integrability. -/
public theorem integrableOn_image_scale_iff (ha : 0 < a) (z : E n) (U : Set (E n))
    (f : E n → F) :
    IntegrableOn f ((fun x => z + a • x) '' U) ↔
      IntegrableOn (fun x => f (z + a • x)) U := by
  rw [IntegrableOn, volume_restrict_image_scale ha,
    integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)) ENNReal.ofReal_ne_top,
    (measurableEmbedding_scale ha z).integrable_map_iff]
  rfl

/-- The affine pullback preserves and reflects scalar and vector `MemLp` membership. -/
public theorem memLp_image_scale_iff (ha : 0 < a) (z : E n) (U : Set (E n))
    (f : E n → F) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict ((fun x => z + a • x) '' U)) ↔
      MemLp (fun x => f (z + a • x)) p (volume.restrict U) := by
  change _ ↔ MemLp (f ∘ (fun x => z + a • x)) p (volume.restrict U)
  rw [← (measurableEmbedding_scale ha z).memLp_map_measure_iff]
  constructor
  · intro h
    rw [map_volume_restrict_scale ha]
    exact h.smul_measure ENNReal.ofReal_ne_top
  · intro h
    rw [volume_restrict_image_scale ha]
    exact h.smul_measure ENNReal.ofReal_ne_top

/-- Exact norm scaling on the image, including the endpoint exponents. -/
public theorem eLpNorm_image_scale (ha : 0 < a) (z : E n) (U : Set (E n))
    (f : E n → F) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict ((fun x => z + a • x) '' U)) =
      ENNReal.ofReal (a ^ n) ^ (1 / p).toReal *
        eLpNorm (fun x => f (z + a • x)) p (volume.restrict U) := by
  rw [volume_restrict_image_scale ha,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)),
    (measurableEmbedding_scale ha z).eLpNorm_map_measure, smul_eq_mul]
  rfl

/-- Exact norm scaling for the pullback, including the endpoint exponents. -/
public theorem eLpNorm_comp_scale (ha : 0 < a) (z : E n) (U : Set (E n))
    (f : E n → F) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (z + a • x)) p (volume.restrict U) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p).toReal *
        eLpNorm f p (volume.restrict ((fun x => z + a • x) '' U)) := by
  change eLpNorm (f ∘ (fun x => z + a • x)) p (volume.restrict U) = _
  rw [← (measurableEmbedding_scale ha z).eLpNorm_map_measure, map_volume_restrict_scale ha,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos ha n))),
    smul_eq_mul]

end ASU
