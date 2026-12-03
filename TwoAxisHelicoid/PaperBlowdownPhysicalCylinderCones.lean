import TwoAxisHelicoid.PaperBlowdownCompactConeTilt
import TwoAxisHelicoid.PaperConeTiltCoordinateBounds

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology

def horizontalPhysicalProjection : E3 →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap

/-- All directions with fixed finite height-to-radius ratio. -/
def compactCylinderDirections (C : ℝ) : Set E3 :=
  sphere 0 1 ∩ {x | |x 2|≤C*‖horizontalPhysicalProjection x‖}

theorem isCompact_cylinder_directions (C : ℝ) : IsCompact (compactCylinderDirections C) := by
  have h : Continuous (fun x:E3 => x 2) := (continuous_apply 2).comp surfaceCartesianEquiv.continuous
  exact (isCompact_sphere (0:E3) 1).inter_right (isClosed_le h.abs (continuous_const.mul horizontalPhysicalProjection.continuous.norm))

/-- Regular horizontal limit planes off the singular axis imply uniform
smallness of the true normal tilt on every bounded-height/radius cone. -/
theorem cylinder_tilt_of_regular_horizontal_blowdowns (s : PaperSurface)
    {N : E3→E3} (normal : IsGeometricUnitNormalField s.image N) (C : ℝ)
    (planes : HasRegularHorizontalBlowdownsOn s (compactCylinderDirections C))
    {k : ℝ} (kp : 0<k) :
    ∃ R : ℝ, ∀ q : s.image, R<‖horizontalPhysicalProjection q‖ →
      |(q:E3) 2|≤C*‖horizontalPhysicalProjection q‖ →
      Real.sqrt (1-(N q 2)^2)<k := by
  obtain ⟨B,estimate⟩ := uniform_normal_tilt_on_compact_directions s normal (isCompact_cylinder_directions C) planes k kp
  refine ⟨‖horizontalPhysicalProjection‖*(|B|+1)+1,?_⟩
  rintro ⟨q,p,rfl⟩ large band
  let x := coordinateToEuclidean (s.position p)
  change ‖horizontalPhysicalProjection‖*(|B|+1)+1 < ‖horizontalPhysicalProjection x‖ at large
  change |x 2|≤C*‖horizontalPhysicalProjection x‖ at band
  have far : |B|+1<‖x‖ := by
    by_contra! small
    have bound := horizontalPhysicalProjection.le_opNorm x
    linarith [mul_le_mul_of_nonneg_left small (norm_nonneg horizontalPhysicalProjection)]
  have positive : 0<‖x‖ := by linarith [abs_nonneg B]
  apply estimate p (by change B≤‖x‖;linarith [le_abs_self B])
  refine ⟨?_,?_⟩
  · change dist (‖x‖⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),inv_mul_cancel₀ positive.ne']
  · change |(‖x‖⁻¹ • x) 2|≤C*‖horizontalPhysicalProjection (‖x‖⁻¹ • x)‖
    have eq : (‖x‖⁻¹ • x) 2=‖x‖⁻¹*x 2 := rfl
    rw [eq,abs_mul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive)]
    calc
      _ ≤ ‖x‖⁻¹*(C*‖horizontalPhysicalProjection x‖) := mul_le_mul_of_nonneg_left band (inv_nonneg.mpr positive.le)
      _ = _ := by ring

end TwoAxisHelicoid.Paper
