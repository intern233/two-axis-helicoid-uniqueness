import TwoAxisHelicoid.PaperAllSufficientlyFarMaterialInAThinSpatialEquatorialBandInEveryCompactRescaledAnnulusOfAnUnmarkedOriginalSurfaceHasArbitrarilySmallRescaledCurvatureAndArbitrarilySmallTilt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- One fixed open angular band works at every sufficiently large radius
on the original surface, measured relative to its own sampled central plane.
The same bound controls all sheets, even when their number is not bounded. -/
theorem every_far_equatorial_material_point_of_an_unmarked_original_surface_has_arbitrarily_small_physical_radius_times_curvature_and_gauss_line_tilt_in_its_own_scale
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {ε:ℝ} (ep:0<ε) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃R>0,∀p:s.carrier,R < ‖X p‖ →
      let a:=‖X p‖⁻¹
      |inner ℝ (a • X p) (u a)| < δ →
      ‖X p‖*surfaceCurvatureScale s.position p<ε ∧
        (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε) := by
  intro X
  obtain ⟨δ,dp,all⟩ := all_original_material_in_a_thin_equatorial_band_of_every_bounded_rescaled_annulus_is_uniformly_arbitrarily_flat_and_nearly_parallel_to_the_moving_sampled_central_plane s normal choice (r:=1) (R:=1) zero_lt_one ep
  refine ⟨δ,dp,δ⁻¹,inv_pos.mpr dp,?_⟩
  intro p far a eq
  have np : 0<‖X p‖ := (inv_pos.mpr dp).trans far
  have ap : 0<a := inv_pos.mpr np
  have small : a<δ := by
    change (‖X p‖)⁻¹<δ
    simpa only [inv_inv] using (inv_lt_inv₀ np (inv_pos.mpr dp)).2 far
  have sphere : ‖a • X p‖=1 := by rw [norm_smul,Real.norm_of_nonneg ap.le];exact inv_mul_cancel₀ np.ne'
  obtain ⟨cv,dir⟩:=all a ⟨ap,small⟩ p (show ‖a • X p‖∈Icc 1 1 by rw [sphere];exact ⟨le_rfl,le_rfl⟩) eq
  have scaled:=mul_lt_mul_of_pos_left cv np
  change ‖X p‖*surfaceCurvatureScale s.position p < ‖X p‖*(ε*‖X p‖⁻¹) at scaled
  have id : ‖X p‖*(ε*‖X p‖⁻¹)=ε := by field_simp
  exact ⟨scaled.trans_eq id,dir⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_far_equatorial_material_point_of_an_unmarked_original_surface_has_arbitrarily_small_physical_radius_times_curvature_and_gauss_line_tilt_in_its_own_scale
