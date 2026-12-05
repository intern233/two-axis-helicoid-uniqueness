import TwoAxisHelicoid.PaperTheSignedCartesianCoordinatesCenteredAtATrueColumnIdentifyItsRadianRaysWithTheCMPhysicalBandMapAndPreserveAllAmbientDistances
import TwoAxisHelicoid.PaperEqualDifferentialSpeedsControlAllSufficientlyShortMaterialChords
import TwoAxisHelicoid.PaperSharpCenteredPhysicalSlopeBoundsControlAllPairsOfPointsOnALiftedPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem a_true_normal_close_to_either_pole_forces_small_centered_height_chords_relative_to_the_true_horizontal_projection_of_the_original_surface
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){δ:ℝ}(dp:0<δ)(ds:δ≤1/4)(p:s.carrier):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let P:=concentrationPlaneProjection unit
    let n:=N (coordinateToEuclidean (s.position p))
    (‖n-m‖≤δ ∨ ‖n+m‖≤δ) → ∀ᶠ q in 𝓝 p,
      |inner ℝ (X q-X p) m|≤(4*δ)*dist (P (X q)) (P (X p)):=by
  intro X P n tilt
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let e:=chartAt ℂ p
  let F:=X ∘ e.symm
  let D:=fderiv ℝ F (e p)
  let T: E3→L[ℝ]E3:=(innerSL ℝ m).smulRight m
  obtain ⟨df,inj,tangent⟩:=scaled_original_surface_smooth_normal_chart s orth ap p
  have der:HasFDerivAt F D (e p):=(df.differentiableAt (by simp)).hasFDerivAt
  have d_inj:Injective (δ • D):=by
    intro u v h
    exact inj ((smul_right_injective _ dp.ne') (show δ • D u=δ • D v from h))
  have law(x:E3):‖T x‖=|inner ℝ x m|:=by
    change ‖inner ℝ m x • m‖=_
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs,real_inner_comm]
  have speed(v:ℂ):‖(T.comp D) v‖≤‖(δ • D) v‖:=by
    change ‖T (D v)‖≤‖δ • D v‖
    rw [law,norm_smul,Real.norm_of_nonneg dp.le]
    have zt:inner ℝ (D v) n=0:=tangent v
    rcases tilt with up|down
    · have rr:=abs_real_inner_le_norm (D v) (m-n)
      rw [inner_sub_right,zt,sub_zero,norm_sub_rev m n] at rr
      exact rr.trans (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left up (norm_nonneg (D v)))
    · have rr:=abs_real_inner_le_norm (D v) (n+m)
      rw [inner_add_right,zt,zero_add] at rr
      exact rr.trans (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left down (norm_nonneg (D v)))
  have near:=equal_differential_speeds_bound_centered_chords (der.const_smul δ) (T.hasFDerivAt.comp (e p) der) d_inj speed (by norm_num:1<(2:ℝ))
  have ps:=mem_chart_source ℂ p
  have cp:Tendsto e (𝓝 p) (𝓝 (e p)):=e.continuousAt ps
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  filter_upwards [cp.eventually near,e.open_source.mem_nhds ps] with q h qs
  change dist (T (X (e.symm (e q)))) (T (X (e.symm (e p))))≤2*dist (δ • X (e.symm (e q))) (δ • X (e.symm (e p))) at h
  rw [e.left_inv qs,e.left_inv ps,dist_eq_norm,←T.map_sub,law,dist_smul₀,Real.norm_of_nonneg dp.le,dist_eq_norm] at h
  let u:=X q-X p
  have tri:‖u‖≤‖P u‖+|inner ℝ u m|:=by
    calc ‖u‖=‖concentrationPlaneInclusion unit (P u)+inner ℝ u m • m‖:=congrArg norm (dec u).symm
      _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties unit).2.2.2,norm_smul,unit,mul_one,Real.norm_eq_abs])
  change |inner ℝ u m|≤2*(δ*‖u‖) at h
  rw [dist_eq_norm,←P.map_sub]
  change |inner ℝ u m|≤(4*δ)*‖P u‖
  nlinarith only [h,mul_le_mul_of_nonneg_left tri dp.le,mul_le_mul_of_nonneg_right ds (abs_nonneg (inner ℝ u m))]
theorem any_actual_continuous_track_with_nearly_polar_normals_and_lipschitz_true_projection_has_proportionally_small_true_height_oscillation
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){δ:ℝ}(dp:0<δ)(ds:δ≤1/4)(γ:C(unitInterval,s.carrier))(C:ℝ):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let H:=fun t:unitInterval=>inner ℝ (X (γ t)) m
    let P:=concentrationPlaneProjection unit
    (∀t,let n:=N (coordinateToEuclidean (s.position (γ t)));‖n-m‖≤δ ∨ ‖n+m‖≤δ) →
    (∀u t:unitInterval,dist (P (X (γ u))) (P (X (γ t)))≤C*dist u t) →
    ∀u t:unitInterval,|H u-H t|≤(4*δ*C)*dist u t:=by
  intro X H P tilt bound
  apply unit_interval_centered_speed_bounds_control_every_pair H
  intro t
  filter_upwards [((γ.continuous.tendsto t).eventually (a_true_normal_close_to_either_pole_forces_small_centered_height_chords_relative_to_the_true_horizontal_projection_of_the_original_surface s normal ap unit dp ds (γ t) (tilt t)))] with u near
  rw [inner_sub_left] at near
  change |H u-H t|≤(4*δ)*dist (P (X (γ u))) (P (X (γ t))) at near
  exact near.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (bound u t) (by positivity:0≤4*δ))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_normal_close_to_either_pole_forces_small_centered_height_chords_relative_to_the_true_horizontal_projection_of_the_original_surface
#print axioms TwoAxisHelicoid.Paper.any_actual_continuous_track_with_nearly_polar_normals_and_lipschitz_true_projection_has_proportionally_small_true_height_oscillation
