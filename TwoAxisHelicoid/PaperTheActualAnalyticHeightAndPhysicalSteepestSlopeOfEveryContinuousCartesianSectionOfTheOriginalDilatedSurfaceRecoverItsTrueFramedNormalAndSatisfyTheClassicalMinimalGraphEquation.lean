import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialProjectionSectionOfTheOriginalDilatedSurfaceHasARealAnalyticPhysicalHeightAtEveryInteriorPoint
import TwoAxisHelicoid.PaperTheSignedTrueColumnBandFrameIsAnActualGlobalOrthogonalSpatialIsometryAndItsPhysicalBandFibersRecoverBothOriginalProjectionAndCartesianHeight
import TwoAxisHelicoid.PaperTheSecondGenuineOriginalSheetIsAClassicalMinimalGraphInEveryLocalCartesianPolarChart
import TwoAxisHelicoid.PaperTheTruePhysicalHeightOfEveryTransverseRegularPrimaryPlaqueIsAnAnalyticClassicalCartesianMinimalGraphOnItsActualOpenProjectedBase
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Matrix ContDiff

theorem near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small
    {m N:E3}(unit:‖m‖=1){δ:ℝ}(tilt:‖N-m‖≤δ ∨ ‖N+m‖≤δ):
    1-δ≤|inner ℝ N m| ∧ ‖concentrationPlaneProjection unit N‖≤δ:=by
  obtain ⟨_,zero,short,_⟩:=concentrationPlaneProjection_properties unit
  have self:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  rcases tilt with up|down
  · have bd:|inner ℝ (N-m) m|≤δ:=by simpa only [unit,mul_one] using (abs_real_inner_le_norm (N-m) m).trans (by simpa [unit] using up)
    rw [inner_sub_left,self] at bd
    have ht:1-δ ≤ inner ℝ N m:=by linarith [(abs_le.mp bd).1]
    refine ⟨ht.trans (le_abs_self _),?_⟩
    simpa only [map_sub,zero,sub_zero] using (short (N-m)).trans up
  · have bd:|inner ℝ (N+m) m|≤δ:=by simpa only [unit,mul_one] using (abs_real_inner_le_norm (N+m) m).trans (by simpa [unit] using down)
    rw [inner_add_left,self] at bd
    have ht:1-δ≤ -(inner ℝ N m):=by linarith [(abs_le.mp bd).2]
    refine ⟨ht.trans (neg_le_abs _),?_⟩
    simpa only [map_add,zero,add_zero] using (short (N+m)).trans down

/-- For the original embedded surface a continuous Cartesian material section
recovers the true measured normal at each point, up to its given orientation. -/
theorem an_actual_continuous_cartesian_section_of_the_original_surface_has_analytic_minimal_height_and_recovers_the_projected_normal_from_its_slope
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1){U:Set ℂ}(op:IsOpen U)
    {f:ℂ→s.carrier}(cf:ContinuousOn f U)
    (proj:∀x∈U,concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (f x)))=x)
    (tr:∀x∈U,inner ℝ (N (coordinateToEuclidean (s.position (f x)))) m≠0):
    let X:=fun q:s.carrier=>coordinateToEuclidean (s.position q)
    let u:=fun t=>inner ℝ (a • X (f t)) m
    ∀z∈U,AnalyticAt ℝ u z ∧ MinimalGraphEquation u z ∧
      concentrationPlaneProjection unit (N (X (f z)))=
        -(inner ℝ (N (X (f z))) m) • utsMgGrad u z:=by
  intro X u z hz
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let Y:=fun t=>a • X (f t)
  have analytic:AnalyticAt ℝ u z:=by
    have r:=a_true_continuous_transverse_projection_section_of_a_dilated_material_surface_has_analytic_height s normal unit ap op cf proj
      (fun x hx=>by rw [real_inner_comm];exact tr x hx) z hz
    exact r.congr (Eventually.of_forall fun t=>real_inner_comm _ _)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  have repr:Y=ᶠ[𝓝 z] fun t=>J t+u t • m:=by
    filter_upwards [op.mem_nhds hz] with t tt
    have dd:=dec (Y t)
    change J (P (Y t))+u t • m=Y t at dd
    rw [show P (Y t)=t from proj t tt] at dd;exact dd.symm
  have ay:AnalyticAt ℝ Y z:=(J.analyticAt z |>.add (analytic.smul analyticAt_const)).congr repr.symm
  have ar:ContDiffAt ℝ ∞ (s.position ∘ f) z:=by
    have inv: s.position ∘ f = (fun t=>a⁻¹ • surfaceCartesianEquiv (Y t)):=by
      funext t;change s.position (f t)=a⁻¹ • surfaceCartesianEquiv (a • coordinateToEuclidean (s.position (f t)))
      rw [map_smul,surfaceCartesian_toEuclidean,inv_smul_smul₀ ap.ne']
    rw [inv];exact ((surfaceCartesianEquiv.contDiff.contDiffAt.comp z ay.contDiffAt).const_smul a⁻¹)
  have raw:=embedded_minimal_surface_parameter s.closedEmbedding.isEmbedding s.regular_charts s.minimal ar
  have yd:coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0:=by
    have eq:(surfaceCartesianEquiv ∘ Y)=(fun t=>a • ((s.position ∘ f) t-0)):=by
      funext t;change surfaceCartesianEquiv (a • coordinateToEuclidean (s.position (f t)))=a • (s.position (f t)-0)
      rw [map_smul,surfaceCartesian_toEuclidean,sub_zero]
    rw [eq];exact coordinate_minimal_dilation_translation ap.ne' _ raw
  obtain ⟨T,coords⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry unit (e:=-1) (Or.inr rfl)
  let R:=paperRotationCoordinates T
  have frame(x:E3):R (surfaceCartesianEquiv x)=signedTrueColumnCartesianFrame unit (-1) x:=by
    change surfaceCartesianEquiv (T (coordinateToEuclidean (surfaceCartesianEquiv x)))=_
    rw [surfaceEuclidean_toCartesian,coords,surfaceCartesian_toEuclidean]
  have shape:(fun t:ℂ=>0+R ((surfaceCartesianEquiv ∘ Y) t)) =ᶠ[𝓝 z] euclideanGraph u:=by
    filter_upwards [op.mem_nhds hz] with t ht
    rw [zero_add,Function.comp_apply,frame]
    change ![(P (Y t)).re,(P (Y t)).im,-(-1:ℝ)*inner ℝ (Y t) m]=![t.re,t.im,u t]
    rw [show P (Y t)=t from proj t ht,neg_neg,one_mul]
  have zm:=coordinate_minimal_orthogonal_affine R (paperRotationCoordinates_inner T) (0:Fin 3→ℝ) yd
  refine ⟨analytic,(euclideanGraph_zero_mean_curvature_iff analytic.contDiffAt).mp ((coordinateMeanCurvature_congr shape).symm.trans zm),?_⟩
  let n:=N (X (f z))
  have dy:HasFDerivAt Y (J+(fderiv ℝ u z).smulRight m) z:=
    (J.hasFDerivAt.add (analytic.differentiableAt.hasFDerivAt.smul_const m)).congr_of_eventuallyEq repr
  have pull: (fun t=>a⁻¹ • Y t) = X ∘ f:=by funext t;exact inv_smul_smul₀ ap.ne' _
  have per(v:ℂ):inner ℝ (J v+fderiv ℝ u z v • m) n=0:=by
    have df:HasFDerivAt (X ∘ f) (a⁻¹ • (J+(fderiv ℝ u z).smulRight m)) z:=by rw [←pull];exact dy.const_smul a⁻¹
    have dot:=normal.perpendicular (X ∘ f) z _ df (Eventually.of_forall (fun t=>⟨f t,rfl⟩)) v
    change inner ℝ (a⁻¹ • (J v+fderiv ℝ u z v • m)) n=0 at dot
    rw [real_inner_smul_left] at dot
    exact (mul_eq_zero.mp dot).resolve_left (inv_ne_zero ap.ne')
  have dot(v:ℂ):inner ℝ (J v) n=inner ℝ v (P n):=by
    let E:=normalReferencePlaneCoordinates unit
    change inner ℝ ((E v):E3) n=inner ℝ v (E.symm ((normalReferencePlane m).orthogonalProjectionOnto n))
    rw [←(normalReferencePlane m).inner_orthogonalProjectionOnto_eq_of_mem_left (E v) n]
    simpa only [E.apply_symm_apply] using E.inner_map_map v (E.symm ((normalReferencePlane m).orthogonalProjectionOnto n))
  have eq(v:ℂ):inner ℝ v (P n)= -(inner ℝ n m)*fderiv ℝ u z v:=by
    have pe:=per v
    rw [inner_add_left,real_inner_smul_left,dot,←real_inner_comm m n] at pe
    linarith
  apply Complex.ext
  · simpa [utsMgGrad,Complex.inner,Complex.real_smul] using eq 1
  · simpa [utsMgGrad,Complex.inner,Complex.real_smul] using eq I
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small
#print axioms TwoAxisHelicoid.Paper.an_actual_continuous_cartesian_section_of_the_original_surface_has_analytic_minimal_height_and_recovers_the_projected_normal_from_its_slope
