import TwoAxisHelicoid.PaperAsLongAsOneFixedFrameRemainsCloseToTheOriginalMovingCentralPlanesEveryOriginalEquatorialSeedHasAFixedFrameMaterialDiskOfUniformRelativeSizeWithControlledHeightSlope
import TwoAxisHelicoid.PaperLiftingAContinuousFamilyInTrueSmallSlopeGraphDisksBoundsItsPhysicalHeightChangeByTheActualProjectedDisplacementRatherThanTheSizeOfTheBuffer
import TwoAxisHelicoid.PaperJointRadialTransportOnOneEntirePhysicalShellOfTheOriginalSurfaceReachesAPrescribedLargerProjectedCylinderAndKeepsTheSeedAdmissibleInTheNextNearbyPlaneFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- At every radius in the strip the height toll is exactly proportional
to the true projected radial displacement. Thus an invariant cone of aperture
eight times the fixed-frame normal tolerance propagates without angular loss. -/
theorem every_original_material_row_in_a_fixed_frame_close_to_the_genuine_sampled_plane_extends_jointly_by_each_small_radial_increment_while_preserving_its_signed_angular_cone_and_physical_projection
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {T:Type*}[TopologicalSpace T]:
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∀ε∈Ioc (0:ℝ) (d/64),∃δ>0,∀a∈Ioo (0:ℝ) δ,∀m:E3,∀mu:‖m‖=1,
      (‖u a-m‖≤ε ∨ ‖u a+m‖≤ε) → ∀base:C(T,s.carrier),∀ray:C(T,ℂ),(∀y,‖ray y‖=1) →
      let Y:=fun p:s.carrier=>a • X p
      let P:=concentrationPlaneProjection mu
      let H:=fun p:s.carrier=>inner ℝ (Y p) m
      (∀y,P (Y (base y))=ray y ∧ |H (base y)|≤8*ε) → ∀k∈Icc (1:ℝ) (1+d/2),
        ∃G:C(unitInterval×T,s.carrier),(∀y,G (0,y)=base y) ∧ ∀(t:unitInterval)(y:T),
          let r:=1+(t:ℝ)*(k-1)
          P (Y (G (t,y)))=r • ray y ∧ G (t,y)∈OriginalProjectionChartRegion (P ∘ Y) ∧
          |H (G (t,y))-H (base y)|≤8*ε*(r-1) ∧ |H (G (t,y))|≤8*ε*r := by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨d,dp,ds,disks⟩:=one_fixed_plane_close_to_the_true_sampled_plane_carries_actual_equatorial_original_graph_disks_with_uniform_relative_radius_and_height_slope_at_most_eight_times_the_frame_tolerance s normal choice
  refine ⟨d,dp,ds,?_⟩
  intro ε eb
  have ep:=eb.1
  have es:=eb.2
  obtain ⟨δ,δp,graphs⟩:=disks ε eb
  refine ⟨δ,δp,?_⟩
  intro a ab m mu frame base ray unit Y P H seed k kr
  let z:=fun y:T=>k • ray y
  have yc:Continuous Y:=(continuous_const (y:=a)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have zc:Continuous z:=(continuous_const (y:=k)).smul ray.continuous
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1
  have radial(c:ℝ)(hc:1≤c)(y:T):dist (c • ray y) (ray y)=c-1:=by
    rw [dist_eq_norm,show c • ray y-ray y=(c-1) • ray y by rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hc),unit,mul_one]
  have room(y:T):dist (z y) (P (Y (base y)))<d:=by
    rw [(seed y).1,show z y=k • ray y from rfl,radial k kr.1];linarith only [kr.2,dp]
  have sizes(y:T):‖Y (base y)‖∈Icc 1 (3/2:ℝ):=by
    have proj:‖P (Y (base y))‖=1:=by rw [(seed y).1,unit]
    have low:1≤‖Y (base y)‖:=proj ▸ (concentrationPlaneProjection_properties mu).2.2.1 _
    have high:‖Y (base y)‖≤1+|H (base y)|:=by calc
      ‖Y (base y)‖=‖concentrationPlaneInclusion mu (P (Y (base y)))+H (base y) • m‖:=congrArg norm (dec _).symm
      _≤_ :=(norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,proj,norm_smul,Real.norm_eq_abs,mu,mul_one])
    exact ⟨low,by linarith only [high,(seed y).2,es,ds]⟩
  obtain ⟨G,g0,law⟩:=continuous_seed_families_of_true_original_material_graph_disks_admit_a_joint_outward_lift_with_physical_height_change_bounded_by_the_actual_projected_displacement Y yc mu base base.continuous z zc dp room (fun y=>graphs a ab m mu frame (base y) (sizes y) ((seed y).2.trans (by linarith)))
  refine ⟨G,g0,?_⟩
  intro t y r
  have r1:1≤r:=by dsimp [r];nlinarith only [mul_nonneg t.2.1 (sub_nonneg.mpr kr.1)]
  have proj:AffineMap.lineMap (P (Y (base y))) (z y) (t:ℝ)=r • ray y:=by
    rw [(seed y).1,AffineMap.lineMap_apply_module]
    change (1-(t:ℝ)) • ray y+(t:ℝ) • (k • ray y)=r • ray y
    rw [smul_smul,←add_smul]
    congr 1;dsimp [r];ring
  obtain ⟨xy,reg,_,cost⟩:=law t y
  change P (Y (G (t,y)))=AffineMap.lineMap (P (Y (base y))) (z y) (t:ℝ) at xy
  change |H (G (t,y))-H (base y)|≤8*ε*dist (AffineMap.lineMap (P (Y (base y))) (z y) (t:ℝ)) (P (Y (base y))) at cost
  rw [proj,(seed y).1,radial r r1] at cost
  have tri:=abs_add_le (H (G (t,y))-H (base y)) (H (base y))
  rw [sub_add_cancel] at tri
  exact ⟨xy.trans proj,reg,cost,by nlinarith only [tri,cost,(seed y).2]⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_row_in_a_fixed_frame_close_to_the_genuine_sampled_plane_extends_jointly_by_each_small_radial_increment_while_preserving_its_signed_angular_cone_and_physical_projection
