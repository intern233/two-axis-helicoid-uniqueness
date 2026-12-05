import TwoAxisHelicoid.PaperAContinuousBoundaryDiameterOfAHarmonicConformalImmersedPhysicalHalfDiskCannotCollapseToOneSpatialPoint
import TwoAxisHelicoid.PaperEveryOpenArcOnTheUnitCircleAdmitsAGenuineHolomorphicUpperHalfDiskChartWhoseEntireDiameterLandsOnThatArc
import TwoAxisHelicoid.DiskBoundaryArcUniqueness
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.HarmonicImmersionReparametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate RealInnerProductSpace

theorem no_nonempty_open_ideal_unit_circle_arc_of_one_regular_conformal_minimal_disk_has_every_full_physical_limit_equal_to_one_spatial_point
    {X:ℂ→SurfaceEuclideanSpace}
    (geom:∀z∈complexUnitDisk,HarmonicAt X z ∧
      (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z))
    {w:SurfaceEuclideanSpace}{O:Set ℂ}(op:IsOpen O)(hit:(O∩sphere 0 1).Nonempty):
    ¬∀z∈O∩sphere 0 1,Tendsto X (𝓝[complexUnitDisk] z) (𝓝 w):=by
  classical
  intro limit
  obtain ⟨u,uo,us⟩:=hit
  obtain ⟨R,rp,φ,_,φc,φO,φbd,φin⟩:=every_open_arc_about_a_unit_circle_point_has_an_actual_regular_holomorphic_upper_half_disk_chart (mem_sphere_zero_iff_norm.mp us) op uo
  let Q:=complexUnitDisk.piecewise X (fun _=>w)
  have germ {z:ℂ}(hz:z∈complexUnitDisk):Q=ᶠ[𝓝 z] X:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with b hb using piecewise_eq_of_mem _ _ _ hb
  have innergeo(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt Q z ∧
      (inner ℝ (fderiv ℝ Q z 1) (fderiv ℝ Q z I)=0 ∧ ‖fderiv ℝ Q z 1‖=‖fderiv ℝ Q z I‖) ∧ Injective (fderiv ℝ Q z):=by
    rw [(germ hz).fderiv_eq (𝕜:=ℝ),harmonicAt_congr_nhds (germ hz)]
    exact geom z hz
  have regular(z:ℂ)(zs:z∈O∩sphere 0 1):ContinuousAt Q z:=by
    have out:z∉complexUnitDisk:=fun inside=>(mem_ball.mp inside).ne (mem_sphere.mp zs.2)
    have value:Q z=w:=piecewise_eq_of_notMem _ _ _ out
    have c1:ContinuousWithinAt Q complexUnitDisk z:=by
      change Tendsto Q _ _
      rw [value]
      exact (limit z zs).congr' (by filter_upwards [self_mem_nhdsWithin] with q hq using (piecewise_eq_of_mem _ _ _ hq).symm)
    have c2:ContinuousWithinAt Q complexUnitDiskᶜ z:=by
      change Tendsto Q _ _
      rw [value]
      exact tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with q hq using (piecewise_eq_of_notMem complexUnitDisk X (fun _=>w) hq).symm)
    have both:=c1.union c2
    rw [union_compl_self,continuousWithinAt_univ] at both
    exact both
  let U:=ball (0:ℂ) R∩{q:ℂ|0<q.im}
  let c:=OpenPartialHomeomorph.ofSet U (isOpen_ball.inter (isOpen_lt continuous_const continuous_im))
  let Y:=surfaceCartesianEquiv ∘ Q
  have chart:HarmonicImmersionChart (Y ∘ φ) c:=by
    intro z hz
    change z∈U at hz
    have v:=φin z hz.2
    obtain ⟨harm,iso,inj⟩:=innergeo _ v.1
    obtain ⟨hh,cc⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
    have d: DifferentiableAt ℝ Q (φ z):=harm.1.differentiableAt (by norm_num)
    have qi:Injective (fderiv ℝ Y (φ z)):=by
      dsimp only [Y]
      rw [fderiv_comp _ surfaceCartesianEquiv.differentiableAt d,surfaceCartesianEquiv.fderiv]
      exact surfaceCartesianEquiv.injective.comp inj
    exact harmonic_immersion_reparametrization hh cc qi v.2.1 v.2.2
  have geometry(z:ℂ)(hz:z∈U):=physical_geometry_of_harmonic_immersion_chart c chart (z:=z) hz
  have back:coordinateToEuclidean ∘ ((Y ∘ φ) ∘ c.symm)=Q ∘ φ:=funext fun z=>surfaceEuclidean_toCartesian _
  apply a_physically_harmonic_conformal_immersed_upper_half_disk_cannot_have_one_constant_continuous_spatial_diameter (X:=Q ∘ φ) (w:=w) rp _ (fun z hz=>by simpa only [back] using geometry z hz)
  · intro z hz zi
    exact piecewise_eq_of_notMem complexUnitDisk X (fun _=>w) (fun inside=>(mem_ball.mp inside).ne (mem_sphere.mp (φbd z zi)))
  · intro z hz
    apply ContinuousAt.comp_continuousWithinAt _ (φc z hz)
    by_cases h:0<z.im
    · exact (innergeo _ (φin z h).1).1.1.continuousAt
    · exact regular _ ⟨φO z hz.1,φbd z (le_antisymm (le_of_not_gt h) hz.2)⟩

theorem every_connected_family_of_ideal_unit_disk_directions_with_one_common_full_physical_limit_of_a_regular_conformal_minimal_disk_is_a_singleton
    {X:ℂ→SurfaceEuclideanSpace}
    (geom:∀z∈complexUnitDisk,HarmonicAt X z ∧
      (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z))
    {w:SurfaceEuclideanSpace}{S:Set ℂ}(circle:S⊆sphere 0 1)(conn:IsPreconnected S)
    (limit:∀z∈S,Tendsto X (𝓝[complexUnitDisk] z) (𝓝 w)):S.Subsingleton:=by
  classical
  intro x hx y hy
  by_contra eq
  obtain ⟨O,op,hit,arc⟩:=circle_continuum_contains_arc circle conn hx hy eq
  exact no_nonempty_open_ideal_unit_circle_arc_of_one_regular_conformal_minimal_disk_has_every_full_physical_limit_equal_to_one_spatial_point geom op hit (fun z hz=>limit z (arc hz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_connected_family_of_ideal_unit_disk_directions_with_one_common_full_physical_limit_of_a_regular_conformal_minimal_disk_is_a_singleton
#print axioms TwoAxisHelicoid.Paper.no_nonempty_open_ideal_unit_circle_arc_of_one_regular_conformal_minimal_disk_has_every_full_physical_limit_equal_to_one_spatial_point
