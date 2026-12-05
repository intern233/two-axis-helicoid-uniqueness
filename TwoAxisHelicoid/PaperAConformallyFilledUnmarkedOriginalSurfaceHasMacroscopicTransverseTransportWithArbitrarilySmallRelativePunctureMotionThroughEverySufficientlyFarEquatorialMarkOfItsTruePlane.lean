import TwoAxisHelicoid.PaperEveryDistantEquatorialMaterialMarkOnAnyConformallyFilledUnmarkedOriginalSurfaceIsTheCenterOfAnEmbeddedArbitrarilyWideBoundedDistortionLogarithmicPunctureDiskInItsTrueFixedPlane
import TwoAxisHelicoid.PaperArbitrarilyWideLogDisksOnAnyDistantLowMaterialSheetAreEmbeddedChartsOfTheActualComplexPuncture
import TwoAxisHelicoid.PaperLargeBoundedDistortionDisksInTheTruePuncturedPlaneHaveUniformlySmallRelativeCentralOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff unitInterval
/-- Every sufficiently distant and sufficiently low original point can
move by the fixed projected factor exp(1) while its actual puncture
coordinate moves by less than any prescribed fraction of its own size.
The relative bound holds throughout the same real material path. -/
theorem every_distant_low_material_mark_of_an_arbitrary_conformally_filled_unmarked_original_surface_moves_by_a_fixed_macroscopic_projected_factor_with_arbitrarily_small_relative_conformal_puncture_motion
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){T:ChartedSpace ℂ M}(hc:IsComplexStructureOf M N T)
    (E:PuncturedComplexEnd M)(atlas:letI:=T;E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    :
    let P:=concentrationPlaneProjection mu
    ∀ε>0,∃B>0,∃η>0,∀p:M,B≤‖P p‖→|inner ℝ m (p:E3)|≤η*‖P p‖→
      ∃γ:C(unitInterval,M),γ 0=p ∧ ∀t:unitInterval,
        P (γ t:E3)=exp ((t:ℝ):ℂ)*P p ∧ γ t∈E.coord.source ∧
        ‖E.coord (γ t)-E.coord p‖<ε*‖E.coord p‖:=by
  intro P ε ep
  obtain ⟨D,dp,distortion⟩:=every_large_bounded_distortion_puncture_avoiding_disk_has_small_relative_central_oscillation (K:=4) (by norm_num) ep
  have pos:0<D:=zero_lt_one.trans dp
  let R:=D+1
  have wider:D<R:=lt_add_one _
  obtain ⟨B,bp,η,ηp,disks⟩:=every_distant_mark_in_a_positive_equatorial_cone_of_one_conformally_filled_unmarked_original_surface_has_an_arbitrarily_wide_bounded_distortion_log_disk_about_it_in_the_true_fixed_spiral_plane
    s hs j jp normal hc E atlas mu fixed R (pos.trans wider)
  refine ⟨B,bp,η,ηp,?_⟩
  intro p far low
  obtain ⟨f,e,dom,ef,base,fc,inside,proj,regular⟩:=disks p far low
  have openD:closedBall (0:ℂ) D⊆ball 0 R:=closedBall_subset_ball wider
  have small:=distortion e (dom ▸ openD) (fun z hz=>by
    rw [show e z=E.coord (f z) from congrFun ef z]
    exact E.coord_ne_zero (inside (openD (ball_subset_closedBall hz)))) (fun z _ hi=>(regular z (openD (mem_closedBall_zero_iff.mpr hi))).1.of_le (by norm_num))
    (fun z _ hi=>(regular z (openD (mem_closedBall_zero_iff.mpr hi))).2)
  let c:=fun t:unitInterval=>((t:ℝ):ℂ)
  have cc:Continuous c:=Complex.continuous_ofReal.comp continuous_subtype_val
  have unit(t:unitInterval):c t∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall_zero_iff]
    simpa only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1] using t.property.2
  have inR(t:unitInterval):c t∈ball (0:ℂ) R:=openD (closedBall_subset_closedBall dp.le (unit t))
  let γ:C(unitInterval,M):=⟨f ∘ c,fc.comp_continuous cc inR⟩
  refine ⟨γ,base,?_⟩
  intro t
  refine ⟨proj _ (inR t),inside (inR t),?_⟩
  have val:=small _ (unit t)
  simpa only [ef,Function.comp_apply,base,γ,ContinuousMap.coe_mk] using val
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_distant_low_material_mark_of_an_arbitrary_conformally_filled_unmarked_original_surface_moves_by_a_fixed_macroscopic_projected_factor_with_arbitrarily_small_relative_conformal_puncture_motion
