import TwoAxisHelicoid.PaperAccumulatingDistinctTrueSpatialHeightsOnTheNormalLineOfAnyGenuineCenteredRegularLimitDiskForceActualAreaConcentrationAtItsCenter
import TwoAxisHelicoid.PaperInTheCompactImageOfAnyTrueCenteredDiskAllSamplesSufficientlyNearASecondDiskCenterBelongToAnyPrescribedOpenPatchOfThatSecondDisk
import TwoAxisHelicoid.PaperAllGenuineNearbyMaterialTracePointsOfEveryCurvatureRegularCenteredLimitDiskHaveTrueAnalyticGraphPatchesOfOneUniformProjectedRadiusAndArbitrarilyPrescribedSmallSlope
import TwoAxisHelicoid.PaperTwoContinuousFamiliesDrawnFromAnyTwoCompatibleCenteredLimitDiskGraphsCoincideEverywhereOnAConnectedProjectedDomainOnceTheyCoincideAtOnePoint
import TwoAxisHelicoid.PaperUniformLocalMaterialInverseDisksThroughEverySufficientlyLowSeedSupplyAllCompactPlanarHeightContinuationsInsideTheOpenTrueProjectionChartRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal
/-- At a curvature regular point outside true area concentration, the full
spatial trace of the centered original surfaces has exactly the same germ
as every genuine analytic disk through that point. No secondary atlas,
sheet separation, or multiplicity-one convergence is assumed. -/
theorem CenteredOriginalLimitDisk.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let F:=coordinateToEuclidean ∘ Q.position
    let x:=F u
    let L:=materialSetTrace l (fun i=>range (Z i))
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    x∉C → 𝓝[L] x=Filter.map F (𝓝 u) := by
  classical
  intro Y Z F x L C reg no
  let n:=euclideanUnitChartNormal Q.position u
  have un:‖n‖=1:=euclideanUnitChartNormal_unit (Q.regular u iu)
  let P:=concentrationPlaneProjection un
  have pd(a b:E3):dist (P a) (P b)≤dist a b:=by
    simpa only [dist_eq_norm,map_sub,P] using (concentrationPlaneProjection_properties un).2.2.1 (a-b)
  have mem(G:CenteredOriginalLimitDisk s q b l)(w:ℂ)(iw:w∈ball (0:ℂ) G.radius):coordinateToEuclidean (G.position w)∈L:=
    materialSetTrace_contains_marked_limit (z:=fun i=>Z i (G.parameter i w)) (Eventually.of_forall fun i=>mem_range_self _) (coordinateToEuclidean.continuous.continuousAt.tendsto.comp (G.values.tendsto_at iw))
  have avoid:∃a>0,∀t:ℝ,x+t • n∈L → |t|<a → t=0:=by
    by_contra! bad
    apply no (Q.distinct_true_spatial_heights_accumulating_on_its_normal_force_original_area_concentration finer bp normal iu reg ?_)
    intro e ep
    obtain ⟨t,has,small,ne⟩:=bad e ep
    refine ⟨t,?_,ne,small⟩
    intro ε pp
    filter_upwards [has (ball (x+t • n) ε) (ball_mem_nhds _ pp)] with i ⟨_,⟨v,rfl⟩,near⟩
    exact ⟨v,near⟩
  obtain ⟨a,ae,alone⟩:=avoid
  obtain ⟨h,he,k,kp,graphs⟩:=Q.all_nearby_true_material_trace_points_have_genuine_graph_disks_of_one_uniform_projected_radius_and_arbitrarily_small_height_slope_over_its_tangent_plane finer bp normal iu reg 1 zero_lt_one
  obtain ⟨G,at0,d,dp,ds,inj,T,st,sec,_⟩:=graphs x (mem Q u iu) (by change dist x x<h;simpa only [dist_self] using he)
  let X:=coordinateToEuclidean ∘ G.position
  apply le_antisymm
  · intro U inU
    obtain ⟨j,jp,patch⟩:=G.a_compact_piece_of_any_true_disk_is_near_another_disks_interior_mark_only_inside_any_specified_patch_of_that_disk bp Q iu (isCompact_closedBall (0:ℂ) d) (closedBall_subset_ball ds) (U:=F ⁻¹' U) inU
    let e:=min j (min h (min (k/4) (a/4)))
    have ep:0<e:=lt_min jp (lt_min he (lt_min (by positivity) (by positivity)))
    have ej:e≤j:=min_le_left _ _
    have eh:e≤h:=(min_le_right _ _).trans (min_le_left _ _)
    have ek:e≤k/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ea:e≤a/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    apply Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ep)) self_mem_nhdsWithin)
    rintro y ⟨hy,yl⟩
    have close:dist y x<e:=hy
    obtain ⟨G',orig,d',d'p,d's,_,T',st',sec',lip⟩:=graphs y yl (close.trans_le eh)
    let Y':=coordinateToEuclidean ∘ G'.position
    let B:=ball (P x) (k/2)
    have xB:P x∈B:=mem_ball_self (half_pos kp)
    have near:dist (P y) (P x)<e:=(pd y x).trans_lt close
    have yB:P y∈B:=mem_ball.mpr (by linarith only [near,ek,kp])
    have sB:B⊆ball (P x) k:=ball_subset_ball (half_le_self kp.le)
    have sB':B⊆ball (P y) k:=by
      intro p hp
      apply mem_ball.mpr
      have dp':dist p (P x)<k/2:=hp
      rw [dist_comm (P y)] at near
      exact (dist_triangle p (P x) (P y)).trans_lt (by linarith only [dp',near,ek,kp])
    let f:=fun z:B=>T ⟨z.val,sB z.property⟩
    let g:=fun z:B=>T' ⟨z.val,sB' z.property⟩
    have cf:Continuous f:=T.continuous.comp (continuous_subtype_val.subtype_mk _)
    have cg:Continuous g:=T'.continuous.comp (continuous_subtype_val.subtype_mk _)
    let cx:B:=⟨P x,xB⟩
    let cy:B:=⟨P y,yB⟩
    have fx:f cx=0:=st _ rfl
    have gy:g cy=0:=st' _ rfl
    have fp(z:B):P (X (f z))=z.val:=(sec _).2
    have gp(z:B):P (Y' (g z))=z.val:=(sec' _).2
    have giy(z:B):g z∈ball (0:ℂ) G'.radius:=ball_subset_ball d's.le (sec' _).1
    let m:=Y' (g cx)
    have mL:m∈L:=mem G' (g cx) (giy _)
    let t:=inner ℝ n m-inner ℝ n x
    have pos:m=x+t • n:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un m x (gp cx)
    have bound:|t|<a:=by
      have angle:=lip (⟨P x,sB' xB⟩:ball (P y) k) (⟨P y,sB' yB⟩:ball (P y) k)
      change |inner ℝ n m-inner ℝ n (Y' (g cy))|≤1*dist (P x) (P y) at angle
      rw [gy,show Y' 0=y from orig,one_mul,dist_comm (P x)] at angle
      have base:|inner ℝ n y-inner ℝ n x|≤dist y x:=by
        rw [←inner_sub_right]
        simpa only [dist_eq_norm,un,one_mul] using abs_real_inner_le_norm n (y-x)
      change |inner ℝ n m-inner ℝ n x|<a
      calc
        _=|(inner ℝ n m-inner ℝ n y)+(inner ℝ n y-inner ℝ n x)|:=by congr 1;abel
        _≤_:=abs_add_le _ _
        _<a:=by linarith only [angle,near,base,close,ea,ae]
    have zero:=alone t (pos ▸ mL) bound
    have mx:m=x:=by simpa only [zero,zero_smul,add_zero] using pos
    let _:PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
    have agree:=two_continuous_families_on_any_preconnected_domain_drawn_from_genuine_centered_disks_with_a_common_projection_agree_everywhere_after_one_contact bp G G' P f g cf cg isOpen_ball (ball_subset_ball ds.le)
      (fun z=>(sec _).1) giy (inj.mono ball_subset_closedBall) (fun z=>(fp z).trans (gp z).symm) cx (by change X (f cx)=m;rw [fx];exact at0.trans mx.symm) cy
    have eq:X (f cy)=y:=agree.trans (by change Y' (g cy)=y;rw [gy];exact orig)
    have here:=patch (f cy) (ball_subset_closedBall (sec _).1) (by change dist (X (f cy)) x<j;rw [eq];exact close.trans_le ej)
    obtain ⟨z,zu,val⟩:=here
    exact val.trans eq ▸ zu
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic u iu).continuousAt,?_⟩
    filter_upwards [isOpen_ball.mem_nhds iu] with w iw
    exact mem Q w iw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ
