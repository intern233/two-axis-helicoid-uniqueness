import TwoAxisHelicoid.PaperIfConnectedOriginalWindowsApproachingASpatialPointSeeEveryIdealAngleThenAllButOneFixedExactConformalRadialMeridianEntersEverySpatialNeighborhood
import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The same exact original radial meridian, with no angular tolerance, repeatedly enters every neighborhood of the prescribed nonzero column on the original first-merger filter. At most one angular direction can be exceptional. -/
theorem FirstMergerRawBlowdown.at_every_actual_nonzero_central_column_all_but_one_exact_original_conformal_radial_meridian_reach_every_spatial_neighborhood
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r))
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w n=0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃e:ℂ,‖e‖=r ∧ ∀u:ℂ,‖u‖=r→u≠e→∀U∈𝓝 w,∀ᶠ i in (D.l:Filter ℕ),
      ∃q:s.carrier,X i q∈U ∧ j q∈d.source ∧ ∃t:ℝ,1<t ∧ d (j q)=t • u:=by
  classical
  intro X
  let F:=d ∘ j
  let T:=j ⁻¹' d.source
  have Fc:ContinuousOn F T:=d.continuousOn.comp j.continuous.continuousOn (fun _ h=>h)
  apply all_but_one_exact_source_meridian_hits_every_spatial_neighborhood_of_a_point_with_connected_full_angular_capture D.l X F T Fc rp w
  intro U Uw
  obtain ⟨h,hp,inU⟩:=Metric.mem_nhds_iff.mp Uw
  let b:=min h (‖w‖/2)
  have bp:0<b:=lt_min hp (half_pos (norm_pos_iff.mpr nz))
  obtain ⟨ε,ep,_,one⟩:=raw_singular_samples_in_one_original_disk
  have cut:=D.finer (one s D.marks.positive D.marks.shrinks w nz (D.singular w ws) b bp (min_le_right _ _))
  let P:=fun i (k:ℝ×s.carrier)=>k.1∈Ioo (b/2) b ∧
    ∀q:s.carrier,X i q∈ball w (ε*b)→q∈connectedComponentIn ((X i) ⁻¹' ball w k.1) k.2
  have bundle:∀ᶠ i in (D.l:Filter ℕ),∃k,P i k:=by
    filter_upwards [cut] with i ⟨t,ts,q,_,_,cap⟩
    refine ⟨(t,q),ts,?_⟩
    simpa only [X,Function.comp_def,map_smul] using cap
  let chooseK:=fun i=>if z:∃k,P i k then z.choose else (0,o)
  have cutData:∀ᶠ i in (D.l:Filter ℕ),P i (chooseK i):=bundle.mono fun i hi=>by dsimp only [chooseK];rw [dite_eq_left hi];exact hi.choose_spec
  let C:=fun i=>connectedComponentIn ((X i) ⁻¹' ball w (chooseK i).1) (chooseK i).2
  refine ⟨C,?_,?_⟩
  · have tail:=blowdown_points_away_from_origin_in_collar d core target lim D.marks.positive (D.marks.shrinks.mono_left D.finer) (half_pos (norm_pos_iff.mpr nz)) zero_lt_one
    filter_upwards [cutData,tail] with i info tail'
    refine ⟨isPreconnected_connectedComponentIn,?_⟩
    intro q qc
    have atBall:X i q∈ball w b:=ball_subset_ball info.1.2.le (connectedComponentIn_subset ((X i) ⁻¹' ball w (chooseK i).1) (chooseK i).2 qc)
    have tri:=dist_triangle w (X i q) 0
    rw [dist_comm w (X i q),dist_zero_right,dist_zero_right] at tri
    have far:‖w‖/2≤‖a i • (j q:E3)‖:=by
      rw [jp];change ‖w‖/2≤‖X i q‖
      linarith only [tri,mem_ball.mp atBall,show b≤‖w‖/2 from min_le_right _ _]
    obtain ⟨src,lo,_⟩:=tail' (j q) far
    exact ⟨inU (ball_subset_ball (min_le_left _ _) atBall),src,lo⟩
  · intro v vn V Vv
    have mass:=every_ideal_window_has_area_at_every_given_central_plane_point s rfl normal hS j jp d rp rR ad target cofinal core lim D.finer D.marks.shrinks D.atlas D.origin D.singular D.regular D.hits D.outside flat level (⟨v,vn⟩:RoundEndIdealCircle r) V Vv
    filter_upwards [cutData,marked_concentration_has_material_sample_in_every_ball s mass (mul_pos ep bp)] with i info ⟨q,hit,inside⟩
    exact ⟨q,info.2 q inside,hit.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.at_every_actual_nonzero_central_column_all_but_one_exact_original_conformal_radial_meridian_reach_every_spatial_neighborhood
