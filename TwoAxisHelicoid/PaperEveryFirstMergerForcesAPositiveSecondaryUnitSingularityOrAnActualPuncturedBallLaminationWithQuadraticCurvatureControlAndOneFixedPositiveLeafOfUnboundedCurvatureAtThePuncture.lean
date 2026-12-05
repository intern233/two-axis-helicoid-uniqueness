import TwoAxisHelicoid.PaperAtEveryRegularPointOfAnyClosedLeafSaturatedPartOfThePrimarySupportThereIsAnActualLocallyExhaustiveCompactTransverseProductBoxOfGenuineAnalyticMinimalPlaques
import TwoAxisHelicoid.PaperEveryFirstMergerHasOneFixedActualPrimaryLeafWithInverseHeightCurvatureAtArbitrarilySmallScalesAboveTheSameTrueUnitSingularityWithoutAnyPositiveCappingPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
def HasPositiveUnitSecondarySingularity {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}
    (D:FirstMergerRawBlowdown s core a)(w n:E3):Prop:=
  ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ ∃c v:ℕ→s.carrier,∃z:E3,
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let o:=fun i=>X i (c i)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop ∧
    Tendsto (fun i=>(t i)⁻¹ • (X i (v i)-o i)) (D.l:Filter ℕ) (𝓝 z) ∧
    Tendsto (fun i=>t i*κ i (v i)) (D.l:Filter ℕ) atTop ∧ ‖z‖=1 ∧ 0< inner ℝ z n ∧
    z∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)

def HasPuncturedPrimaryLaminationWithUnboundedLeafCurvature {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}
    (D:FirstMergerRawBlowdown s core a)(w n:E3):Prop:=
  let U:=D.L∩{p:E3|0≤ inner ℝ p n}
  IsClosed U ∧ w∈U ∧ {p:E3|inner ℝ p n=0}⊆U ∧ (∀p∈U\D.P,D.atlas.leaf p⊆U) ∧
  ∃r>0,∃C>0,(D.P∩U)∩ball w r={w} ∧
    (∀p∈U∩(ball w r\{w}),∃pr:p∈D.L\D.P,
      dist p w*chartCurvatureScale (D.atlas.patches p pr).position 0≤C ∧
      let m:=euclideanUnitChartNormal (D.atlas.patches p pr).position 0
      ∃un:‖m‖=1,ActualPrimaryPlaqueProductBoxAt D.atlas U p m un) ∧
    ∃y:E3,∃yr:y∈D.L\D.P,(∀q∈D.atlas.leaf y,0< inner ℝ q n) ∧
      ∀ρ>0,∀M:ℝ,∃p:IntrinsicBlowdownLeaf D.atlas y,p.position∈U∩(ball w ρ\{w}) ∧
        M<chartCurvatureScale (D.atlas.patches p.position (D.atlas.leaf_subset_regular yr p.mem_leaf)).position 0

theorem every_first_merger_forces_a_genuine_positive_unit_secondary_singularity_or_a_true_leaf_saturated_punctured_ball_lamination_with_quadratic_curvature_control_and_unbounded_curvature_on_one_fixed_leaf
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      (HasPositiveUnitSecondarySingularity D w n ∨ HasPuncturedPrimaryLaminationWithUnboundedLeafCurvature D w n):=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨C,cp,hot⟩:=every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact
  obtain ⟨n,sg,fn,w,ws,wh,wn,H,hp,free,_,ε,ep,y,yr,_,side,marks⟩:=hot D flat normal
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wn;norm_num at wn
  refine ⟨n,sg,fn,w,ws,wh,wn,?_⟩
  obtain ⟨η,ηp,alternative⟩:=at_every_true_nonzero_central_flat_singularity_either_the_entire_closed_positive_side_of_the_regular_primary_atlas_has_one_inverse_distance_curvature_bound_or_a_true_intermediate_zoom_has_a_positive_unit_sphere_singularity D
  rcases alternative ws nz wh fn with bounded|sing
  · right
    obtain ⟨r₀,rp,K,kp,bound⟩:=bounded
    obtain ⟨cl,wu,plane,sat,r₁,r₁p,only,regular,_⟩:=the_whole_closed_positive_primary_support_over_a_regular_height_gap_is_leaf_saturated_and_every_actual_plaque_in_its_punctured_ball_at_a_nonzero_central_singularity_is_an_embedded_regular_minimal_plaque_of_this_support D ws nz wh fn hp free
    let U:=D.L∩{u:E3|0≤ inner ℝ u n}
    let r:=min r₀ r₁
    have small:ball w r⊆ball w r₁:=ball_subset_ball (min_le_right _ _)
    have restrict:(D.P∩U)∩ball w r={w}:=by
      apply Subset.antisymm
      · intro u hu;exact only ▸ (show u∈(D.P∩U)∩ball w r₁ from ⟨hu.1,small hu.2⟩)
      · rintro _ rfl;exact ⟨⟨ws,wu⟩,mem_ball_self (lt_min rp r₁p)⟩
    refine ⟨cl,wu,plane,sat,r,lt_min rp r₁p,K,kp,restrict,?_,y,yr,side,?_⟩
    · intro u hu
      have ur:=regular u ⟨hu.1,small hu.2.1,hu.2.2⟩
      refine ⟨ur,bound u ur hu.1.2 ((mem_ball.mp hu.2.1).trans_le (min_le_left _ _)),?_⟩
      exact every_regular_point_of_a_closed_leaf_saturated_part_of_the_primary_support_has_a_locally_exhaustive_embedded_tangent_product_box_of_genuine_analytic_minimal_plaques D cl (fun _ h=>h.1) sat hu.1 ur.2
    · let _:=D.atlas.intrinsicLeafTopology yr
      let _:=D.atlas.intrinsicLeafChartedSpace yr
      intro ρ pp M
      let R:=min (ρ/C) (ε/(|M|+1))
      have Rp:0<R:=lt_min (div_pos pp cp) (div_pos ep (by positivity))
      obtain ⟨t,⟨p,near,_,_,heat⟩,pos,sm⟩:=(marks.and_eventually (Ioo_mem_nhdsGT Rp)).exists
      let x:=p.position
      have xr:=D.atlas.leaf_subset_regular yr p.mem_leaf
      have hpos:=side _ p.mem_leaf
      have ux:x∈U:=⟨xr.1,hpos.le⟩
      have loc:dist x w<ρ:=near.trans_lt (by simpa only [mul_comm t C] using (lt_div_iff₀ cp).mp (sm.trans_le (min_le_left _ _)))
      have ne:x≠w:=by intro eq;exact hpos.ne' ((congrArg (fun v=>inner ℝ v n) eq).trans wh)
      have sharp:= (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp (sm.trans_le (min_le_right _ _))
      have strong:M<surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) p:=by
        by_contra! h
        have le:=mul_le_mul_of_nonneg_left (h.trans (le_abs_self M)) pos.le
        nlinarith only [heat,sharp,le,pos]
      refine ⟨p,⟨ux,mem_ball.mpr loc,ne⟩,?_⟩
      rwa [←primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr p]
  · left
    obtain ⟨t,tp,tz,c,v,z,cl,cg,vl,vg,unit,hgt,conc⟩:=sing
    exact ⟨t,tp,tz,c,v,z,cl,cg,vl,vg,unit,ηp.trans_le hgt.1,conc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_forces_a_genuine_positive_unit_secondary_singularity_or_a_true_leaf_saturated_punctured_ball_lamination_with_quadratic_curvature_control_and_unbounded_curvature_on_one_fixed_leaf
