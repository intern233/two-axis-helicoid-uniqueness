import TwoAxisHelicoid.PaperEveryFirstMergerHasOneFixedPositiveNonflatPrimaryLeafMeetingEveryStraightSpatialHalfRayInAnEntireOpenBandOfDirectionsInTheSameAnnuliShrinkingToItsTrueUnitCentralSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem each_first_merger_has_one_fixed_positive_nonflat_primary_leaf_and_shrinking_scales_with_an_actual_hot_mark_on_the_same_connected_level_as_an_outer_annular_graph_covering_a_full_band_of_directions
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃n:E3,∃flat:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃y:E3,∃yr:y∈D.L\D.P,(¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n)) ∧ (∀z∈D.atlas.leaf y,0< inner ℝ z n) ∧
    letI:=D.atlas.intrinsicLeafTopology yr
    letI:=D.atlas.intrinsicLeafChartedSpace yr
    let P:=concentrationPlaneProjection flat.1
    let H:=fun v:E3=>inner ℝ v n
    ∃C>0,∃ε>0,∃K>(1:ℝ),∃J>(1:ℝ),∃η>(0:ℝ),∀δ∈Ioo (0:ℝ) η,∃ᶠ t in 𝓝[>] (0:ℝ),
      ∃p:IntrinsicBlowdownLeaf D.atlas y,dist p.position w≤C*t ∧ H p.position∈Icc (t/4) (3*t) ∧
      ε≤t*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) p ∧
      ∃Γ:Set E3,IsConnected Γ ∧ p.position∈Γ ∧ Γ⊆D.atlas.leaf y ∧ (∀v∈Γ,H v=H p.position) ∧
      (∀r≥‖P (p.position-w)‖,∃v∈Γ,‖P (v-w)‖=r) ∧
      let ρ:=H p.position/(K*δ)
      ∃z∈Γ,‖P (z-w)‖=ρ ∧
      ∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃q∈D.atlas.leaf z,∃r∈Icc ρ (J*ρ),P (q-w)=r • u ∧ H q=d*r:=by
  obtain ⟨m,base,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨C,cp,hot⟩:=every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact
  obtain ⟨n,_,flat,w,ws,wh,wu,B,bp,_,gap,ε,ep,y,yr,nonflat,positive,marks⟩:=hot D base normal
  obtain ⟨K,kp,J,jp,M,mp,η,hp,charts⟩:=any_low_conical_contact_of_a_nonflat_primary_leaf_near_a_nonzero_central_singularity_forces_true_intersections_with_every_single_ray_of_one_uniformly_shallower_cone_in_one_controlled_annulus D
  have k0:=zero_lt_one.trans kp
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  refine ⟨n,flat,w,ws,wh,wu,y,yr,nonflat,positive,?_⟩
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  intro P H
  have cpos:0<4*C*K:=by positivity
  refine ⟨C,cp,ε,ep,K,kp,J,jp,min η (1/(4*C*K)),lt_min hp (div_pos zero_lt_one cpos),?_⟩
  intro δ ds
  have kd:0<K*δ:=mul_pos k0 ds.1
  have sharp:4*C*(K*δ)<1:=by
    have v:δ<1/(4*C*K):=ds.2.trans_le (min_le_right _ _)
    convert (lt_div_iff₀ cpos).mp v using 1;ring
  let A:=min (B/3) ((K*δ)/(3*M))
  have ap:0<A:=lt_min (by positivity) (div_pos kd (by positivity))
  apply (marks.and_eventually (Ioo_mem_nhdsGT ap)).mono
  rintro t ⟨⟨p,near,lo,hi,heat⟩,ht⟩
  let h:=H p.position
  have hpos:0<h:=positive p.position p.mem_leaf
  have high:h<B:=by
    have v:t<B/3:=ht.2.trans_le (min_le_left _ _)
    change inner ℝ p.position n<B
    linarith only [hi,v]
  have zl:¬IsFlatBlowdownPlane D.atlas n (inner ℝ p.position n):=gap _ ⟨hpos,high⟩
  obtain ⟨Γ,conn,pm,inc,levels,radii⟩:=through_an_actual_nonflat_height_mark_one_connected_physical_horizontal_slice_meets_every_larger_cylinder_about_every_spatial_center D flat (D.atlas.leaf_subset_regular yr p.mem_leaf) zl
  have same:D.atlas.leaf p.position=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) p.mem_leaf
  let ρ:=h/(K*δ)
  have rp:0<ρ:=div_pos hpos kd
  have distR:‖P (p.position-w)‖≤ρ:=by
    have t1:4*C*(K*δ)*t<t:=by simpa only [one_mul] using mul_lt_mul_of_pos_right sharp ht.1
    have ct:C*t≤ρ:=(le_div_iff₀ kd).mpr (by change C*t*(K*δ)≤ inner ℝ p.position n;nlinarith only [t1,lo])
    exact ((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans (near.trans ct)
  have mr:M*ρ<‖w‖:=by
    have v:t<(K*δ)/(3*M):=ht.2.trans_le (min_le_right _ _)
    have sm:= (lt_div_iff₀ (show 0<3*M by positivity)).mp v
    rw [wu,show M*ρ=M*h/(K*δ) by dsimp only [ρ];ring]
    apply (div_lt_one kd).mpr
    exact (mul_le_mul_of_nonneg_left hi mp.le).trans_lt (by nlinarith only [sm])
  obtain ⟨z,zm,rad⟩:=radii w ρ distR
  have heq:H z=h:=levels _ zm
  have hz:inner ℝ (z-w) n=K*δ*‖P (z-w)‖:=by rw [inner_sub_left,wh,sub_zero,rad];change H z=K*δ*ρ;rw [heq];dsimp only [ρ];field_simp [k0.ne',ds.1.ne']
  have more:=charts ws nz wh flat (D.atlas.leaf_subset_regular yr (same ▸ inc zm)) (by rw [show inner ℝ z n=inner ℝ p.position n from heq];exact zl) (rad ▸ rp) (rad ▸ mr) δ ⟨ds.1,ds.2.trans_le (min_le_left _ _)⟩ hz
  refine ⟨p,near,⟨lo,hi⟩,heat,Γ,conn,pm,(same ▸ inc),levels,radii w,z,zm,rad,?_⟩
  intro u un d dr
  obtain ⟨q,ql,r,rr,coord,hq⟩:=more u un d dr
  refine ⟨q,ql,r,(by change r∈Icc ρ (J*ρ);simpa only [rad] using rr),coord,?_⟩
  simpa only [H,inner_sub_left,wh,sub_zero] using hq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_first_merger_has_one_fixed_positive_nonflat_primary_leaf_and_shrinking_scales_with_an_actual_hot_mark_on_the_same_connected_level_as_an_outer_annular_graph_covering_a_full_band_of_directions
