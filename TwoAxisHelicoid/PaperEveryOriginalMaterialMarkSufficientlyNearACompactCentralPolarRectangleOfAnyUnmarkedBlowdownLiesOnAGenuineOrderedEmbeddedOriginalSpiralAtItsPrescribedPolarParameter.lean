import TwoAxisHelicoid.PaperCompactFamiliesOfRegularFlatPathsHaveSimultaneousTrueOriginalMaterialLiftsForEveryChosenParameterSliceAndEveryContinuousFamilyOfLowSeedsOnThatSlice
import TwoAxisHelicoid.PaperAnyTwoOriginalMaterialLiftsOfTheSameTrueProjectionPathStartingAtTheSameActualPointAgreeProvidedTheirOwnNormalsRemainTransverse
import TwoAxisHelicoid.PaperOneNonclosingCentralUnitTurnForcesTheSameStrictMaterialHeightOrderOnEveryTurnOfAnEntireTransversePolarRectangleContainingThatCircle
import TwoAxisHelicoid.PaperNoGenuineCentralPlaneOfAnyOriginalUnmarkedBlowdownAllowsClosedTrueMaterialUnitCirclesOfArbitrarilySmallHeight
import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
import TwoAxisHelicoid.PaperForEveryTrueEndBlowdownOfAnyUnmarkedOriginalSurfaceItsEntireCurvatureSingularSetIsAGlobalProperBilipschitzGraphOverExactlyAllFlatHeightsIncludingItsCollapsedCentralFiber
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
/-- The annulus is centered at the collapsed original genus. Its radius is arbitrary
on either side of the unit circle and the number of turns has no upper bound. -/
theorem every_original_material_mark_sufficiently_near_a_true_central_polar_rectangle_lies_on_an_ordered_embedded_spiral_at_its_exact_prescribed_radial_and_angular_parameter
    {s:PaperSurface}{a:ℕ→ℝ}(L:RawEndLimit s a){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {n:E3}(flat:IsFlatBlowdownPlane L.atlas n 0){lo hi B ε:ℝ}(lp:0<lo)(base:1∈Icc lo hi)(turn:1≤B)(ep:0<ε):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let J:=concentrationPlaneInclusion flat.1
    let D:=Icc lo hi ×ˢ Icc 0 B
    let E:=Icc lo hi ×ˢ Icc 0 (B-1)
    let Y:=fun z:ℝ×ℝ=>J (z.1 • orientationRay (z.2:OrientationCircle))
    ∃δ>0,∃d>0,∀ᶠ i in (L.l:Filter ℕ),∀(v:D)(p:s.carrier)(b:ℝ),|b|<d → Z i p=Y v.val+b • n → ∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)) n
      G v.val=p ∧ IsEmbedding (fun z:D=>G z.val) ∧
        (∀z∈D,|H z|< min δ ε ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z+H z • n) ∧
        ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) ∧
        ∀z∈D,∀p:s.carrier,dist (Z i p) (Y z)<δ →
          surfaceCurvatureScale s.position p<ε*a i ∧
            (‖N (coordinateToEuclidean (s.position p))-n‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+n‖<ε):=by
  classical
  intro Z J D E Y
  let P:=concentrationPlaneProjection flat.1
  let ray:=fun t:ℝ=>orientationRay (t:OrientationCircle)
  have rayC:Continuous ray:=orientationRay_continuous.comp (by fun_prop)
  have plane(z:ℝ×ℝ):inner ℝ (Y z) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) _).property
  obtain ⟨_,_,_,_,_,_,_,unique⟩:=L.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core flat
  have reg(z:ℝ×ℝ)(pos:0<z.1):Y z∉L.P:=by
    intro sy
    have eq:Y z=0:=(unique 0 flat).unique ⟨sy,plane z⟩ ⟨L.origin,inner_zero_left _⟩
    have non:‖Y z‖=z.1:=by
      change ‖J (z.1 • orientationRay _)‖=_
      rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg pos.le,orientationRay_norm,mul_one]
    rw [eq,norm_zero] at non
    exact pos.ne' non.symm
  have dc:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  let _ : CompactSpace D:=isCompact_iff_compactSpace.mp dc
  have yc:Continuous Y:=J.continuous.comp (continuous_fst.smul (rayC.comp continuous_snd))
  obtain ⟨δ,dp,tube⟩:=every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals s normal L.finer L.atlas L.regular L.hits L.outside flat (dc.image yc) (fun y hy=>by obtain ⟨z,zd,rfl⟩:=hy;exact ⟨plane z,reg z (lp.trans_le zd.1.1)⟩) ep
  obtain ⟨h,hp,exc⟩:=L.every_true_central_plane_of_an_unmarked_blowdown_excludes_all_sufficiently_thin_closed_original_lifts_of_its_unit_projected_circle flat
  let k:=min (min δ ε) h
  have kp:0<k:=lt_min (lt_min dp ep) hp
  let rad:=fun w:unitInterval×(D×D)=>(1-w.1.val)*w.2.1.val.1+w.1.val*w.2.2.val.1
  let θ:=fun w:unitInterval×(D×D)=>(1-w.1.val)*w.2.1.val.2+w.1.val*w.2.2.val.2
  have radC:Continuous rad:=by dsimp [rad];fun_prop
  have θC:Continuous θ:=by dsimp [θ];fun_prop
  let β:C(unitInterval×(D×D),E3):=⟨fun w=>Y (rad w,θ w),yc.comp (radC.prodMk θC)⟩
  have may(t:unitInterval)(v:D×D):inner ℝ (β (t,v)) n=0 ∧ β (t,v)∉L.P:=by
    refine ⟨plane _,reg _ ?_⟩
    change 0<(1-t.val)*v.1.val.1+t.val*v.2.val.1
    nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr v.1.property.1.1),mul_nonneg t.property.1 (sub_nonneg.mpr v.2.property.1.1),lp]
  obtain ⟨d,hd,lifts⟩:=a_compact_family_of_regular_flat_paths_allows_a_common_threshold_for_selecting_an_arbitrary_parameter_slice_and_jointly_lifting_from_every_continuous_family_of_low_seeds_on_that_slice s normal L.finer L.atlas L.regular L.hits L.outside flat β may k kp
  refine ⟨δ,dp,d,hd,?_⟩
  filter_upwards [tube,lifts,L.finer exc] with i cap lift exclude
  intro v p b bd hit
  let start:C(D,s.carrier):=ContinuousMap.const D p
  obtain ⟨M,ini,data⟩:=lift v start (fun _=>b) (fun z=>by refine ⟨bd,?_⟩;change Z i p=β (0,(v,z))+b • n; simpa [β,rad,θ] using hit)
  have diag(t:unitInterval):β (t,(v,v))=Y v.val:=by
    change Y ((1-t.val)*v.val.1+t.val*v.val.1,(1-t.val)*v.val.2+t.val*v.val.2)=Y v.val
    congr 1
    exact Prod.ext (by dsimp;ring) (by dsimp;ring)
  let κ:C(unitInterval,s.carrier):=⟨fun t=>M (t,v),M.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let κ₀:C(unitInterval,s.carrier):=ContinuousMap.const _ p
  have κstart:κ 0=p:=ini v
  have tr₀:inner ℝ n (N (coordinateToEuclidean (s.position p)))≠0:=by rw [←κstart];exact (data 0 v).1
  have stationary:=two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter s normal (L.atlas.positive i) flat.1 κ κ₀ κstart (fun t=>by
    obtain ⟨g,_,raw⟩:=(data t v).2
    change Z i (M (t,v))=β (t,(v,v))+g • n at raw
    change P (Z i p)=P (Z i (M (t,v)))
    rw [hit,raw,diag,map_add,map_add,map_smul,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,smul_zero]) (fun t=>⟨(data t v).1,tr₀⟩)
  let G:=fun z:ℝ×ℝ=>if hz:z∈D then M (1,⟨z,hz⟩) else p
  have eval(z:D):G z.val=M (1,z):=dite_eq_left z.property
  have gc:ContinuousOn G D:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (M.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun z=>(eval z).symm)
  let H:=fun z=>inner ℝ (Z i (G z)) n
  have actual(z:ℝ×ℝ)(zd:z∈D):|H z|<k ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z+H z • n:=by
    obtain ⟨ang,g,gp,raw⟩:=data 1 ⟨z,zd⟩
    have eq:Z i (G z)=Y z+g • n:=by
      rw [show G z=M (1,⟨z,zd⟩) from eval ⟨z,zd⟩];change Z i (M (1,⟨z,zd⟩))=β (1,(v,⟨z,zd⟩))+g • n at raw
      simpa [β,rad,θ] using raw
    have gh:H z=g:=by dsimp only [H];rw [eq,inner_add_left,plane,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,zero_add]
    rw [gh]
    exact ⟨gp,by rwa [show G z=M (1,⟨z,zd⟩) from eval ⟨z,zd⟩],eq⟩
  have proj(z:ℝ×ℝ)(zd:z∈D):P (Z i (G z))=z.1 • orientationRay (z.2:OrientationCircle):=by
    rw [(actual z zd).2.2,map_add,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
    exact (concentrationPlaneProjection_properties flat.1).1 _
  let trace:=fun t:unitInterval=>G (1,t.val)
  have ind(t:unitInterval):(1,t.val)∈D:=⟨base,t.property.1,t.property.2.trans turn⟩
  have ct:Continuous trace:=gc.comp_continuous (continuous_const.prodMk continuous_subtype_val) ind
  have different:G (1,0)≠G (1,1):=by
    intro same
    obtain ⟨γ,cγ,val,rangeγ⟩:=a_closed_interval_lift_of_any_once_parametrized_circle_descends_with_its_exact_material_range trace ct (show trace 0=trace 1 from same) orientationCircleHomeomorph (P ∘ Z i) (fun t:sphere (0:ℂ) 1=>(t:ℂ)) (fun t=>by change P (Z i (G (1,t.val)))=orientationRay (t.val:OrientationCircle);simpa only [Prod.fst,Prod.snd,one_smul] using proj (1,t.val) (ind t))
    apply exclude ⟨γ,cγ,val,?_⟩
    intro t
    obtain ⟨v,e⟩:=rangeγ ▸ mem_range_self (f:=γ) t
    rw [←e]
    exact ((actual (1,v.val) (ind v)).1.trans_le (min_le_right _ _)).le
  have order:=a_single_nonclosing_base_turn_forces_strict_material_height_monotonicity_on_a_whole_transverse_polar_rectangle s normal (L.atlas.positive i) flat.1 base turn G gc (fun z zd=>⟨proj z zd,(actual z zd).2.1⟩) different
  have emb:=one_strict_turn_order_of_a_genuine_continuous_circular_multigraph_makes_its_entire_closed_polar_rectangle_an_embedded_material_disk G (P ∘ Z i) (fun p=>inner ℝ (Z i p) n) (0:ℂ) lp gc (fun z zd=>by change P (Z i (G z))=0+_;rw [zero_add];exact proj z zd) order
  exact ⟨G,(eval v).trans (stationary 1),emb,fun z zd=>⟨(actual z zd).1.trans_le (min_le_left _ _),(actual z zd).2⟩,order,fun z zd q near=>cap q (Y z) ⟨z,zd,rfl⟩ near⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_original_material_mark_sufficiently_near_a_true_central_polar_rectangle_lies_on_an_ordered_embedded_spiral_at_its_exact_prescribed_radial_and_angular_parameter
