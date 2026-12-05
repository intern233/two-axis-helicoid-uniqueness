import TwoAxisHelicoid.PaperEveryGenuineMaterialMultigraphOverACompactAnnulusAroundAnOffOriginSingularityHasOneStrictSignedHeightOrderOnAllItsTurnsAndAllItsRadii
import TwoAxisHelicoid.PaperEveryRegularPointOfAnActualArbitrarilyOrientedFlatBlowdownPlaneHasOriginalMaterialOnItsExactNormalFiberAtArbitrarilySmallHeights
import TwoAxisHelicoid.PaperEveryCompactFamilyOfPathsInARegularFlatBlowdownPlaneHasJointlyContinuousGenuineMaterialLiftsFromAllItsSmallInitialSections
import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
theorem every_nonzero_singularity_of_a_specified_flat_blowdown_level_has_arbitrarily_thin_original_material_multigraphs_over_every_compact_polar_rectangle_with_strict_turn_order_throughout
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n o:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {lo hi:ℝ}(lp:0<lo)(lh:lo≤hi)(small:hi<‖o‖)(B:ℝ){ε:ℝ}(ep:0<ε):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let J:=concentrationPlaneInclusion flat.1
    let D:=Icc lo hi ×ˢ Icc 0 B
    let E:=Icc lo hi ×ˢ Icc 0 (B-1)
    ∀ᶠ i in (l:Filter ℕ),∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)-o) n
      ContinuousOn G D ∧
        (∀z∈D, |H z|<ε ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧
          Z i (G z)=o+J (z.1 • orientationRay (z.2:OrientationCircle))+H z • n) ∧
        ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)):=by
  classical
  intro Z J D E
  let P:=concentrationPlaneProjection flat.1
  let ray:=fun t:ℝ=>orientationRay (t:OrientationCircle)
  have rayC:Continuous ray:=orientationRay_continuous.comp (by fun_prop)
  let Y:=fun (r θ:ℝ)=>o+J (r • ray θ)
  have plane(r θ:ℝ):inner ℝ (Y r θ) n=inner ℝ o n:=by
    have zero:inner ℝ (J (r • ray θ)) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    exact (inner_add_left _ _ _).trans (by rw [zero,add_zero])
  have reg(r θ:ℝ)(p:0<r)(sml:r<‖o‖):Y r θ∉S:=by
    intro sy
    have sep:dist (Y r θ) o=r:=by
      rw [dist_eq_norm,show Y r θ-o=J (r • ray θ) by simp [Y],(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg p.le,show ‖ray θ‖=1 from orientationRay_norm _,mul_one]
    have ne:o≠Y r θ:=(dist_pos.mp (sep.trans_gt p)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer sh A blow regular hits outside flat so sy rfl (plane r θ) ne
    have incl:segment ℝ o (Y r θ)⊆closedBall o r:=(convex_closedBall o _).segment_subset (mem_closedBall_self p.le) (mem_closedBall.mpr sep.le)
    have bnd:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at bnd
    exact sml.not_ge bnd
  let _ : CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let rad:=fun w:unitInterval×D=>(1-w.1.val)*lo+w.1.val*w.2.val.1
  let θ:=fun w:unitInterval×D=>w.1.val*w.2.val.2
  have radC:Continuous rad:=by dsimp [rad];fun_prop
  have θC:Continuous θ:=by dsimp [θ];fun_prop
  let β:C(unitInterval×D,E3):=⟨fun w=>Y (rad w) (θ w),continuous_const.add (J.continuous.comp (radC.smul (rayC.comp θC)))⟩
  have may(t:unitInterval)(k:D):inner ℝ (β (t,k)) n=inner ℝ o n ∧ β (t,k)∉S:=by
    have lo' := mul_nonneg t.property.1 (sub_nonneg.mpr k.property.1.1)
    have hi' := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr lh)
    have up' := mul_nonneg t.property.1 (sub_nonneg.mpr k.property.1.2)
    refine ⟨plane _ _,reg _ _ ?_ ?_⟩
    · dsimp [rad];nlinarith only [lo',lp]
    · dsimp [rad];nlinarith only [hi',up',small]
  obtain ⟨h,hp,ordered⟩:=every_thin_material_graph_of_many_turns_over_an_arbitrarily_oriented_annulus_around_a_true_singularity_has_one_strict_height_order_on_the_entire_rectangle s A.positive sh nz (blow o so) flat.1 (c:=o) rfl (show ‖P o-P o‖<lo by simpa using lp) small
  obtain ⟨d,dp,lifts⟩:=a_compact_family_of_paths_in_a_regular_flat_blowdown_plane_lifts_jointly_from_every_continuous_family_of_sufficiently_low_original_seeds s normal finer A regular hits outside flat β may (min ε h) (lt_min ep hp)
  have seeds:=every_regular_point_of_a_true_flat_level_has_actual_material_in_its_exact_normal_fiber_at_arbitrarily_small_heights s normal finer A regular hits outside flat (plane lo 0) (reg lo 0 lp (lh.trans_lt small)) d dp
  filter_upwards [lifts,seeds,finer ordered] with i lift seed order
  obtain ⟨p,b,bd,hit⟩:=seed
  let base:C(D,s.carrier):=ContinuousMap.const D p
  obtain ⟨M,_,data⟩:=lift base (fun _=>b) (fun k=>by refine ⟨bd,?_⟩;simpa [β,rad,θ,base] using hit)
  let G:=fun z:ℝ×ℝ=>if hz:z∈D then M (1,⟨z,hz⟩) else p
  have eval(z:D):G z.val=M (1,z):=dite_eq_left z.property
  have gc:ContinuousOn G D:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (M.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun z=>(eval z).symm)
  let H:=fun z=>inner ℝ (Z i (G z)-o) n
  have actual(z:ℝ×ℝ)(zd:z∈D):|H z| < min ε h ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z.1 z.2+H z • n:=by
    obtain ⟨ang,g,gp,raw⟩:=data 1 ⟨z,zd⟩
    have eq:Z i (G z)=Y z.1 z.2+g • n:=by
      rw [show G z=M (1,⟨z,zd⟩) from eval ⟨z,zd⟩];change Z i (M (1,⟨z,zd⟩))=β (1,⟨z,zd⟩)+g • n at raw
      simpa [β,rad,θ] using raw
    have gh:H z=g:=by
      dsimp only [H];rw [eq,inner_sub_left,inner_add_left,plane,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one];ring
    rw [gh]
    exact ⟨gp,by rwa [show G z=M (1,⟨z,zd⟩) from eval ⟨z,zd⟩],eq⟩
  have proj(z:ℝ×ℝ)(zd:z∈D):P (Z i (G z))=P o+z.1 • orientationRay (z.2:OrientationCircle):=by
    obtain ⟨_,_,eq⟩:=actual z zd
    rw [eq]
    change P (o+J _+H z • n)=_
    have pn:P (H z • n)=0:=by rw [map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero]
    rw [map_add,map_add,pn,add_zero,(concentrationPlaneProjection_properties flat.1).1]
  have hig(z:ℝ×ℝ):inner ℝ n (Z i (G z))-inner ℝ n o=H z:=by
    change _=inner ℝ (Z i (G z)-o) n
    rw [←inner_sub_right,real_inner_comm]
  have sign:=order 0 B G gc (fun z zd=>⟨proj z zd,by rw [hig];exact ((actual z zd).1.trans_le (min_le_right _ _)).le⟩)
  refine ⟨G,gc,fun z zd=>⟨(actual z zd).1.trans_le (min_le_left _ _),(actual z zd).2⟩,?_⟩
  rcases sign with up|dn
  · left;intro z zd
    change H z<H (z.1,z.2+1)
    rw [←hig,←hig,sub_lt_sub_iff_right];exact up z zd
  · right;intro z zd
    change H (z.1,z.2+1)<H z
    rw [←hig,←hig,sub_lt_sub_iff_right];exact dn z zd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_of_a_specified_flat_blowdown_level_has_arbitrarily_thin_original_material_multigraphs_over_every_compact_polar_rectangle_with_strict_turn_order_throughout
