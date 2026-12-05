import TwoAxisHelicoid.PaperAtEveryNonzeroTrueFirstMergerSingularityOnlyFinitelyManyActualPrimaryLeafImagesCanApproachFromAPrescribedPositiveGapEvenWithoutAGlobalHeightCeiling
import TwoAxisHelicoid.PaperThePrincipalCurvatureOfAnyPrimaryLeafAtItsRealSpatialPointEqualsTheCurvatureOfTheCanonicalAtlasPatchIndependentlyOfTheLeafBasePoint
import TwoAxisHelicoid.PaperTheActualRegularIntrinsicLeavesAboveTheCentralUnitSingularEndpointOfEveryFirstMergerRetainAUniformInverseHeightLowerPrincipalCurvatureBoundAtEverySufficientlySmallPhysicalHeightScale
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One fixed actual nonflat leaf carries a scale-invariant amount of
curvature arbitrarily near the singular contact, in every first merger. -/
theorem every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃H>0,(∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H) ∧ (∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧
    ∃ε>0,
    ∃y:E3,∃yr:y∈D.L\D.P,(¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n)) ∧ (∀z∈D.atlas.leaf y,0< inner ℝ z n) ∧
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      ∃ᶠ t in 𝓝[>] (0:ℝ),∃p:IntrinsicBlowdownLeaf D.atlas y,
        dist p.position w≤C*t ∧ t/4≤ inner ℝ p.position n ∧ inner ℝ p.position n≤3*t ∧
        ε≤ t*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) p := by
  classical
  obtain ⟨C,cp,all⟩:=above_the_unique_unit_contact_of_every_first_merger_the_primary_regular_atlas_leaves_have_genuine_intrinsic_principal_curvature_at_least_a_fixed_inverse_height_amount_on_every_sufficiently_small_spatial_scale
  refine ⟨C,cp,?_⟩
  intro s core a D m flat ν normal
  obtain ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,gap,R,rp,ε,ep,marks⟩:=all D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,gap,ε,ep,?_⟩
  obtain ⟨η,ηp,finitely⟩:=only_finitely_many_actual_first_merger_leaf_images_can_approach_a_nonzero_singularity_through_a_given_positive_gap_even_when_the_leaves_have_no_height_bound
  let c:=H/2
  have pos:0<c:=half_pos hp
  have cH:c<H:=half_lt_self hp
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  let r:ℝ:=1/4
  have pr:0<r:=by norm_num [r]
  have smallR:r≤‖w‖/2:=by rw [wu];norm_num [r]
  let h:=fun x:E3=>inner ℝ x n
  let U:={x:E3|x∈D.L\D.P ∧ dist x w<η*r ∧ h x∈Ioo (0:ℝ) c}
  let F:=D.atlas.leaf '' U
  have fin:F.Finite:=finitely D ws nz cn normal c pos (fun k hk=>gap k ⟨hk.1,hk.2.trans_lt cH⟩) r pr smallR
  let data:=fun (J:Set E3) (t:ℝ)=>∃x:E3,∃xr:x∈D.L\D.P,
    x∈J ∧ dist x w≤C*t ∧ t/4≤h x ∧ h x≤3*t ∧
    ε≤ t*chartCurvatureScale (D.atlas.patches x xr).position 0
  let δ:=η*r/C
  have dp:0<δ:=div_pos (mul_pos ηp pr) cp
  have small:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) (min δ (min R (c/4))):=(nhdsGT_basis (0:ℝ)).mem_of_mem (lt_min dp (lt_min rp (div_pos pos (by norm_num))))
  have ev:∀ᶠ t in 𝓝[>] (0:ℝ),∃J∈F,data J t:=by
    filter_upwards [small] with t ht
    have tr:t<R:=ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨x,xr,d,l,u,_,cur⟩:=marks t ⟨ht.1,tr⟩
    have lo:0<h x:=(div_pos ht.1 (by norm_num : (0:ℝ)<4)).trans_le l
    have hi:h x<c:=by have k:=ht.2.trans_le ((min_le_right _ _).trans (min_le_right R (c/4)));dsimp only [h];linarith only [u,k,ht.1]
    have td:t<η*r/C:=ht.2.trans_le (min_le_left _ _)
    have near:dist x w<η*r:=d.trans_lt (by simpa only [mul_comm C] using (lt_div_iff₀ cp).mp td)
    have xU:x∈U:=⟨xr,near,lo,hi⟩
    refine ⟨D.atlas.leaf x,⟨x,xU,rfl⟩,x,xr,D.atlas.mem_leaf_self x,d,l,u,?_⟩
    let _:=D.atlas.intrinsicLeafTopology xr
    let _:=D.atlas.intrinsicLeafChartedSpace xr
    exact cur.trans_eq (congrArg (fun k=>t*k) (primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas xr ⟨x,D.atlas.mem_leaf_self x⟩))
  obtain ⟨J,⟨y,yU,rfl⟩,often⟩:=fin.frequently_exists.mp ev.frequently
  have yr:=yU.1
  have low:0<h y:=yU.2.2.1
  have high:h y<H:=yU.2.2.2.trans cH
  have positive:∀z∈D.atlas.leaf y,0< inner ℝ z n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn yr low.ne').resolve_right (fun bad=>low.asymm (bad y (D.atlas.mem_leaf_self y)))
  refine ⟨y,yr,gap _ ⟨low,high⟩,positive,?_⟩
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  apply often.mono
  rintro t ⟨x,xr,p,d,l,u,cur⟩
  refine ⟨⟨x,p⟩,d,l,u,?_⟩
  rw [primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr ⟨x,p⟩]
  exact cur
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact
