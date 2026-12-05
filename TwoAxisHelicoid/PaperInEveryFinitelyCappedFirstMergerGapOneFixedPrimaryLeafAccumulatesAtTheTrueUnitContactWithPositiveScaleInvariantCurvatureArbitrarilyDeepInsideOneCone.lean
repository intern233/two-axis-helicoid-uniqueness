import TwoAxisHelicoid.PaperOnlyFinitelyManyUniformlyHeightBoundedFirstMergerLeavesFromABoundedPhysicalWindowCanEnterAnEntirePositiveGapAllTheWayDownToItsMissingFlatFace
import TwoAxisHelicoid.PaperThePrincipalCurvatureOfAnyPrimaryLeafAtItsRealSpatialPointEqualsTheCurvatureOfTheCanonicalAtlasPatchIndependentlyOfTheLeafBasePoint
import TwoAxisHelicoid.PaperTheActualRegularIntrinsicLeavesAboveTheCentralUnitSingularEndpointOfEveryFirstMergerRetainAUniformInverseHeightLowerPrincipalCurvatureBoundAtEverySufficientlySmallPhysicalHeightScale
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- If an actual positive flat plane caps the gap, one *fixed*
intrinsically charted leaf carries curvature of size at least ε/t at
arbitrarily small positive scales above the same unit contact. -/
theorem a_positive_flat_cap_forces_one_and_the_same_true_primary_leaf_to_have_nonvanishing_scale_invariant_principal_curvature_arbitrarily_near_the_first_merger_unit_contact :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃H>0,(∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H) ∧ (∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧
    ∃ε>0,∀b>0,IsFlatBlowdownPlane D.atlas n b →
    ∃y:E3,∃yr:y∈D.L\D.P,(∀z∈D.atlas.leaf y,inner ℝ z n∈Ioo (0:ℝ) b) ∧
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
  intro b bp cap
  let c:=min H b/2
  have pos:0<c:=div_pos (lt_min hp bp) (by norm_num)
  have cH:c<H:=by dsimp only [c];linarith only [min_le_left H b,hp]
  have cb:c<b:=by dsimp only [c];linarith only [min_le_right H b,bp]
  let h:=fun x:E3=>inner ℝ x n
  let U:={x:E3|x∈D.L\D.P ∧ ‖x‖≤C+1 ∧ h x∈Ioo (0:ℝ) c ∧ ∀z∈D.atlas.leaf x,|h z|≤b}
  let F:=D.atlas.leaf '' U
  have fin:F.Finite:=in_a_first_merger_only_finitely_many_uniformly_height_bounded_actual_leaves_through_a_bounded_spatial_window_can_meet_the_full_positive_gap_down_to_its_singular_face D cn normal pos (fun k hk=>gap k ⟨hk.1,hk.2.trans_lt cH⟩) (C+1) bp
  have slab(x:E3)(xr:x∈D.L\D.P)(xh:h x∈Ioo (0:ℝ) c):∀z∈D.atlas.leaf x,h z∈Ioo (0:ℝ) b:=by
    have hi:h x<b:=xh.2.trans cb
    have l:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn xr xh.1.ne').resolve_right (fun bad=>xh.1.asymm (bad x (D.atlas.mem_leaf_self x)))
    have u:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cap xr hi.ne).resolve_left (fun bad=>hi.asymm (bad x (D.atlas.mem_leaf_self x)))
    exact fun z hz=>⟨l z hz,u z hz⟩
  let data:=fun (J:Set E3) (t:ℝ)=>∃x:E3,∃xr:x∈D.L\D.P,
    x∈J ∧ dist x w≤C*t ∧ t/4≤h x ∧ h x≤3*t ∧
    ε≤ t*chartCurvatureScale (D.atlas.patches x xr).position 0
  have small:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) (min 1 (min R (c/4))):=(nhdsGT_basis (0:ℝ)).mem_of_mem (lt_min zero_lt_one (lt_min rp (div_pos pos (by norm_num))))
  have ev:∀ᶠ t in 𝓝[>] (0:ℝ),∃J∈F,data J t:=by
    filter_upwards [small] with t ht
    have tr:t<R:=ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨x,xr,d,l,u,_,cur⟩:=marks t ⟨ht.1,tr⟩
    have lo:0<h x:=(div_pos ht.1 (by norm_num : (0:ℝ)<4)).trans_le l
    have hi:h x<c:=by have k:=ht.2.trans_le ((min_le_right _ _).trans (min_le_right R (c/4)));dsimp only [h];linarith only [u,k,ht.1]
    have bnd:‖x‖≤C+1:=by
      have nd:=dist_triangle x w 0
      have dt:C*t≤C:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.trans_le (min_le_left _ _)).le cp.le
      simp only [dist_zero_right] at nd
      linarith only [nd,wu,d,dt]
    have xU:x∈U:=⟨xr,bnd,⟨lo,hi⟩,fun z hz=>by rw [abs_of_pos (slab x xr ⟨lo,hi⟩ z hz).1];exact (slab x xr ⟨lo,hi⟩ z hz).2.le⟩
    refine ⟨D.atlas.leaf x,⟨x,xU,rfl⟩,x,xr,D.atlas.mem_leaf_self x,d,l,u,?_⟩
    let _:=D.atlas.intrinsicLeafTopology xr
    let _:=D.atlas.intrinsicLeafChartedSpace xr
    exact cur.trans_eq (congrArg (fun k=>t*k) (primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas xr ⟨x,D.atlas.mem_leaf_self x⟩))
  obtain ⟨J,⟨y,yU,rfl⟩,often⟩:=fin.frequently_exists.mp ev.frequently
  have yr:=yU.1
  refine ⟨y,yr,slab y yr yU.2.2.1,?_⟩
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  apply often.mono
  rintro t ⟨x,xr,p,d,l,u,cur⟩
  refine ⟨⟨x,p⟩,d,l,u,?_⟩
  rw [primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr ⟨x,p⟩]
  exact cur
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_flat_cap_forces_one_and_the_same_true_primary_leaf_to_have_nonvanishing_scale_invariant_principal_curvature_arbitrarily_near_the_first_merger_unit_contact
