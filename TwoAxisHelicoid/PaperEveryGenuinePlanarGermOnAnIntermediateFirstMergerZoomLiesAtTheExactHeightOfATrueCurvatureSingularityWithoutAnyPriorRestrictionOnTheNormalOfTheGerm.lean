import TwoAxisHelicoid.PaperAPlanarGermAtAnyHeightSeparatedFromAGenuinePuncturedFlatLevelByAnOtherwiseEntirelyRegularBandMustHaveTheSameNormalAsThatLevel
import TwoAxisHelicoid.PaperEachActualSecondaryCurvatureSingularityAtANonzeroFirstMergerFlatLevelCarriesGenuineHorizontalLimitDisksAtEveryPointOfItsPuncturedPlane
import TwoAxisHelicoid.PaperEveryActualPlanarGermOrLocalHeightExtremumInAnIntermediateZoomAtARemoteConcentratingOriginalCoreForcesATrueCurvatureSingularityOnItsOwnEntireHorizontalLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- For any height outside a nonempty closed subset of the line, the
closed interval leading to a nearest member contains no other member. -/
private theorem nearest_height_has_an_empty_intervening_band {A:Set ℝ}(closed:IsClosed A)(ne:A.Nonempty){u:ℝ}(miss:u∉A):
    ∃v∈A,u≠v ∧ ∀z∈A,z∈uIcc u v → z=v := by
  obtain ⟨v,vm,minimal⟩:=closed.exists_infDist_eq_dist ne u
  refine ⟨v,vm,fun eq=>miss (eq ▸ vm),?_⟩
  intro z zm seg
  have lb:=infDist_le_dist_of_mem (x:=u) zm
  rw [minimal,Real.dist_eq,Real.dist_eq] at lb
  rcases le_total u v with uv|vu
  · rw [uIcc_of_le uv] at seg
    rw [abs_of_nonpos (sub_nonpos.mpr uv),abs_of_nonpos (sub_nonpos.mpr seg.1)] at lb
    exact le_antisymm seg.2 (by linarith only [lb])
  · rw [uIcc_of_ge vu] at seg
    rw [abs_of_nonneg (sub_nonneg.mpr vu),abs_of_nonneg (sub_nonneg.mpr seg.2)] at lb
    exact le_antisymm (by linarith only [lb]) seg.1

/-- All planar germs, including oblique candidates, are excluded in
every gap of genuine heights of a concentrating secondary zoom. -/
theorem every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let o:=fun i=>X i (p i)
    let b:=fun i=>a i/t i
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop →
    ∀{m:E3},‖m‖=1→∀{x:E3},HasCenteredOriginalFlatGerm s p b D.l m (inner ℝ m x) x→
      ∃z∈S,H z=H x := by
  intro X o b κ S H here blow m mu x germ
  by_contra none
  have origin:(0:E3)∈S:=by
    intro ε ep B
    filter_upwards [blow.eventually_gt_atTop B] with i high
    exact ⟨p i,by simp only [o,X,sub_self,smul_zero,dist_self];exact ep,high⟩
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have geom:=graph D nz wh flat normal (Eventually.of_forall tp) tz here
  have trans:(fun z:E3=>inner ℝ z n)=H:=funext (fun z=>real_inner_comm n z)
  rw [trans] at geom
  have miss:H x∉H '' S:=by rintro ⟨z,zm,eq⟩;exact none ⟨z,zm,eq⟩
  obtain ⟨v,⟨y,ys,yv⟩,sep,hgap⟩:=nearest_height_has_an_empty_intervening_band geom.2.2.2.2.2 ⟨H 0,0,origin,rfl⟩ miss
  subst v
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  let Z:=fun i (q:s.carrier)=>coordinateToEuclidean (Y i q)
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have spatial(i:ℕ)(q:s.carrier): Z i q=(t i)⁻¹ • (X i q-o i):=by
    dsimp only [Z,Y,b,X,o,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have windows(z:E3)(seg:H z∈uIcc (H x) (H y))(off:H z=H y→z≠y):∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,dist (Z i q) z<R → surfaceCurvatureScale (Y i) q≤B:=by
    have reg:z∉S:=by
      intro zs
      have eq:=hgap _ ⟨z,zs,rfl⟩ seg
      exact off eq (geom.2.2.1 zs ys eq)
    obtain ⟨U,op,sub,B,_,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o D.l (isCompact_singleton (x:=z)) (fun u hu=>by rw [mem_singleton_iff.mp hu];exact reg)
    obtain ⟨R,rp,inside⟩:=Metric.isOpen_iff.mp op z (sub (mem_singleton z))
    refine ⟨R,rp,B,?_⟩
    filter_upwards [cap] with i bound q hq
    have hit:=bound q (inside (mem_ball.mpr ((spatial i q) ▸ hq)))
    change t i*κ i q≤B at hit
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) q (bp i)]
    have eq:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 q
    simp only [sub_zero] at eq
    dsimp only [κ] at hit
    rw [eq] at hit
    convert hit using 1
    dsimp only [b];field_simp
  have boundary:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here y ys
  have aligned:=every_actual_flat_germ_across_a_regular_band_from_an_entire_punctured_flat_level_has_that_levels_unoriented_normal s p b D.l bp mu flat.1 x y sep windows (fun v off same=>boundary v same off) germ
  obtain ⟨z,zs,zm⟩:=every_flat_germ_at_an_intermediate_zoom_of_a_true_off_origin_core_forces_some_secondary_curvature_concentration_at_its_exact_height s D.l D.finer a t D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz p nz here blow mu rfl germ
  apply none
  refine ⟨z,zs,?_⟩
  rcases aligned with same|opp
  · dsimp only [H];rwa [same]
  · dsimp only [H];rwa [opp,inner_neg_left,inner_neg_left,neg_inj]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height
