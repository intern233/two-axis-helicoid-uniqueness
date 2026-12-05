import TwoAxisHelicoid.PaperEveryPositiveHeightInEveryDirectionIsAttainedAtUniformlyBoundedRadiusByTrueOriginalMaterialOnEachIntermediateZoomAtARemoteConcentratingCurvatureCore
import TwoAxisHelicoid.PaperAtTheExactHeightOfEachRegularMaterialPointInAFirstMergerSecondaryZoomEitherARealSingularityOccursOrEveryNeighborhoodRetainsPositiveMaterialCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem every_horizontal_height_of_every_intermediate_concentrating_core_zoom_has_material_with_persistent_positive_curvature_arbitrarily_near_a_mark_at_proportional_distance_from_its_origin :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    ∀(p:ℕ→s.carrier){t:ℕ→ℝ},(∀i,0<t i)→Tendsto t (D.l:Filter ℕ) (𝓝 0)→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let o:=fun i=>X i (p i)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop→
    ∀h>0,∃y:E3,‖y‖≤C*h ∧ inner ℝ n y=h ∧
      ∀R>0,∃ε>0,∀ᶠ i in (D.l:Filter ℕ),∃u:s.carrier,dist (Z i u) y<R ∧ ε≤t i*κ i u := by
  classical
  obtain ⟨C,cp,pick⟩:=every_concentrating_secondary_zoom_at_a_remote_original_mark_has_material_at_each_prescribed_positive_height_in_every_unit_direction_with_radius_proportional_to_that_height
  obtain ⟨γ,gp,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  refine ⟨max C γ⁻¹,cp.trans_le (le_max_left _ _),?_⟩
  intro s core a D w n nz wh flat ν normal p t tp tz X o Z κ ow grow h hp
  let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
  by_cases ys:∃y∈S,inner ℝ n y=h
  · obtain ⟨y,mem,level⟩:=ys
    have origin:(0:E3)∈S:=by
      intro r rp B
      filter_upwards [grow.eventually_gt_atTop B] with i large
      exact ⟨p i,by simpa only [o,X,sub_self,smul_zero,dist_self] using rp,large⟩
    have chord:=(graph D nz wh flat normal (Eventually.of_forall tp) tz ow).2.1 y mem 0 origin
    have lev:inner ℝ y n=h:=(real_inner_comm n y).trans level
    change γ*dist y 0≤|inner ℝ y n-inner ℝ (0:E3) n| at chord
    rw [dist_zero_right,inner_zero_left,sub_zero,lev,abs_of_pos hp] at chord
    have norm:‖y‖≤γ⁻¹*h:=by rw [←div_eq_inv_mul,le_div_iff₀ gp,mul_comm];exact chord
    refine ⟨y,norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le),level,?_⟩
    intro R rp
    refine ⟨1,zero_lt_one,(mem R rp 1).mono ?_⟩
    rintro i ⟨u,near,large⟩
    exact ⟨u,near,large.le⟩
  · have sh:=D.marks.shrinks.mono_left D.finer
    obtain ⟨v,y,bound,level,lim,_⟩:=pick s D.l D.marks.positive tp sh tz p nz ow grow n flat.1 h hp
    have free:∀x∈S,inner ℝ n x≠inner ℝ n y:=fun x xm eq=>ys ⟨x,xm,eq.trans level⟩
    refine ⟨y,bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),level,?_⟩
    have keep:=at_any_material_point_of_a_nonsingular_height_every_spatial_neighborhood_of_a_concentrating_secondary_core_zoom_retains_strictly_positive_original_curvature D nz wh flat normal p tp tz ow grow v lim free
    intro R rp
    obtain ⟨ε,ep,all⟩:=keep R rp
    refine ⟨ε,ep,all.mono ?_⟩
    rintro i ⟨u,near,large⟩
    have rep:coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) u)=Z i u:=by
      dsimp only [Z,X,o,centeredCurvatureDilation]
      rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
    exact ⟨u,rep ▸ near,large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_horizontal_height_of_every_intermediate_concentrating_core_zoom_has_material_with_persistent_positive_curvature_arbitrarily_near_a_mark_at_proportional_distance_from_its_origin
