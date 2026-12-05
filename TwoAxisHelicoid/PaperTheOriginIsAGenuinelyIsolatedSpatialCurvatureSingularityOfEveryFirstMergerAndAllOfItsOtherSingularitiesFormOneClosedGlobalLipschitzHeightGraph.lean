import TwoAxisHelicoid.PaperEveryCentralPlaneOfEveryGenuineFirstMergerContainsExactlyTheOriginAndOneGenuineSingularityAtUnitDistanceApproachedByAllCriticalMaterialBridges
import TwoAxisHelicoid.PaperTheClosureOfAllNonzeroHeightSingularitiesIsAGlobalBilipschitzGraphOverAClosedSetOfRealHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The actual origin is isolated in the full three-dimensional singular set.
Every remaining singularity lies on one closed graph, parametrized with a
global Lipschitz bound by its actual height. The graph includes the unique
singular unit contact in the central plane. -/
theorem the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let h:=fun x:E3=>inner ℝ x m
    let S:=D.P \ {0}
    ∃w∈S,h w=0 ∧ ‖w‖=1 ∧ ∃C:ℝ,0<C ∧
      (∀x∈S,∀y∈S,dist x y≤C*|h x-h y|) ∧
      (∀x∈S,1/(1+C)≤‖x‖) ∧ IsClosed S ∧
      IsClosedEmbedding (fun x:S=>h x) ∧ IsProperMap (fun x:S=>h x) ∧ IsClosed (h '' S) := by
  intro h S
  obtain ⟨w,wu,wl,level,_,_,_⟩:=on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge D flat
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have ws:w∈S:=⟨((Set.ext_iff.mp level w).mpr (mem_insert_of_mem _ (mem_singleton w))).1,wn⟩
  have plains:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat
  have unique(x:E3)(xs:x∈S)(y:E3)(ys:y∈S)(same:h x=h y):x=y:=by
    by_cases mid:h y=0
    · have wOnly(v:E3)(vs:v∈S)(zero:h v=0):v=w:=by
        have pair:v∈D.P∩{v:E3|inner ℝ v m=0}:=⟨vs.1,zero⟩
        rw [level,mem_insert_iff,mem_singleton_iff] at pair
        exact pair.resolve_left vs.2
      exact (wOnly x xs (same.trans mid)).trans (wOnly y ys mid).symm
    by_contra ne
    obtain ⟨A,B,_,_,ab,eq⟩:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside (plains y ys.1 ys.2) xs.1 ys.1 same rfl ne
    have dot:=congrArg h eq
    change inner ℝ (A • x+B • y) m=inner ℝ 0 m at dot
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_zero_left] at dot
    change A*h x+B*h y=0 at dot
    rw [same,←add_mul,ab,one_mul] at dot
    exact mid dot
  obtain ⟨B,b1,near⟩:=every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  have nearPair(x:E3)(xs:x∈S)(y:E3)(ys:y∈S)(room:B*|h y-h x|<‖x‖):dist y x≤B*|h y-h x|:=by
    obtain ⟨z,zs,zh,bd⟩:=near (plains y ys.1 ys.2) x xs.1 xs.2 room
    have zn:z≠0:=by rintro rfl;rw [dist_zero_left] at bd;exact room.not_ge bd
    exact unique z ⟨zs,zn⟩ y ys zh ▸ bd
  let C:=2*B
  have Cpos:0<C:=by dsimp only [C];linarith
  have control(x:E3)(xs:x∈S)(y:E3)(ys:y∈S):dist x y≤C*|h x-h y|:=by
    let d:=|h x-h y|
    have dp:0≤d:=abs_nonneg _
    have bp:0≤B:=zero_le_one.trans b1
    have lo:B*d≤C*d:=by dsimp only [C];nlinarith only [mul_nonneg bp dp]
    by_cases fit:B*d<‖y‖
    · exact (nearPair y ys x xs fit).trans lo
    by_cases fit':B*d<‖x‖
    · have bd:=nearPair x xs y ys (by rwa [abs_sub_comm])
      rw [dist_comm y x,abs_sub_comm (h y) (h x)] at bd
      exact bd.trans lo
    have tri:=dist_triangle x 0 y
    rw [dist_zero_right,dist_zero_left] at tri
    change dist x y≤(2*B)*d
    nlinarith only [tri,le_of_not_gt fit,le_of_not_gt fit']
  have lower(x:E3)(xs:x∈S):1/(1+C)≤‖x‖:=by
    have nearW:=control w ws x xs
    rw [show h w=0 from wl,zero_sub,abs_neg] at nearW
    have bounded:|h x|≤‖x‖:=by
      have est:=abs_real_inner_le_norm x m
      rw [flat.1,mul_one] at est
      exact est
    have tri:=dist_triangle w x 0
    rw [dist_zero_right,dist_zero_right,wu] at tri
    apply (div_le_iff₀ (by linarith : 0<1+C)).mpr
    nlinarith only [tri,nearW,mul_le_mul_of_nonneg_left bounded Cpos.le]
  have closed:IsClosed S:=by
    have eq:S=D.P∩{v:E3|1/(1+C)≤‖v‖}:=by
      ext v
      constructor
      · exact fun vs=>⟨vs.1,lower _ vs⟩
      · rintro ⟨sv,large⟩
        refine ⟨sv,?_⟩
        rintro (rfl : v=0)
        change 1/(1+C)≤‖(0:E3)‖ at large
        rw [norm_zero] at large
        exact (not_le_of_gt (by positivity : 0<1/(1+C))) large
    exact eq ▸ (D.pClosed.inter (isClosed_le continuous_const continuous_norm))
  have lh:h=(innerSL ℝ m:E3→ℝ):=by funext x;exact real_inner_comm _ _
  have uc:UniformContinuous h:=lh ▸ (innerSL ℝ m).uniformContinuous
  have pack:=a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure S h uc C Cpos control
  rw [closed.closure_eq] at pack
  exact ⟨w,ws,wl,wu,C,Cpos,control,lower,closed,pack.2.1,pack.2.2.1,pack.2.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph
