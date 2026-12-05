import TwoAxisHelicoid.PaperEveryUnmarkedOriginalBlowdownFoliatedByAllParallelTruePlanesHasOneGenuineEntireSingularCurveThroughTheOriginWithTheSameLipschitzBoundOnEveryScale
import TwoAxisHelicoid.PaperEveryGenuineBlowdownOfEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusFoliatesAllOfSpaceByParallelPlanesWithOneProperSingularColumn
import TwoAxisHelicoid.PaperAllActualMaterialInOneUniformNeighborhoodOfAnyCompactConnectedPartOfTheOriginalCurvatureColumnCanBeJoinedInsideEveryPrescribedOpenCorridorAroundThatPart
import TwoAxisHelicoid.PaperPositiveHeightMaterialSamplesJoinTheirActualAxisAtTheSameBlowdownHeightInTheTrueUpperHalfspace
import TwoAxisHelicoid.PaperApproximationAtEverySpatialToleranceOnAFilterFinerThanTheNaturalTailChoosesOneUniformlyConvergentFamilyOfActualMaterialRepresentatives
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The ordinary column joins material over *different* positive levels.
The noncentral singularity can lie anywhere in its own affine level. -/
theorem all_original_marks_limiting_to_any_two_points_above_a_fixed_positive_or_zero_floor_on_a_true_flat_blowdown_join_in_the_same_original_superlevel_component
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)
    {b:ℝ}(floor:0≤b){x y:E3}(hx:b < inner ℝ x m)(hy:b < inner ℝ y m):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p q:ℕ→s.carrier),Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 x) →
      Tendsto (fun i=>X i (q i)) (D.l:Filter ℕ) (𝓝 y) →
        ∀ᶠ i in (D.l:Filter ℕ),q i∈connectedComponentIn {w:s.carrier|b < inner ℝ (X i w) m} (p i):=by
  intro X p q px qy
  let h:=fun z:E3=>inner ℝ z m
  let O:={z:E3|b<h z}
  have op:IsOpen O:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have full:=D.every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane flat
  obtain ⟨_,_,curve⟩:=at_every_true_parallel_foliation_of_the_original_surface_one_genuine_entire_lipschitz_column_through_zero_is_exactly_the_singular_set_with_a_single_bound_for_all_scales s
  obtain ⟨β,_,ran,height,_,bc⟩:=curve D full
  have singular(t:ℝ):β t∈D.P:=ran ▸ mem_range_self t
  have choice(t:ℝ):∃r:ℕ→s.carrier,Tendsto (fun i=>X i (r i)) (D.l:Filter ℕ) (𝓝 (β t)):=by
    let _ :Nonempty s.carrier:=⟨p 0⟩
    obtain ⟨r,_,near⟩:=one_same_filter_selection_of_admissible_material_representatives_converges_uniformly_when_every_fixed_tolerance_is_eventually_attainable (D.l:Filter ℕ) D.finer (fun _ (_:s.carrier)=>True) (fun i r (_:Unit)=>X i r) (fun _=>β t) (by
      intro ε ep
      filter_upwards [D.finer (D.hits _ (D.inside (singular t)) _ (ball_mem_nhds _ ep))] with i ⟨r,hr⟩
      exact ⟨r,trivial,fun _=>hr⟩)
    exact ⟨r,near.tendsto_at ()⟩
  choose r rc using choice
  let U:=fun i=>(X i) ⁻¹' O
  have attach(z:E3)(high:b<h z)(v:ℕ→s.carrier)(vz:Tendsto (fun i=>X i (v i)) (D.l:Filter ℕ) (𝓝 z)):
      ∀ᶠ i in (D.l:Filter ℕ),v i∈connectedComponentIn (U i) (r (h z) i):=by
    let w:=β (h z)
    have wh:h w=h z:=height _
    have nz:w≠0:=by
      intro eq
      have zero:h w=0:=by simp [eq,h]
      exact (floor.trans_lt high).ne' (wh.symm.trans zero)
    have wo:w∈O:=show b<h w from wh.symm ▸ high
    have unique(u:E3)(pin:u∈D.P)(hz:inner ℝ u m=h z):u=w:=by
      obtain ⟨t,rfl⟩:=ran.symm ▸ pin
      rw [height t] at hz;rw [hz]
    by_cases same:z=w
    · have lim:Tendsto (fun i=>X i (v i)) (D.l:Filter ℕ) (𝓝 w):=same ▸ vz
      exact arbitrary_two_original_samples_at_a_nonzero_singularity_share_the_actual_component_of_every_neighborhood s D.atlas.positive D.shrinks D.finer nz (D.singular _ (singular _)) (op.mem_nhds wo) _ v (rc _) lim
    obtain ⟨zr,leaf,_,cl⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf D.finer D.atlas D.regular D.hits D.outside (full (h z)) (singular (h z)) wh unique z rfl same
    have sub:D.atlas.leaf z⊆O:=by
      rw [leaf];intro u hu;change b<h u;rw [show h u=h z from hu.1];exact high
    exact original_samples_on_a_leaf_attach_inside_a_given_open_region_to_any_nonzero_singular_adherent_material_seed s D.shrinks D.finer D.atlas D.regular D.hits D.outside op zr sub cl wo nz (D.singular _ (singular _)) v _ vz (rc _)
  let I:=Icc (min (h x) (h y)) (max (h x) (h y))
  let K:=β '' I
  have ks:K⊆D.P:=by rintro _ ⟨t,_,rfl⟩;exact singular t
  have ko:K⊆O:=by
    rintro _ ⟨t,ht,rfl⟩
    change b < inner ℝ (β t) m
    rw [height];exact (lt_min hx hy).trans_le ht.1
  have left:β (h x)∈K:=⟨h x,⟨min_le_left ..,le_max_left ..⟩,rfl⟩
  have right:β (h y)∈K:=⟨h y,⟨min_le_right ..,le_max_right ..⟩,rfl⟩
  obtain ⟨V,vo,sub,_,links⟩:=D.all_original_material_in_one_uniform_open_neighborhood_of_a_compact_preconnected_part_of_the_curvature_column_can_be_joined_in_every_prescribed_open_corridor_around_it (isCompact_Icc.image bc) (isPreconnected_Icc.image β bc.continuousOn) ks op ko
  filter_upwards [links,(rc (h x)).eventually (vo.mem_nhds (sub left)),(rc (h y)).eventually (vo.mem_nhds (sub right)),attach x hx p px,attach y hy q qy] with i join hi hj pin qin
  obtain ⟨γ,stay⟩:=join _ _ hi hj
  have bridge:r (h y) i∈connectedComponentIn (U i) (r (h x) i):=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range (by rintro _ ⟨t,rfl⟩;exact stay t) γ.target_mem_range
  change q i∈connectedComponentIn (U i) (p i)
  rw [←connectedComponentIn_eq pin,connectedComponentIn_eq bridge]
  exact qin
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_original_marks_limiting_to_any_two_points_above_a_fixed_positive_or_zero_floor_on_a_true_flat_blowdown_join_in_the_same_original_superlevel_component
