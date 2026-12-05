import TwoAxisHelicoid.PaperATrueParallelFoliationOfAnUnmarkedOriginalBlowdownGivesOnItsActualMaterialIndicesOneContinuousEntireCurvatureColumnSampledAtEveryHeightAndUniformFlatteningOfAllSheetsOutsideItsTube
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceEveryChoiceOfPhysicallySampledCentralPlaneNormalsVariesArbitrarilyLittleAcrossEveryUniformlyBoundedRatioOfSufficientlyLargeSpatialScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- This passage from subsequential foliations to the original large-scale
geometry chooses one entire physical curve for the whole requested window.
Its Lipschitz bound is independent of the window, accuracy, curvature
threshold and scale. Its unit normal can be chosen arbitrarily close to any
accurately sampled original central normal at that scale. -/
theorem if_all_raw_limits_are_genuine_parallel_foliations_then_at_every_sufficiently_far_physical_scale_one_uniformly_lipschitz_spine_tracks_all_bounded_hot_heights_and_all_original_material_outside_its_tube_is_flat
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (full:∀{a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3},IsFlatBlowdownPlane D.atlas m 0 → ∀t:ℝ,IsFlatBlowdownPlane D.atlas m t):
    let X:=coordinateToEuclidean ∘ s.position
    ∃C:ℝ,1≤C ∧ ∀R B:ℝ,∀ρ>0,∀ε>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,
      ∃(m:E3)(β:ℝ→E3), ‖m‖=1 ∧ ‖m-u a‖<ε ∧ β 0=0 ∧ (∀t:ℝ,inner ℝ (β t) m=t) ∧
      (∀t v:ℝ,dist (β t) (β v)≤C*|t-v|) ∧ Continuous β ∧
      (∀t∈Icc (-R) R,∃q:s.carrier,B*a<surfaceCurvatureScale s.position q ∧ dist (a • X q) (β t)<ρ) ∧
      (∀p:s.carrier,‖a • X p‖≤R → ρ≤dist (a • X p) (β (inner ℝ (a • X p) m)) →
        surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) := by
  intro X
  obtain ⟨C,c1,cone⟩:=the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound s
  refine ⟨C,c1,?_⟩
  intro R B ρ rp ε ep
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  choose a ab impossible using fun i:ℕ=>bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  obtain ⟨m,ms,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m):=mlim
  have central:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  obtain ⟨β,zero,ran,h,bc,material⟩:=D.the_same_genuine_entire_column_of_a_parallel_foliation_is_simultaneously_sampled_by_original_hot_points_at_all_bounded_heights_and_all_original_material_outside_its_tube_flattens (full D central) normal
  have lip (t v:ℝ) : dist (β t) (β v)≤C*|t-v| := by
    have bs(p:ℝ):β p∈D.P:=ran ▸ mem_range_self p
    have law:=(cone D central _ (bs t) _ (bs v)).2
    simpa only [inner_sub_left,h t,h v] using law
  obtain ⟨i,⟨atHeight,off⟩,near⟩:=((material R B ρ rp ε ep).and (Metric.tendsto_nhds.mp mc ε ep)).exists
  have dir:‖m-u (a (f i))‖<ε:=by rw [←dist_eq_norm,dist_comm];exact near
  obtain ⟨p,pr,away,both⟩:=impossible (f i) m β central.1 dir zero h lip bc atHeight
  obtain ⟨cv,lean⟩:=off p pr away
  exact lean.elim (fun z=>z.not_ge (both cv).1) (fun z=>z.not_ge (both cv).2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_all_raw_limits_are_genuine_parallel_foliations_then_at_every_sufficiently_far_physical_scale_one_uniformly_lipschitz_spine_tracks_all_bounded_hot_heights_and_all_original_material_outside_its_tube_is_flat
