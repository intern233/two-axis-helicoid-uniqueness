import TwoAxisHelicoid.PaperCentralCoordinatePlanesOfAllRawBlowdownsSelectOneActualNormalAcrossEveryOriginalScale
import TwoAxisHelicoid.PaperEveryEssentialCoordinateNormalOfAnActualAffineBlowdownPlaneForcesItsEntireCentralPlane
import TwoAxisHelicoid.PaperEveryBlowdownOfTheActualTwoAxisSurfaceHasAnAffineFlatCoordinatePlaneWithoutEndAssumptions
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- For every prescribed true puncture on the original two-axis surface,
either a Cartesian height is genuinely meromorphic or a single fixed
coordinate central plane belongs to every blowdown and is sampled by the
actual material normals across all physical scales. -/
theorem a_meromorphic_cartesian_height_or_one_single_central_plane_in_every_actual_blowdown
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    letI:=T
    ∀(E:PuncturedComplexEnd s.image),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image→
    let Y:=(fun x:s.image=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    let X:=coordinateToEuclidean ∘ s.position
    (∃k:Fin 3,MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0) ∨
    ∃k:Fin 3,let m:E3:=EuclideanSpace.single k 1
      originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀{a:ℕ→ℝ} {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop)
    (_shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (_blowup: ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (_hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V), IsFlatBlowdownPlane A m 0 ∧
        ∀(n:E3)(d:ℝ),IsFlatBlowdownPlane A n d→n=m ∨ n= -m:=by
  let _:=T
  intro E he Y X
  by_cases has:∃k:Fin 3,MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0
  · exact Or.inl has
  right
  obtain ⟨k,lim⟩:=central_coordinate_planes_on_every_original_blowdown_select_a_single_physical_normal_at_all_scales s normal (by
    intro a l finer shr S L A blow reg hits out
    obtain ⟨j,d,seed⟩:=every_raw_blowdown_of_the_original_two_axis_surface_has_some_genuine_affine_coordinate_plane s horizontal vertical finer shr A blow reg hits out
    exact ⟨j,an_essential_directional_differential_normal_to_a_genuine_affine_level_forces_the_whole_central_level s rfl normal hT j finer shr A blow reg hits out seed E he (fun mer=>has ⟨j,mer⟩)⟩)
  refine ⟨k,lim,?_⟩
  intro a l finer shr S L A blow reg hits out
  let m:E3:=EuclideanSpace.single k 1
  have unit:‖m‖=1:=by simp [m]
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a shr finer A blow reg hits out).1
  obtain ⟨x,lev,free⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit 0
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have fp:IsFlatBlowdownPlane A m 0:=A.flat_plane_of_original_normal_approximations finer reg hits out (N ∘ X)
    un orth unit ⟨x,free,(real_inner_comm _ _).trans lev⟩ (lim.on_filter A.positive (shr.mono_left finer))
  exact ⟨fp,fun n d flat=>flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shr finer A blow reg hits out flat fp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_meromorphic_cartesian_height_or_one_single_central_plane_in_every_actual_blowdown
