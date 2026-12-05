import TwoAxisHelicoid.PaperUnboundedExactPlaneSectionCountsYieldActualSingularDoubleOrPlanarLeafContactsAtEveryPositiveRadiusOfTheSameAtlas
import TwoAxisHelicoid.PaperEveryNonfillableOriginalEndHasWholePlaneComponentsConcentratingAtActualSingularDoubleOrFlatContactsOnEveryEquator
import TwoAxisHelicoid.PaperEveryEssentialCoordinateNormalOfAnActualAffineBlowdownPlaneForcesItsEntireCentralPlane
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Given only the original surface and its geometric normal, two
distinct coordinate equators have actual singular, double-sheet, or
entire planar-leaf contacts on every positive spatial sphere of the same prescribed blowdown. The same
two coordinate directions work before the scaling sequence is chosen. -/
theorem two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_sphere_of_every_blowdown
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ∃i j:Fin 3,i≠j ∧ ∀k:Fin 3,k=i ∨ k=j →
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),(l:Filter ℕ)≤atTop→
      Tendsto a atTop (𝓝 0)→
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V→
        surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)→
      (∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)→
      (∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)→
      ∀ρ:ℝ,0<ρ→∃x:E3,‖x‖=ρ ∧ x k=0 ∧ x∈L ∧ (x∈S ∨
        HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x ∨ ∀y∈A.leaf x,y k=0):=by
  classical
  have raw:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨T,hT⟩:=geometric_unit_normal_has_induced_atlas raw normal
  let _:=T
  by_cases fill:∃U:ChartedSpace ℂ (OnePoint s.image),letI:=U
    IsManifold 𝓘(ℂ,ℂ) ω (OnePoint s.image) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:s.image→OnePoint s.image)
  · obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate raw hT fill
    obtain ⟨i,j,ij,ei,ej⟩:=at_least_two_different_cartesian_height_differentials_of_any_original_filled_end_are_essential raw normal hT E he
    refine ⟨i,j,ij,?_⟩
    intro k which a l S L A finer sh reg hits out ρ positive
    let Y:=(fun q:s.image=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    have ess:¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0:=which.elim (fun h=>h ▸ ei) (fun h=>h ▸ ej)
    obtain ⟨B,count,D,force⟩:=an_essential_actual_cartesian_height_forces_unbounded_component_multiplicity_on_its_own_equator_at_all_scales raw normal hT k E he ess
    let H:E3→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 3=>ℝ) k
    obtain ⟨b,levels⟩:=every_sufficiently_high_original_cartesian_level_is_proper_with_no_compact_component raw k
    obtain ⟨c,good,high⟩:=(count.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=max D b)) nonempty_Ioi
    have dc:D < |c|:=((le_max_left D b).trans_lt high).trans_le (le_abs_self _)
    have bc:b < |c|:=((le_max_right D b).trans_lt high).trans_le (le_abs_self _)
    obtain ⟨proper,free⟩:=levels c bc
    let Z:={p:s.image|(p:E3) k=c}
    have finite:{C:Set Z|C∈range connectedComponent ∧ IsCompact C}.Finite:=by
      apply finite_empty.subset
      rintro C ⟨⟨p,rfl⟩,cp⟩
      exact (free p cp).elim
    exact whole_plane_component_counts_on_every_scaling_sequence_give_singular_double_or_entire_planar_leaf_contacts_at_each_prescribed_radius
      s rfl normal H c proper finite (force c dc good) A finer sh reg hits out ρ positive
  · refine ⟨0,1,by decide,?_⟩
    intro k _ a l S L A finer sh reg hits out ρ positive
    let m:E3:=EuclideanSpace.single k 1
    have um:‖m‖=1:=by simp [m]
    have coord(y:E3):inner ℝ y m=y k:=by
      rw [real_inner_comm,show m=EuclideanSpace.single k 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul]
    let H:E3→L[ℝ]ℝ:={
      toFun:=fun v=>inner ℝ v m
      map_add':=fun a b=>inner_add_left _ _ _
      map_smul':=fun r v=>real_inner_smul_left _ _ _
      cont:=continuous_id.inner continuous_const }
    obtain ⟨E,ct,force⟩:=each_direction_of_a_nonfillable_original_end_has_diverging_whole_plane_component_counts_on_its_own_equator_at_each_blowdown s rfl normal hT fill m um
    obtain ⟨c,ce⟩:=(ct.dense_compl ℝ).nonempty
    obtain ⟨_,levels⟩:=the_whole_sections_in_each_physical_direction_have_open_components_and_no_high_compact_components s rfl m um
    obtain ⟨x,nx,zero,sup,contact⟩:=whole_plane_component_counts_on_every_scaling_sequence_give_singular_double_or_entire_planar_leaf_contacts_at_each_prescribed_radius
      s rfl normal H c (levels c).1 (every_affine_physical_plane_has_only_finitely_many_compact_whole_sections s rfl m um c)
      (force c ce) A finer sh reg hits out ρ positive
    exact ⟨x,nx,(coord x).symm.trans zero,sup,contact.imp_right (fun h=>h.imp_right (fun flat y hy=>(coord y).symm.trans (flat y hy)))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_sphere_of_every_blowdown

