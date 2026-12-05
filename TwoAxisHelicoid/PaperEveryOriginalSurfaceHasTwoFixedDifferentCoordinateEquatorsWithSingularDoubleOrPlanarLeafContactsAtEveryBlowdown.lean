import TwoAxisHelicoid.PaperAtLeastTwoDistinctCartesianHeightDifferentialsAreEssentialAtEveryConformalFillingOfAnyOriginalSurface
import TwoAxisHelicoid.PaperEveryNonfillableOriginalEndHasWholePlaneComponentsConcentratingAtActualSingularDoubleOrFlatContactsOnEveryEquator
import TwoAxisHelicoid.PaperEveryEssentialCoordinateNormalOfAnActualAffineBlowdownPlaneForcesItsEntireCentralPlane
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Given only the original surface and its geometric normal, two
distinct coordinate equators have actual singular, double-sheet, or
entire planar-leaf contacts on every prescribed blowdown. The same
two coordinate directions work before the scaling sequence is chosen. -/
theorem two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_blowdown_of_any_original_surface
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ∃i j:Fin 3,i≠j ∧ ∀k:Fin 3,k=i ∨ k=j →
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),(l:Filter ℕ)≤atTop→
      Tendsto a atTop (𝓝 0)→
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V→
        surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)→
      (∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)→
      (∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)→
      ∃x:E3,‖x‖=1 ∧ x k=0 ∧ x∈L ∧ (x∈S ∨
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
    intro k which a l S L A finer sh reg hits out
    let Y:=(fun q:s.image=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    have ess:¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0:=which.elim (fun h=>h ▸ ei) (fun h=>h ▸ ej)
    obtain ⟨B,count,D,force⟩:=an_essential_actual_cartesian_height_forces_unbounded_component_multiplicity_on_its_own_equator_at_all_scales raw normal hT k E he ess
    obtain ⟨R,atlas⟩:=high_whole_cartesian_component_concentration_is_singular_or_double_or_on_an_entire_constant_height_leaf s rfl normal k
    obtain ⟨c,good,high⟩:=(count.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=max D R)) nonempty_Ioi
    obtain ⟨x,len,zero,many⟩:=force c (((le_max_left D R).trans_lt high).trans_le (le_abs_self _))
      good a A.positive sh l finer
    obtain ⟨sup,contact⟩:=atlas c (((le_max_right D R).trans_lt high).trans_le (le_abs_self _)) A finer reg hits out x many
    refine ⟨x,len,zero,sup,contact.imp_right (fun h=>h.imp_right (fun flat y hy=>(flat y hy).trans zero))⟩
  · refine ⟨0,1,by decide,?_⟩
    intro k _ a l S L A finer sh reg hits out
    let m:E3:=EuclideanSpace.single k 1
    have um:‖m‖=1:=by simp [m]
    have coord(y:E3):inner ℝ y m=y k:=by
      rw [real_inner_comm,show m=EuclideanSpace.single k 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨E,ct,force⟩:=every_nonfillable_original_end_has_a_singular_double_or_whole_flat_leaf_contact_of_divergent_whole_plane_component_count_on_each_equator
      s rfl normal hT fill m um
    obtain ⟨c,ce⟩:=(ct.dense_compl ℝ).nonempty
    obtain ⟨x,nx,zero,sup,_,contact⟩:=force c ce A finer sh reg hits out
    exact ⟨x,nx,(coord x).symm.trans zero,sup,contact.imp_right (fun h=>h.imp_right (fun flat y hy=>(coord y).symm.trans (flat y hy)))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_blowdown_of_any_original_surface

