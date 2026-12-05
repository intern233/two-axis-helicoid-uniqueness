import TwoAxisHelicoid.PaperBetweenTwoSameSignTransverseCrossingsOfAnyTrueOriginalSurfaceThereIsAnOppositelyOrientedOrTangentMaterialPoint
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem a_geometric_unit_normal_on_the_actual_raw_image_is_a_tube_unit_normal_in_each_original_chart
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N) :
    let X:=coordinateToEuclidean ∘ s.position
    Continuous (N ∘ X) ∧ ∀p:s.carrier,TubeUnitNormalAt s.position p (N (X p)) := by
  intro X
  have cX : Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  refine ⟨normal.continuous.comp_continuous cX (fun w=>⟨w,rfl⟩),?_⟩
  intro p
  let e:=chartAt ℂ p
  have src:p∈e.source:=mem_chart_source ℂ p
  have hz:e p∈e.target:=e.map_source src
  refine ⟨normal.unit _ ⟨p,rfl⟩,e,s.regular_charts p,src,?_⟩
  intro v
  have d:=tube_chart_position_hasFDerivAt (s.regular_charts p) hz
  have inside : ∀ᶠ w in 𝓝 (e p), (coordinateToEuclidean ∘ (s.position ∘ e.symm)) w ∈ s.image :=
    Filter.Eventually.of_forall (fun w=>⟨e.symm w,rfl⟩)
  have ortho:=normal.perpendicular _ _ _ d inside v
  rw [tube_chart_position_fderiv (s.regular_charts p) hz,real_inner_comm]
  change inner ℝ _ (N (coordinateToEuclidean (s.position (e.symm (e p)))))=0 at ortho
  rw [e.left_inv src] at ortho
  exact ortho

/-- The sign comparison is stated with the material normal at the first
endpoint. It is unchanged by reversing the orientation of the entire surface. -/
theorem interior_original_material_with_opposite_or_zero_normal_component_between_two_same_sign_spatial_crossings
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (p q:s.carrier) :
    let X:=coordinateToEuclidean ∘ s.position
    let v:=X q-X p
    0 < (inner ℝ v (N (X p)))*(inner ℝ v (N (X q))) →
    ∃ t∈Ioo (0:ℝ) 1,∃ w:s.carrier,X w=X p+t • v ∧
      (inner ℝ v (N (X p)))*(inner ℝ v (N (X w)))≤0 := by
  intro X v same
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨cn,tube⟩:=a_geometric_unit_normal_on_the_actual_raw_image_is_a_tube_unit_normal_in_each_original_chart s normal
  rcases mul_pos_iff.mp same with ⟨left,right⟩|⟨left,right⟩
  · obtain ⟨t,ht,w,hw,sign⟩:=same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between s.closedEmbedding s.regular_charts cn tube p q (PathConnectedSpace.joined p q) left right
    exact ⟨t,ht,w,hw,mul_nonpos_of_nonneg_of_nonpos left.le sign⟩
  · have rev : X p-X q= -v:=by dsimp [v];abel
    have l : 0 < inner ℝ (X p-X q) (N (X q)):=by rw [rev,inner_neg_left];linarith
    have r : 0 < inner ℝ (X p-X q) (N (X p)):=by rw [rev,inner_neg_left];linarith
    obtain ⟨t,ht,w,hw,sign⟩:=same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between s.closedEmbedding s.regular_charts cn tube q p (PathConnectedSpace.joined q p) l r
    change X w=X q+t • (X p-X q) at hw
    change inner ℝ (X p-X q) (N (X w))≤0 at sign
    rw [rev,inner_neg_left] at sign
    refine ⟨1-t,⟨by linarith only [ht.2],by linarith only [ht.1]⟩,w,?_,mul_nonpos_of_nonpos_of_nonneg left.le (by linarith only [sign])⟩
    rw [hw,sub_smul,one_smul]
    dsimp only [v];rw [smul_sub,smul_sub];abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.interior_original_material_with_opposite_or_zero_normal_component_between_two_same_sign_spatial_crossings

