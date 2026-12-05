import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The whole original surface above a neighborhood of the regular
middle fiber is transverse on the selected scales. Any real-linear
coordinate change on the projection plane is allowed. -/
theorem at_each_regular_point_of_an_actual_flat_leaf_all_original_scaled_plane_projections_are_locally_invertible_in_a_fixed_neighborhood
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){y:E3}(level:inner ℝ y m=c)(yr:y∉S):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃U:Set E3,IsOpen U ∧ y∈U ∧ ∀ᶠ i in (l:Filter ℕ),∀e:ℂ≃L[ℝ]ℂ,
      IsLocalHomeomorphOn ((e.toContinuousLinearMap.comp (concentrationPlaneProjection flat.1)) ∘ Z i)
        ((Z i) ⁻¹' U) := by
  intro Z
  let X:=coordinateToEuclidean ∘ s.position
  let n:=N ∘ X
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let Q:=concentrationPlaneProjection flat.1
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s n nc unit orth flat.1
  obtain ⟨U,op,sub,ctl⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits outside flat
    (isCompact_singleton (x:=y)) (fun z h=>by rcases mem_singleton_iff.mp h with rfl;exact ⟨level,yr⟩) (show (0:ℝ)<1 by norm_num)
  refine ⟨U,op,sub (mem_singleton y),?_⟩
  filter_upwards [ctl] with i ready
  have ok:IsLocalHomeomorphOn (Q ∘ X) ((Z i) ⁻¹' U):=loc.mono (by
    intro p hp zero
    have z:inner ℝ (n p) m=0:=(real_inner_comm _ _).trans zero
    have one:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1];norm_num
    rcases ready p hp with plus|minus
    · have h:=abs_real_inner_le_norm (n p-m) m
      rw [inner_sub_left,z,one,flat.1,mul_one] at h
      norm_num at h
      exact plus.not_ge h
    · have h:=abs_real_inner_le_norm (n p+m) m
      rw [inner_add_left,z,one,flat.1,mul_one] at h
      norm_num at h
      exact minus.not_ge h)
  intro e
  let j:ℂ≃ₜℂ:=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').trans e.toHomeomorph
  have eq:((e.toContinuousLinearMap.comp Q) ∘ Z i)=j ∘ (Q ∘ X):=by
    funext p
    change e (Q (a i • X p))=e (a i • Q (X p))
    rw [map_smul]
  rw [show concentrationPlaneProjection flat.1=Q from rfl,eq]
  exact j.isLocalHomeomorph.isLocalHomeomorphOn.comp ok (mapsTo_univ _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_regular_point_of_an_actual_flat_leaf_all_original_scaled_plane_projections_are_locally_invertible_in_a_fixed_neighborhood
