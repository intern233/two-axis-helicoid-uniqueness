import TwoAxisHelicoid.PaperAPersistentTrueCentralAxisForcesTheFullRegularParallelPlaneFoliationAtEveryBlowdown
import TwoAxisHelicoid.PaperTheActualFlatteningAxisSelectsAMeromorphicPrimitivePoleAndAWeierstrassPoleOfOrderAtLeastTwo
import TwoAxisHelicoid.PaperFullFlatRawLevelsGiveUniformTwoAxisFlatteningInEveryOffAxisCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Across all scales, a genuine central plane perpendicular to a
contained line forces an actual meromorphic primitive and height
differential, of respective orders n<0 and n-1, on the physical end. -/
theorem a_persistent_central_plane_perpendicular_to_a_contained_straight_axis_forces_a_genuine_height_pole_at_the_original_puncture
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0):
    ∃k:Fin 3,((m=e1 ∧ k=0) ∨ (m=e3 ∧ k=2)) ∧
    letI:=T
    ∀(E:PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∃(F:ℂ→ℂ)(n:ℤ),n<0 ∧ MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=n ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=(E.coord.symm z:E3) k ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z) ∧
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z k) 0=(n-1:ℤ):=by
  have fol:=a_persistent_central_plane_perpendicular_to_an_actual_contained_axis_forces_the_full_parallel_foliation_on_every_blowdown s hs normal hT horizontal vertical axis common
  have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m:=by
    intro a ap sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
    obtain ⟨_,_,levels⟩:=fol (a ∘ k) (sh.comp inc.tendsto_atTop) finer A org blow reg hits outside
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,fun x off=>⟨((levels _).2 x rfl off).1,(levels _).1⟩⟩
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have mu:‖m‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rcases axis with rfl|rfl
    · rw [e1,norm_coord_sq];norm_num
    · rw [e3,norm_coord_sq];norm_num
  apply the_flattening_true_axis_has_a_genuine_primitive_pole_and_a_height_form_pole_of_order_at_least_two s hs normal hT horizontal vertical axis mu
  intro κ kp ε ep
  obtain ⟨R,rp,all⟩:=full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s un orth m full kp ep
  exact ⟨R,rp,fun p large cone=>(all p large cone).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_persistent_central_plane_perpendicular_to_a_contained_straight_axis_forces_a_genuine_height_pole_at_the_original_puncture
