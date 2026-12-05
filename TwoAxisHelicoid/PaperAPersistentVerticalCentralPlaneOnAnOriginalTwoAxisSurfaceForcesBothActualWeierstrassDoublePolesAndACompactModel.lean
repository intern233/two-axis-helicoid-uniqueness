import TwoAxisHelicoid.PaperARealVerticalHeightDoublePoleAndOriginalOffAxisFlatteningForceTheTrueGaussLogarithmicDoublePoleAndCompactModel
import TwoAxisHelicoid.PaperAPersistentCentralPlaneNormalToATrueContainedAxisForcesTheExactPhysicalHeightDoublePoleInEveryActualComplexPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- For the vertical branch of the original two-axis problem, a persistent
central blowdown plane is sufficient for both double poles. The conclusion
uses the genuine coordinate differential and the actual Gauss map in each
specified chart, and produces the compact Weierstrass model. -/
theorem a_persistent_vertical_central_plane_on_an_original_two_axis_surface_forces_both_actual_double_poles_and_a_compact_model
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3 → ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3 → ℝ)∈range s.position)
    (common:∀(a:ℕ → ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V  →  surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A e3 0):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → 
    let X:=fun p:M=>WithLp.ofLp (p:E3)
    let Y:=X ∘ E.coord.symm
    (∃W:ℂ → ℂ,MeromorphicAt W 0 ∧ meromorphicOrderAt W 0=(-1:ℤ) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),(W z).re=Y z 2 ∧ HasDerivAt W (immersionComplexCoefficient Y z 2) z) ∧
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
      meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=(-2:ℤ) ∧
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0=(-2:ℤ) ∧ Nonempty (CompactDoublePoleModel X):=by
  have axis:e3=e1 ∨ e3=e3:=Or.inr rfl
  have fol:=a_persistent_central_plane_perpendicular_to_an_actual_contained_axis_forces_the_full_parallel_foliation_on_every_blowdown s hs normal hT horizontal vertical axis common
  have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s e3:=by
    intro a ap sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
    obtain ⟨_,_,levels⟩:=fol (a ∘ k) (sh.comp inc.tendsto_atTop) finer A org blow reg hits outside
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,fun x off=>⟨((levels _).2 x rfl off).1,(levels _).1⟩⟩
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have vert:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,pp⟩:=vertical t
    exact hs ▸ ⟨p,congrArg coordinateToEuclidean pp⟩
  obtain ⟨k,which,measure⟩:=a_persistent_central_plane_perpendicular_to_a_true_axis_forces_a_simple_physical_height_and_exactly_double_height_differential_pole s hs normal hT horizontal vertical axis common
  have k2:k=2:=by
    rcases which with ⟨falseEq,_⟩|⟨_,ok⟩
    · have bad:=congrArg (fun v:E3=>v 0) falseEq
      norm_num [e1,e3] at bad
    · exact ok
  subst k
  let _:=T
  intro E atlas X Y
  obtain ⟨W,mer,order,law,hd,ho⟩:=measure E atlas
  refine ⟨⟨W,mer,order,law⟩,hd,ho,?_⟩
  apply a_genuine_simple_vertical_height_pole_and_original_off_axis_flattening_force_the_actual_gauss_double_pole_and_compact_model s hs normal hT vert ?_ E atlas W mer order (law.mono fun _ z=>z.1)
  intro κ kp ε ep
  obtain ⟨R,rp,all⟩:=full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s un orth e3 full kp ep
  exact ⟨R,rp,fun p large cone=>(all p large cone).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_persistent_vertical_central_plane_on_an_original_two_axis_surface_forces_both_actual_double_poles_and_a_compact_model
