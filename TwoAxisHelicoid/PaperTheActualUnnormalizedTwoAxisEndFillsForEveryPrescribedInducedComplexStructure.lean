import TwoAxisHelicoid.PaperTheInducedComplexAtlasIsTransportedByTheActualRigidSpatialIsometry
import TwoAxisHelicoid.PaperConformalOnePointFillingIsInvariantUnderAnActualBiholomorphicIdentification
import TwoAxisHelicoid.PaperArbitraryOrthogonalLinesGiveAnActualFramedRhombicPunctureWithNoEndHypothesis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- For two complete lines anywhere in the original embedded surface, every
prescribed induced complex structure extends across its actual topological
end. The chart belongs to the maximal atlas of the unrotated surface. -/
theorem the_original_two_orthogonal_lines_give_one_point_filling_and_a_true_puncture_in_every_given_induced_complex_structure
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M)(lines:ContainsOrthogonalLines M)
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) ∧
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=by
  let _:=S
  obtain ⟨s,hs⟩:=hm
  obtain ⟨F,ax,az,_⟩:=the_original_orthogonal_lines_hypothesis_supplies_a_framed_holomorphic_puncture_and_actual_rhombic_marking s (hs.symm ▸ lines)
  let P:=(s.transport F).image
  have xemb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have yemb:IsEmbedding (coordinateToEuclidean ∘ (s.transport F).position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (s.transport F).closedEmbedding.isEmbedding
  let j₀:s.carrier≃ₜM:=xemb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let j₁:s.carrier≃ₜP:=yemb.toHomeomorph
  let j:=j₀.symm.trans j₁
  have phys(x:M):(j x:E3)=F.isometry x:=by
    have p(y:s.carrier):(j₁ y:E3)=F.isometry (j₀ y):=rfl
    exact (p (j₀.symm x)).trans (congrArg (fun t:M=>F.isometry t) (j₀.apply_symm_apply x))
  obtain ⟨N',T,n',t',hol⟩:=an_actual_rigid_identification_of_two_embedded_images_transports_the_specified_induced_atlas
    (show IsEmbeddedMinimalPuncturedTorus P from ⟨s.transport F,rfl⟩) F j phys normal hS
  let _:=T
  have coords(v:Fin 3→ℝ)(mem:coordinateToEuclidean v∈P):v∈range (s.transport F).position:=by
    obtain ⟨q,hq⟩:=mem
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  have filled:=every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure
    (s.transport F) rfl n' t' (fun t=>coords _ (ax ⟨t,rfl⟩)) (fun t=>coords _ (az ⟨t,rfl⟩))
  have back:=a_homeomorphic_holomorphic_local_diffeomorphism_preserves_one_point_fillability j hol filled
  exact ⟨back,a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,hs⟩ hS back⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_two_orthogonal_lines_give_one_point_filling_and_a_true_puncture_in_every_given_induced_complex_structure
