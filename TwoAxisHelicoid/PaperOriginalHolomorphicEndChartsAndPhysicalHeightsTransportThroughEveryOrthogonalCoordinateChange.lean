import TwoAxisHelicoid.PaperTheInducedComplexAtlasIsTransportedByTheActualRigidSpatialIsometry
import TwoAxisHelicoid.UnmarkedAnalyticAnnularCollar
import TwoAxisHelicoid.PaperProperRotation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Rotate an original surface and carry along the particular puncture
coordinate supplied by the caller. Heights in these two coordinates are
compared on the same punctured disk. -/
theorem any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(R:E3≃ₗᵢ[ℝ]E3):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let P:=R '' M
    IsEmbeddedMinimalPuncturedTorus P ∧ ∃(N':E3→E3)(T:ChartedSpace ℂ P),IsGeometricUnitNormalField P N' ∧ IsComplexStructureOf P N' T ∧
    letI:=T
    ∃D:PuncturedComplexEnd P,D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P ∧
    ∀z:ℂ,(D.coord.symm z:E3)=R (E.coord.symm z:M):=by
  let _:=S
  let _:=hS.1
  intro E he P
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  have eq(v:E3):F.isometry v=R v:=by
    change coordinateToEuclidean (0 + paperRotationCoordinates R (WithLp.ofLp v))=R v
    rw [zero_add];rfl
  obtain ⟨s,hs⟩:=hm
  have im:(s.transport F).image=P:=by
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨coordinateToEuclidean (s.position p),hs ▸ ⟨p,rfl⟩,(eq _).symm⟩
    · rintro ⟨w,inM,rfl⟩
      obtain ⟨p,rfl⟩:=hs.symm ▸ inM
      exact ⟨p,eq _⟩
  have hp:IsEmbeddedMinimalPuncturedTorus P:=⟨s.transport F,im⟩
  let j:M≃ₜP:=R.toHomeomorph.image M
  have spatial(x:M):(j x:E3)=F.isometry x:=(eq x).symm
  obtain ⟨N',T,n',t',hol⟩:=an_actual_rigid_identification_of_two_embedded_images_transports_the_specified_induced_atlas hp F j spatial normal hS
  let _:=T
  let _:=t'.1
  let G:=hol.diffeomorphOfBijective j.symm.bijective
  have hj:ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω j:=by
    have same:(⇑j:M→P)=G.symm:=by
      funext x
      apply j.symm.injective
      exact (j.symm_apply_apply x).trans (G.apply_symm_apply _).symm
    rw [same];exact G.symm.contMDiff
  let D:=E.pullbackHomeomorph j.symm
  refine ⟨hp,N',T,n',t',D,?_,fun _=>rfl⟩
  apply D.coord.mem_maximalAtlas_of_contMDiffOn
  · intro p h
    exact ((contMDiffAt_of_mem_maximalAtlas he h).comp p (hol.contMDiff p)).contMDiffWithinAt
  · intro z h
    exact ((hj (E.coord.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he h)).contMDiffWithinAt
/-- A coordinate permutation puts any specified Cartesian component in
the physical height slot, preserving actual distances and scales. -/
theorem every_real_cartesian_coordinate_is_exactly_vertical_after_a_linear_isometry (k:Fin 3):
    ∃R:E3≃ₗᵢ[ℝ]E3,∀v:E3,(R v) 2=v k:=by
  let e:=Equiv.swap k (2:Fin 3)
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e,?_⟩
  intro v
  change v (e.symm 2)=v k
  simp [e]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization
#print axioms TwoAxisHelicoid.Paper.every_real_cartesian_coordinate_is_exactly_vertical_after_a_linear_isometry
