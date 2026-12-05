import TwoAxisHelicoid.PaperOriginalHolomorphicEndChartsAndPhysicalHeightsTransportThroughEveryOrthogonalCoordinateChange
import TwoAxisHelicoid.PaperMeromorphicDirections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Transport the original chosen orientation and atlas through any proper
rotation before any conformal assertion about the end. -/
theorem a_proper_rotation_transports_an_unmarked_original_induced_atlas_and_normal_without_any_end_hypothesis
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (R:E3≃ₗᵢ[ℝ]E3) (proper:paperRotationDeterminant R=1) :
    let P:=R '' M
    let N':=fun y:E3=>R (N (R.symm y))
    IsEmbeddedMinimalPuncturedTorus P ∧ IsGeometricUnitNormalField P N' ∧
      ∃ T:ChartedSpace ℂ P, IsComplexStructureOf P N' T ∧
      let j:M≃ₜP:=R.toHomeomorph.image M
      letI:=S
      letI:=T
      IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω j.symm := by
  let _:=S
  let _:=hS.1
  intro P N'
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  have eq(v:E3):F.isometry v=R v:=by
    change coordinateToEuclidean (0 + paperRotationCoordinates R (WithLp.ofLp v))=R v
    rw [zero_add];rfl
  obtain ⟨s,hs⟩:=raw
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
  let T:=holomorphicCoverAtlas j.symm.isOpenEmbedding.isLocalHomeomorph
  let _:=T
  have induced:IsComplexStructureOf P N' T:=by
    refine ⟨holomorphicCoverAtlas_isManifold _,?_⟩
    rintro _ ⟨d,c,hd,hc,rfl⟩ w hw
    let e:=d.trans c
    have iden {z:ℂ} (hz:z∈e.target):(e.symm z:E3)=R (c.symm z:M):=by
      have eq:j.symm (e.symm z)=c.symm z:=by
        change j.symm (d.symm (c.symm z))=c.symm z
        rw [congrFun hd _,d.right_inv hz.2]
      change (e.symm z:E3)=(j (c.symm z):E3)
      rw [←eq,j.apply_symm_apply]
    obtain ⟨D,dif,nz,ort,len,a,ap,pos⟩:=hS.2 c hc w hw.1
    let Q:=R.toContinuousLinearEquiv.toContinuousLinearMap.comp D
    have hQ:HasFDerivAt (fun z=>(e.symm z:E3)) Q w:=by
      apply (R.toContinuousLinearEquiv.hasFDerivAt.comp w dif).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hw] with z hz
      exact iden hz
    refine ⟨Q,hQ,fun e=>nz (R.injective (e.trans (map_zero R).symm)),(R.inner_map_map _ _).trans ort,?_,a,ap,?_⟩
    · change ‖R _‖=‖R _‖
      rwa [R.norm_map,R.norm_map]
    · change cross3 (R (D 1)) (R (D I))=a • R (N (R.symm (e.symm w:E3)))
      rw [paperProperRotation_cross R proper,pos,map_smul,iden hw,R.symm_apply_apply]
  let _:=induced.1
  have maps:MapsTo R.symm P M:=by rintro _ ⟨x,h,rfl⟩;simpa only [R.symm_apply_apply] using h
  have cont:ContinuousOn N' P:=R.continuous.comp_continuousOn (normal.continuous.comp R.symm.continuous.continuousOn maps)
  have one:∀ y∈P, ‖N' y‖=1:=fun y hy=>(R.norm_map _).trans (normal.unit _ (maps hy))
  have hol:IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω j.symm:=holomorphicCoverAtlas_localDiffeomorph _
  exact ⟨hp,geometricUnitNormal_of_induced hp induced cont one,T,induced,hol⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_rotation_transports_an_unmarked_original_induced_atlas_and_normal_without_any_end_hypothesis
