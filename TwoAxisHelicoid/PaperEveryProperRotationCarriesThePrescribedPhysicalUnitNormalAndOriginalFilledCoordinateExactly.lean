import TwoAxisHelicoid.PaperOriginalHolomorphicEndChartsAndPhysicalHeightsTransportThroughEveryOrthogonalCoordinateChange
import TwoAxisHelicoid.PaperMeromorphicDirections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Proper rotations carry the prescribed geometric unit normal itself through
a genuine holomorphic identification, including the caller's material chart. -/
theorem a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (R:E3≃ₗᵢ[ℝ]E3) (proper:paperRotationDeterminant R=1) :
    letI := S
    ∀ (E:PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let P:=R '' M
    let N':=fun y:E3=>R (N (R.symm y))
    IsEmbeddedMinimalPuncturedTorus P ∧ IsGeometricUnitNormalField P N' ∧
      ∃ T:ChartedSpace ℂ P, IsComplexStructureOf P N' T ∧
      letI:=T
      ∃ D:PuncturedComplexEnd P,D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω P ∧
        ∀ z:ℂ,(D.coord.symm z:E3)=R (E.coord.symm z:E3) := by
  let _:=S
  let _:=hS.1
  intro E he P N'
  have hp: IsEmbeddedMinimalPuncturedTorus P:=(any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization raw normal hS R E he).1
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
  let G:=hol.diffeomorphOfBijective j.symm.bijective
  have hj:ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω j:=by
    have same:(⇑j:M→P)=G.symm:=by
      funext x
      apply j.symm.injective
      exact (j.symm_apply_apply x).trans (G.apply_symm_apply _).symm
    rw [same];exact G.symm.contMDiff
  let D:=E.pullbackHomeomorph j.symm
  refine ⟨hp,geometricUnitNormal_of_induced hp induced cont one,T,induced,D,?_,fun _=>rfl⟩
  apply D.coord.mem_maximalAtlas_of_contMDiffOn
  · intro p h
    exact ((contMDiffAt_of_mem_maximalAtlas he h).comp p (hol.contMDiff p)).contMDiffWithinAt
  · intro z h
    exact ((hj (E.coord.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas he h)).contMDiffWithinAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly
