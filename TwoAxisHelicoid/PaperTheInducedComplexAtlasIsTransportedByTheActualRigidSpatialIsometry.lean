import TwoAxisHelicoid.PaperRigidSpatialFramesTransportTheActualOrientedCrossProductAndMetric
import TwoAxisHelicoid.HolomorphicCoverPullback
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Carry a specified induced conformal atlas through a physical frame.
Orientation reversal of ambient space is included in the transported normal. -/
theorem an_actual_rigid_identification_of_two_embedded_images_transports_the_specified_induced_atlas
    {M P:Set E3}(hp:IsEmbeddedMinimalPuncturedTorus P)(F:HelicoidSpatialFrame)(j:M≃ₜP)
    (spatial:∀x:M,(j x:E3)=F.isometry x){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    ∃(N':E3→E3)(S':ChartedSpace ℂ P),IsGeometricUnitNormalField P N' ∧ IsComplexStructureOf P N' S' ∧
      letI:=S
      letI:=S'
      IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω j.symm:=by
  let _:=S
  let _:=hS.1
  obtain ⟨L,δ,det,aff,metric,ln,cross⟩:=any_paper_rigid_frame_has_a_physical_linear_part_and_the_correct_oriented_cross_product_sign F
  let back:=F.isometry.symm
  have backeq(y:P):back y=(j.symm y:E3):=by
    apply F.isometry.injective
    rw [F.isometry.apply_symm_apply,←spatial,j.apply_symm_apply]
  have maps:MapsTo back P M:=by
    intro y hy
    rw [show back y=(j.symm ⟨y,hy⟩:E3) from backeq ⟨y,hy⟩]
    exact (j.symm ⟨y,hy⟩).property
  let N':E3→E3:=fun y=>δ • L (N (back y))
  let T:=holomorphicCoverAtlas j.symm.isOpenEmbedding.isLocalHomeomorph
  let _:=T
  have induced:IsComplexStructureOf P N' T:=by
    refine ⟨holomorphicCoverAtlas_isManifold _,?_⟩
    rintro _ ⟨d,c,hd,hc,rfl⟩ w hw
    let e:=d.trans c
    have iden {z:ℂ}(hz:z∈e.target):(e.symm z:E3)=F.isometry (c.symm z:M):=by
      have eq:j.symm (e.symm z)=c.symm z:=by
        change j.symm (d.symm (c.symm z))=c.symm z
        rw [congrFun hd _, d.right_inv hz.2]
      rw [←eq,←spatial,j.apply_symm_apply]
    obtain ⟨D,dif,nz,ort,len,a,ap,pos⟩:=hS.2 c hc w hw.1
    let Q:=L.toContinuousLinearMap.comp D
    have hQ:HasFDerivAt (fun z=>(e.symm z:E3)) Q w:=by
      apply ((L.hasFDerivAt.comp w dif).const_add (coordinateToEuclidean F.offset)).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hw] with z hz
      exact (iden hz).trans (aff _)
    refine ⟨Q,hQ,fun e=>nz (L.injective (e.trans (map_zero L).symm)),(metric _ _).trans ort,?_,a,ap,?_⟩
    · change ‖L _‖=‖L _‖
      rwa [ln,ln]
    · change cross3 (L (D 1)) (L (D I))=a • (δ • L (N (back (e.symm w))))
      rw [cross,pos,map_smul,iden hw,F.isometry.symm_apply_apply,smul_comm]
  have cont:ContinuousOn N' P:=(L.continuous.comp_continuousOn (normal.continuous.comp back.continuous.continuousOn maps)).const_smul δ
  have one:∀y∈P,‖N' y‖=1:=by
    intro y hy
    change ‖δ • L (N (back y))‖=1
    rw [norm_smul,Real.norm_eq_abs,det,one_mul,ln,normal.unit _ (maps hy)]
  exact ⟨N',T,geometricUnitNormal_of_induced hp induced cont one,induced,holomorphicCoverAtlas_localDiffeomorph _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_rigid_identification_of_two_embedded_images_transports_the_specified_induced_atlas
