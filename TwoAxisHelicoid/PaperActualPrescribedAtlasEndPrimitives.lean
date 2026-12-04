import TwoAxisHelicoid.PaperOriginalRawEndComplexCoordinates
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff

/-- All three single-valued end primitives for the complex structure
actually specified in 2.9(1), and for either choice of the geometric normal. -/
theorem actual_end_primitives_for_prescribed_induced_structure {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) :
    letI:=S
    ∃K:Set M,IsCompact K ∧ ∃W:Fin 3→M→ℂ,(∀k p,(W k p).re=(p.val k)) ∧
      ∀k,∀p∉K,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (W k) p ∧
        HasDerivAt (W k ∘ (chartAt ℂ p).symm)
          (immersionComplexCoefficient ((fun x:M=>WithLp.ofLp (x:E3)) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) k)
          (chartAt ℂ p p) := by
  classical
  let _:=S
  let _:=hS.1
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position) := surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let m:=j.symm.trans s.topologicalType
  let X:M→Fin 3→ℝ:=fun x=>WithLp.ofLp (x:E3)
  let K:=m ⁻¹' puncturedGeneratorCore s.modelTorus
  have ck:IsCompact K:=m.isProperMap.isCompact_preimage (puncturedGeneratorCore_isCompact _)
  have charts:∀d∈atlas ℂ M,HarmonicImmersionChart X d := by
    intro d hd z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit d hd
    exact ⟨fun k=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj k),(harm z hz).2,(reg z hz).2⟩
  have each (k:Fin 3) : ∃W:M→ℂ,(∀x,(W x).re=X x k) ∧
      ∀p∉K, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω W p ∧ HasDerivAt (W ∘ (chartAt ℂ p).symm)
          (immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) k) (chartAt ℂ p p) := by
    obtain ⟨A,compat,coeff⟩:=actual_harmonic_immersion_coordinate_disks X charts k
    obtain ⟨F,loc⟩:=actual_punctured_torus_end_global_primitive m (primitivePeriodSystemOfDisks A compat)
    let W:=fun x=> (X x k:ℂ)+I*((F x).im:ℂ)
    refine ⟨W,fun _=>by simp [W],?_⟩
    intro p hp
    let e:=chartAt ℂ p
    have pe:p∈e.source:=mem_chart_source ℂ p
    have unit (z:ℂ) (member:z∈ball (e p) (A.radius p)) (outside:e.symm z∉K) :
        HasDerivAt (W ∘ e.symm) (immersionComplexCoefficient (X ∘ e.symm) z k) z := by
      have zt:=A.ball_target p member
      have ez:e (e.symm z)=z:=e.right_inv zt
      have inside:e.symm z∈A.primitives.domain p:=⟨e.map_target zt,by change e (e.symm z)∈ball _ _;rwa [ez]⟩
      let C:=F (e.symm z)-A.localIntegral p z
      have ge:(F ∘ e.symm)=ᶠ[𝓝 z] fun w=>A.localIntegral p w+C:=by
        filter_upwards [(e.symm.continuousAt zt).eventually (loc p (e.symm z) outside inside),e.open_target.mem_nhds zt] with w hw wt
        change F (e.symm w)-A.localIntegral p (e (e.symm w))=F (e.symm z)-A.localIntegral p (e (e.symm z)) at hw
        rw [e.right_inv wt,ez] at hw
        change F (e.symm w)=A.localIntegral p w+(F (e.symm z)-A.localIntegral p z)
        linear_combination hw
      have dg:=((A.localIntegral_hasDerivAt p member).add_const C).congr_of_eventuallyEq ge
      rw [coeff] at dg
      exact physical_real_part_preserves_complex_primitive dg
        (scalarComplexCoefficient_hasFDerivAt (((charts e (chart_mem_atlas ℂ p) z zt).1 k).1.differentiableAt (by norm_num)))
    have back:e.symm (e p)=p:=e.left_inv pe
    refine ⟨?_,unit _ (mem_ball_self (A.radius_pos p)) (by rw [back];exact hp)⟩
    have near : ∀ᶠ z in 𝓝 (e p),e.symm z∉K := by
      change e.symm ⁻¹' Kᶜ∈𝓝 (e p)
      apply (e.symm.continuousAt (e.map_source pe)).preimage_mem_nhds
      rw [back]
      exact ck.isClosed.isOpen_compl.mem_nhds hp
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (near.and (ball_mem_nhds _ (A.radius_pos p)))
    have an:AnalyticAt ℂ (W ∘ e.symm) (e p) := DifferentiableOn.analyticAt
      (fun z hz=>(unit z (sub hz).2 (sub hz).1).differentiableAt.differentiableWithinAt) (isOpen_ball.mem_nhds (mem_ball_self rp))
    have inAtlas:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ p)
    apply ((contMDiffAt_iff_contDiffAt.mpr an.contDiffAt).comp p (contMDiffAt_of_mem_maximalAtlas inAtlas pe)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds pe] with y hy
    exact (congrArg W (e.left_inv hy)).symm
  choose W wr wc using each
  exact ⟨K,ck,W,wr,wc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_end_primitives_for_prescribed_induced_structure

