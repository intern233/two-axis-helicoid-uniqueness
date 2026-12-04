import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperPointwiseSublinearAnnularProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff
/-- In a nonfillable prescribed structure, every actual holomorphic
end scalar has a sublinear sequence at every individual ideal point.
Over each fixed open arc its values are even bounded on a cofinal set. -/
theorem raw_no_fill_local_sublinear_holomorphic_scalars {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∀W:M→ℂ,(∀ᶠ p in cocompact M,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω W p) →∀u:ℂ,‖u‖=r→
        (∀V∈𝓝 u,∃B:ℝ,∀H:ℝ,∃p∈d.source,d p∈V ∧ ‖W p‖≤B ∧ H<‖p.val‖) ∧
        ∃q:ℕ→M,∃v:E3,‖v‖=1 ∧ (∀i,q i∈d.source) ∧ Tendsto (d ∘ q) atTop (𝓝 u) ∧
          Tendsto (fun i=>‖(q i).val‖) atTop atTop ∧ Tendsto (fun i=>‖W (q i)‖/‖(q i).val‖) atTop (𝓝 0) ∧
          Tendsto (fun i=>‖(q i).val‖⁻¹ • (q i).val) atTop (𝓝 v) := by
  let _:=S
  let _:=hS.1
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar hM hS no
  refine ⟨d,r,R,rp,rr,atlas,core,target,atR,?_⟩
  intro W hw u hu
  obtain ⟨K,ck,out⟩:=mem_cocompact.mp hw
  obtain ⟨t,rt,off⟩:=cofinal K ck
  let T:=min R t
  have rT:r<T:=lt_min rr rt
  let X:=fun z:ℂ=>(d.symm z).val
  have dom (z:ℂ) (rz:r<‖z‖) (zt:‖z‖<T):z∈d.target:=by rw [target];exact ⟨rz,(lt_min_iff.mp zt).1⟩
  have hol (z:ℂ) (rz:r<‖z‖) (zt:‖z‖<T):DifferentiableAt ℂ (W ∘ d.symm) z:=
    (contMDiffAt_iff_contDiffAt.mp ((out (off z rz (lt_min_iff.mp zt).2)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (dom z rz zt)))).differentiableAt (by simp)
  have cm:IsClosed M:=by
    obtain ⟨s,hs⟩:=hM
    rw [←hs]
    exact (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have esc (B:ℝ):∃h:ℝ,r<h ∧ ∀z:ℂ,r<‖z‖→‖z‖<h→B<‖X z‖:=by
    obtain ⟨h,rh,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
      (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    exact ⟨h,rh,fun z rz zh=>lt_of_not_ge (fun le=>far z rz zh (mem_closedBall_zero_iff.mpr le))⟩
  constructor
  · intro V nv
    obtain ⟨B,bd⟩:=bounded_holomorphic_samples_on_every_annular_arc rp rT hol hu nv
    refine ⟨B,?_⟩
    intro H
    obtain ⟨h,rh,far⟩:=esc H
    obtain ⟨z,v,lo,hi,hb⟩:=bd (min h T) (lt_min rh rT)
    have zt:=dom z lo (lt_min_iff.mp hi).2
    exact ⟨d.symm z,d.map_target zt,(d.right_inv zt).symm ▸ v,hb,far z lo (lt_min_iff.mp hi).1⟩
  · obtain ⟨z,v,unit,within,arrive,escape,fraction,direction⟩:=
      finite_modulus_pointwise_sublinear_scalar rp rT X esc (W ∘ d.symm) hol hu
    have inside (i:ℕ):z i∈d.target:=dom _ (within i).1 (within i).2
    exact ⟨d.symm ∘ z,v,unit,fun i=>d.map_target (inside i),
      arrive.congr (fun i=>(d.right_inv (inside i)).symm),escape,fraction,direction⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_local_sublinear_holomorphic_scalars

