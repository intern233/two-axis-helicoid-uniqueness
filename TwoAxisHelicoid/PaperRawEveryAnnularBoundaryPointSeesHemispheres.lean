import TwoAxisHelicoid.PaperLocalAnnularPhysicalDirections
import TwoAxisHelicoid.PaperCoercivePrimitiveFillsOriginalAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- A failure of the original one-point conformal filling gives a true
positive-radius round collar. At EVERY ideal circle point and for EVERY
spatial normal, an actual original divergent sequence approaches that
circle point and has a limiting unit direction on the nonpositive side. -/
theorem raw_no_fill_every_boundary_point_sees_both_hemispheres {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∀u:ℂ,‖u‖=r→∀n:E3,∃q:ℕ→M,∃v:E3,‖v‖=1 ∧ inner ℝ v n≤0 ∧
        (∀i,q i∈d.source) ∧ Tendsto (d ∘ q) atTop (𝓝 u) ∧
        Tendsto (fun i=>‖(q i).val‖) atTop atTop ∧
        Tendsto (fun i=>‖(q i).val‖⁻¹ • (q i).val) atTop (𝓝 v) := by
  let _:=S
  let _:=hS.1
  obtain ⟨s,hs⟩:=hM
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cm:IsClosed M:=hs ▸ ei.isClosed_range
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨d,r,R,rn,rr,atlas,core,target,atR,cofinal⟩:=
    paper_punctured_torus_round_end_chart s.modelTorus (j.symm.trans s.topologicalType)
  let top:=j.symm.trans s.topologicalType
  let _:=periodTorus_compactSpace s.modelTorus
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have rp:0<r:=rn.lt_of_ne (by
    intro eq
    subst r
    obtain ⟨E,hE⟩:=paper_zero_radius_round_collar_iff_conformal_puncture.mp ⟨d,R,rr,atlas,core,target,atR⟩
    exact no ⟨compactifiedEndAtlas E,compactifiedEndAtlas_isManifold E hE,compactifiedEnd_inclusion_contMDiff E⟩)
  refine ⟨d,r,R,rp,rr,atlas,core,target,atR,?_⟩
  intro u hu n
  obtain ⟨K,ck,W,realPart,forms⟩:=actual_end_primitives_for_prescribed_induced_structure ⟨s,hs⟩ normal hS
  obtain ⟨t,rt,off⟩:=cofinal K ck
  let T:=min R t
  have rT:r<T:=lt_min rr rt
  let X:=fun z:ℂ=>(d.symm z).val
  let H:=fun p:M=>∑k,(n k:ℂ)*W k p
  have hp (z:ℂ) : (H (d.symm z)).re=inner ℝ (X z) n:=by
    simp only [H,X,PiLp.inner_apply,Real.inner_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realPart]
    exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
  have dom (z:ℂ) (rz:r<‖z‖) (zt:‖z‖<T):z∈d.target:=by rw [target];exact ⟨rz,(lt_min_iff.mp zt).1⟩
  have hol (z:ℂ) (rz:r<‖z‖) (zt:‖z‖<T):DifferentiableAt ℂ (H ∘ d.symm) z:=by
    have g:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω H (d.symm z):=
      contMDiffAt_finsetSum (fun k _=>contMDiffAt_const.mul (forms k _ (off z rz (lt_min_iff.mp zt).2)).1)
    exact (contMDiffAt_iff_contDiffAt.mp (g.comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas (dom z rz zt)))).differentiableAt (by simp)
  have esc (B:ℝ):∃h:ℝ,r<h ∧ ∀z:ℂ,r<‖z‖→‖z‖<h→B<‖X z‖:=by
    obtain ⟨h,rh,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B) (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    exact ⟨h,rh,fun z rz zh=>lt_of_not_ge (fun le=>far z rz zh (mem_closedBall_zero_iff.mpr le))⟩
  obtain ⟨z,v,unit,side,within,arrive,escape,direction⟩:=
    finite_modulus_every_point_has_both_physical_sides rp rT X esc n (H ∘ d.symm) hp hol hu
  have inside (i:ℕ):z i∈d.target:=dom _ (within i).1 (within i).2
  exact ⟨d.symm ∘ z,v,unit,side,fun i=>d.map_target (inside i),
    arrive.congr (fun i=>(d.right_inv (inside i)).symm),escape,direction⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_every_boundary_point_sees_both_hemispheres

