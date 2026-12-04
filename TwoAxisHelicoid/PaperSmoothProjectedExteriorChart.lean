import TwoAxisHelicoid.PaperSingleProperProjectionEnd
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold DifferentialGeometry
open scoped Topology ContDiff RealInnerProductSpace Manifold
/-- The inverse of the original position's fixed plane projection on the
whole exterior is one smooth surface parametrization. -/
theorem original_transverse_exterior_has_single_smooth_chart
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {n:E3} (un:‖n‖=1) {R δ:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    let X:=coordinateToEuclidean ∘ s.position
    let G:=concentrationPlaneProjection un ∘ X
    let U:={p:s.carrier|max R 0<‖G p‖}
    ∃Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞,Ψ.target=U ∧ Ψ.source=G '' U ∧ (Ψ.symm:s.carrier→ℂ)=G:=by
  intro X G U
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let P:=concentrationPlaneProjection un
  let C:=1+1/δ
  let gp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G:=P.contDiff.contMDiff.comp s.physical_position_smooth_immersion.1
  have op:IsOpen U:=isOpen_lt continuous_const gp.continuous.norm
  let U':TopologicalSpace.Opens s.carrier:=⟨U,op⟩
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have ld:IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G U':=by
    rintro ⟨q,hq⟩
    change max R 0<‖G q‖ at hq
    let e:=chartAt ℂ q
    have charts:=scaled_original_surface_smooth_normal_chart s orth (show (0:ℝ)<1 from zero_lt_one) q
    simp only [one_smul] at charts
    let D:=fderiv ℝ (X ∘ e.symm) (e q)
    let T:=P.comp D
    have d:HasFDerivAt (G ∘ e.symm) T (e q):=P.hasFDerivAt.comp _ (charts.1.differentiableAt (by simp)).hasFDerivAt
    have speed(v:ℂ):‖D v‖≤C*‖T v‖:=uniform_transverse_tangent_projection_bound un (unit q) dp
      (angle q ((lt_of_le_of_lt (le_max_left R 0) hq).trans_le ((concentrationPlaneProjection_properties un).2.2.1 (X q)))) _ (charts.2.2 v)
    have inj:Injective T:=by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro v hv
      have zero:T v=0:=hv
      have h:=speed v
      rw [zero,norm_zero,mul_zero] at h
      exact charts.2.1 ((norm_le_zero_iff.mp h).trans D.map_zero.symm)
    let L:ℂ≃L[ℝ]ℂ:=(T.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
    apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv op hq gp.contMDiffOn
    have hd:=gp.mdifferentiable (by simp) q
    rw [hd.mfderiv]
    simp only [writtenInExtChartAt,mfld_simps,fderivWithin_univ]
    exact ⟨L,d.fderiv.symm⟩
  have inj:InjOn G U':=original_uniformly_transverse_projection_outside_disk_injective s normal un dp angle
  let b:OpenPartialHomeomorph s.carrier ℂ:=OpenPartialHomeomorph.ofContinuousOpenRestrict inj.toPartialEquiv ld.contMDiffOn.continuousOn
    (isLocalDiffeomorph_restrict_open U' ld).isOpenMap op
  have smooth:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ b.symm b.target:=by
    intro y hy
    have hx:b.symm y∈U':=b.map_target hy
    obtain ⟨Φ,hxΦ,same⟩:=ld ⟨b.symm y,hx⟩
    have endpoint:Φ (b.symm y)=y:=(same hxΦ).symm.trans (b.right_inv hy)
    have hyΦ:y∈Φ.target:=endpoint ▸ Φ.map_source hxΦ
    have germ:(b.symm:ℂ→s.carrier)=ᶠ[𝓝 y] Φ.symm:=by
      filter_upwards [b.open_target.mem_nhds hy,(b.symm.continuousAt hy).preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)] with z hz hΦ
      exact (Φ.left_inv hΦ).symm.trans (congrArg Φ.symm ((same hΦ).symm.trans (b.right_inv hz)))
    exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyΦ)).congr_of_eventuallyEq germ).contMDiffWithinAt
  let Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞:=
    ⟨b.symm.toPartialEquiv,b.open_target,b.open_source,smooth,gp.contMDiffOn⟩
  exact ⟨Ψ,rfl,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_transverse_exterior_has_single_smooth_chart

