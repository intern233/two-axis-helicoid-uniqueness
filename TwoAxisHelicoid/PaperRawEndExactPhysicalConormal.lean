import TwoAxisHelicoid.PaperHarmonicNormalArbitraryParameters
import TwoAxisHelicoid.PaperRawGlobalIsometricConjugateEnd
import TwoAxisHelicoid.PaperHarmonicChartCrossAction
import TwoAxisHelicoid.SurfaceParameterChartLift
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section

/-- The full physical flux one-form of the raw original end is exact for
arbitrary real parameters, with one global continuous choice of unit
normal. Its primitive and its normal live on the actual original carrier. -/
theorem PaperSurface.raw_actual_end_exact_conormal_form_with_global_normal (s:PaperSurface) {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]:
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ Y N:s.carrier→Fin 3→ℝ,Continuous N ∧ (∀ p,N p ⬝ᵥ N p=1) ∧
      (∀ (p:E→s.carrier) (u:E),DifferentiableAt ℝ (s.position ∘ p) u→∀ v:E,fderiv ℝ (s.position ∘ p) u v ⬝ᵥ N (p u)=0) ∧
      ∀ (p:E→s.carrier) (u:E),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀ v:E,
          fderiv ℝ (Y ∘ p) u v= -(N (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v):=by
  let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
  obtain ⟨compact,S,cm,N,cont,unit,normal,charts,Y,geom⟩:=s.raw_end_has_oriented_global_isometric_conjugate
  let _:=S
  let _:=cm
  refine ⟨compact,Y,N,cont,unit,harmonic_atlas_normal_orthogonal_all_real_parameters s.closedEmbedding.isEmbedding charts normal,?_⟩
  intro p u off Xd
  let e:=chartAt ℂ (p u)
  let z:=e (p u)
  let X:=s.position ∘ e.symm
  have xu:p u∈e.source:=mem_chart_source ℂ _
  have zt:z∈e.target:=e.map_source xu
  have inv:e.symm z=p u:=e.left_inv xu
  have reg:RegularImmersionChart s.position e:=by
    intro w wz
    have d:=charts e (chart_mem_atlas ℂ (p u)) w wz
    exact ⟨(analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (d.1 j))).contDiffAt.of_le le_top,d.2.2⟩
  obtain ⟨r,rp,_,data⟩:=geom (p u)
  have ofz:e.symm z∉K:=by rw [inv];exact off
  obtain ⟨Yd,_,iso⟩:=data z (mem_ball_self rp) ofz
  obtain ⟨D,cd,df⟩:=embedded_surface_parameter_chart_derivative s.closedEmbedding.isEmbedding reg xu Xd.hasFDerivAt
  have pt:ContinuousAt p u:=s.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr Xd.continuousAt
  have same:Y ∘ p=ᶠ[𝓝 u](Y ∘ e.symm) ∘ (e ∘ p):=by
    filter_upwards [pt.eventually (e.open_source.mem_nhds xu)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  have yy:=(Yd.hasFDerivAt.comp u cd).congr_of_eventuallyEq same
  have n:N (p u)=harmonicChartNormal X z:=inv ▸ normal e (chart_mem_atlas ℂ (p u)) z zt
  have hd:=charts e (chart_mem_atlas ℂ (p u)) z zt
  have an:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (hd.1 j))
  refine ⟨yy.differentiableAt,?_⟩
  intro v
  rw [yy.fderiv,← df,n]
  change fderiv ℝ (Y ∘ e.symm) z (D v)= -(harmonicChartNormal X z ⨯₃ fderiv ℝ X z (D v))
  rw [(iso (D v)).1,harmonic_chart_cross_normal_action an hd.2.1 hd.2.2]
  simp only [neg_mul,map_neg]
  rfl

theorem PaperSurface.raw_actual_end_exact_conormal_form (s:PaperSurface) {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]:
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ Y N:s.carrier→Fin 3→ℝ,Continuous N ∧ (∀ p,N p ⬝ᵥ N p=1) ∧
      ∀ (p:E→s.carrier) (u:E),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀ v:E,
          fderiv ℝ (Y ∘ p) u v= -(N (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v):=by

  obtain ⟨compact,Y,N,cont,unit,_,h⟩:=s.raw_actual_end_exact_conormal_form_with_global_normal (E:=E)
  exact ⟨compact,Y,N,cont,unit,h⟩

end
end TwoAxisHelicoid.Paper
