import TwoAxisHelicoid.OrientedMinimalHarmonicAtlas
import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.SurfaceParameterChartLift
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section

/-- The chart normal of an actual harmonic atlas is orthogonal to the
physical derivative in every genuine, possibly unrelated, real parameter. -/
theorem harmonic_atlas_normal_orthogonal_all_real_parameters {M E:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [NormedAddCommGroup E] [NormedSpace ℝ E] {X N:M→Fin 3→ℝ} (emb:IsEmbedding X)
    (charts:∀ e∈atlas ℂ M,HarmonicImmersionChart X e)
    (normal:∀ e∈atlas ℂ M,∀ z∈e.target,N (e.symm z)=harmonicChartNormal (X ∘ e.symm) z)
    (p:E→M) (u:E) (xd:DifferentiableAt ℝ (X ∘ p) u) (v:E):
    fderiv ℝ (X ∘ p) u v ⬝ᵥ N (p u)=0:=by
  let e:=chartAt ℂ (p u)
  let z:=e (p u)
  let F:=X ∘ e.symm
  have us:p u∈e.source:=mem_chart_source ℂ _
  have zt:z∈e.target:=e.map_source us
  have reg:RegularImmersionChart X e:=by
    intro w wz
    have d:=charts e (chart_mem_atlas ℂ (p u)) w wz
    exact ⟨(analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (d.1 j))).contDiffAt.of_le le_top,d.2.2⟩
  obtain ⟨D,_,df⟩:=embedded_surface_parameter_chart_derivative emb reg us xd.hasFDerivAt
  have eq:N (p u)=harmonicChartNormal F z:=(e.left_inv us) ▸ normal e (chart_mem_atlas ℂ (p u)) z zt
  have hd:=charts e (chart_mem_atlas ℂ (p u)) z zt
  have an:AnalyticAt ℝ F z:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (hd.1 j))
  have nor:=harmonicChartNormal_data an hd.2.1 hd.2.2
  obtain ⟨_,_,_,_,_,_,na,nb⟩:=nor
  rw [←df,eq]
  change fderiv ℝ F z (D v) ⬝ᵥ harmonicChartNormal F z=0
  rw [dotProduct_comm,real_linear_complex_expansion (fderiv ℝ F z) (D v),dotProduct_add,
    dotProduct_smul,dotProduct_smul]
  change (D v).re • (harmonicChartNormal F z ⬝ᵥ planePartial 1 F z)+(D v).im • (harmonicChartNormal F z ⬝ᵥ planePartial I F z)=0
  rw [na,nb,smul_zero,smul_zero,zero_add]
end
end TwoAxisHelicoid.Paper
