import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal

/-- Postcomposition by a continuous expression at an admissible compact
set of jets preserves compact-uniform convergence along any filter. -/
theorem compact_uniform_convergence_smooth_expression
    {ι X V W:Type*} [TopologicalSpace X] [PseudoMetricSpace V] [LocallyCompactSpace V]
    [PseudoMetricSpace W] (l:Filter ι) {K:Set X} (kc:IsCompact K)
    {u:ι→X→V} {v:X→V} (conv:TendstoUniformlyOn u v l K) (cv:ContinuousOn v K)
    {O:Set V} (op:IsOpen O) (inside:MapsTo v K O) (f:V→W) (cf:ContinuousOn f O) :
    TendstoUniformlyOn (fun j=>f ∘ u j) (f ∘ v) l K := by
  let C:=v '' K
  have cc:IsCompact C:=kc.image_of_continuousOn cv
  have ci:C⊆O:=by rintro _ ⟨x,hx,rfl⟩;exact inside hx
  obtain ⟨δ,dp,inc⟩:=cc.exists_cthickening_subset_open op ci
  obtain ⟨a,ap,ac⟩:=cc.exists_isCompact_cthickening
  let t:=min δ a
  have tp:0<t:=lt_min dp ap
  let D:=cthickening t C
  have dd:IsCompact D:=ac.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right ..) C)
  have so:D⊆O:=(cthickening_mono (min_le_left ..) C).trans inc
  have uc:=dd.uniformContinuousOn_of_continuous (cf.mono so)
  rw [Metric.tendstoUniformlyOn_iff] at conv ⊢
  intro ε ep
  obtain ⟨r,rp,bound⟩:=Metric.uniformContinuousOn_iff.mp uc ε ep
  filter_upwards [conv t tp,conv r rp] with j inTube close x hx
  have hit:v x∈C:=mem_image_of_mem _ hx
  have inD:v x∈D:=closedBall_subset_cthickening hit t (mem_closedBall_self tp.le)
  have atD:u j x∈D:=closedBall_subset_cthickening hit t (mem_closedBall.mpr (by rw [dist_comm];exact (inTube x hx).le))
  exact bound _ inD _ atD (close x hx)

/-- An arbitrary ultrafilter need not be countably generated. A uniform
bound on a fixed finite-measure test support suffices for integral
convergence directly, using the measure times the supremum error. -/
theorem test_set_integrals_tendsto_of_uniform_convergence
    {ι X:Type*} [MeasurableSpace X] {μ:Measure X} {S:Set X} (finite:μ S<⊤)
    (l:Filter ι) {f:ι→X→ℝ} {g:X→ℝ} (int:IntegrableOn g S μ)
    (each:∀ᶠ j in l,IntegrableOn (f j) S μ) (conv:TendstoUniformlyOn f g l S) :
    Tendsto (fun j=>∫ x in S,f j x ∂μ) l (𝓝 (∫ x in S,g x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  let M:=μ.real S
  have m0:0≤M:=measureReal_nonneg
  let δ:=ε/(M+1)
  have dp:0<δ:=div_pos ep (by linarith)
  filter_upwards [each,Metric.tendstoUniformlyOn_iff.mp conv δ dp] with j ok close
  rw [Real.dist_eq,←Real.norm_eq_abs,←integral_sub ok int]
  have est:=norm_setIntegral_le_of_norm_le_const (f:=fun x=>f j x-g x) finite (fun x hx=>by
    rw [←dist_eq_norm,dist_comm];exact (close x hx).le)
  apply est.trans_lt
  change δ*M<ε
  have eq:δ*(M+1)=ε:=div_mul_cancel₀ _ (by linarith)
  linarith only [dp,eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_uniform_convergence_smooth_expression
#print axioms TwoAxisHelicoid.Paper.test_set_integrals_tendsto_of_uniform_convergence
