import TwoAxisHelicoid.PaperSpinEmbeddedArcLift

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spinSurfaceArc_ambient_parameter {p:ℝ→Y} {t:ℝ} (H:SmoothRegularSurfaceGerm p t) :
    ∃ F:Y→ℝ,ContMDiffAt Rp 𝓘(ℝ) ∞ F (p t) ∧ F ∘ p =ᶠ[𝓝 t] id := by
  let c:=chartAt ℂ (p t)
  let f:=c ∘ p
  have src:p t∈c.source:=mem_chart_source ℂ _
  have sf:ContDiffAt ℝ ∞ f t:=((smoothSurfaceChart_at _ src).comp t H.smooth).contDiffAt
  have nz:deriv f t≠0:=H.regular
  let v:=deriv f t
  obtain ⟨L,lv⟩:∃ L:ℂ→L[ℝ]ℝ,L v≠0:=by
    by_cases re:v.re=0
    · exact ⟨Complex.imCLM,fun im=>nz (Complex.ext re im)⟩
    · exact ⟨Complex.reCLM,re⟩
  let u:=L ∘ f
  have su:ContDiffAt ℝ ∞ u t:=L.contDiff.contDiffAt.comp t sf
  have du:HasDerivAt u (L v) t:=L.hasFDerivAt.comp_hasDerivAt t (sf.differentiableAt (by simp)).hasDerivAt
  let A:=du.hasFDerivAt_equiv lv
  let e:=su.toOpenPartialHomeomorph u A (by simp)
  have es:t∈e.source:=su.mem_toOpenPartialHomeomorph_source A (by simp)
  have si:ContDiffAt ℝ ∞ e.symm (u t):=su.to_localInverse A (by simp)
  let F:=e.symm ∘ L ∘ c
  have ss:ContMDiffAt Rp 𝓘(ℝ) ∞ F (p t):=si.contMDiffAt.comp (p t) (L.contDiff.contMDiff.contMDiffAt.comp (p t) (smoothSurfaceChart_at _ src))
  refine ⟨F,ss,?_⟩
  filter_upwards [e.open_source.mem_nhds es] with y hy
  exact e.left_inv hy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSurfaceArc_ambient_parameter
