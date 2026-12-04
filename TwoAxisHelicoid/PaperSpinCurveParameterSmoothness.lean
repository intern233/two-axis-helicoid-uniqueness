import TwoAxisHelicoid.PaperSpinSaddleTangentCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology ContDiff Manifold
theorem spin_parameter_smooth_of_regular_image {f g:ℝ→ℂ} {k:ℝ→ℝ} {t:ℝ}
    (ck:ContinuousAt k t) (sf:ContDiffAt ℝ ∞ f (k t)) (sg:ContDiffAt ℝ ∞ g t)
    (reg:deriv f (k t)≠0) (image:f ∘ k =ᶠ[𝓝 t] g) : ContDiffAt ℝ ∞ k t := by
  let d:=deriv f (k t)
  have dd:d≠0:=reg
  obtain ⟨L,pos⟩ : ∃ L:ℂ→L[ℝ]ℝ,L d≠0 := by
    by_cases re:d.re=0
    · exact ⟨Complex.imCLM,fun im=>dd (Complex.ext re im)⟩
    · exact ⟨Complex.reCLM,re⟩
  let u:=L ∘ f
  have su:ContDiffAt ℝ ∞ u (k t) := L.contDiff.contDiffAt.comp (k t) sf
  have df:HasDerivAt u (L d) (k t) := L.hasFDerivAt.comp_hasDerivAt _ (sf.differentiableAt (by simp)).hasDerivAt
  let A:=df.hasFDerivAt_equiv pos
  let j:=su.toOpenPartialHomeomorph u A (by simp)
  have src:k t∈j.source := su.mem_toOpenPartialHomeomorph_source A (by simp)
  have inv:ContDiffAt ℝ ∞ j.symm (u (k t)) := su.to_localInverse A (by simp)
  have point:u (k t)=L (g t) := congrArg L image.self_of_nhds
  rw [point] at inv
  have trace: k =ᶠ[𝓝 t] j.symm ∘ (L ∘ g) := by
    filter_upwards [ck (j.open_source.mem_nhds src),image] with x xj hx
    exact (j.left_inv xj).symm.trans (congrArg j.symm (congrArg L hx))
  exact (inv.comp t (L.contDiff.contDiffAt.comp t sg)).congr_of_eventuallyEq trace

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem spin_reparametrization_lift_smooth (u v:SpinEmbeddedCircle Y) {k:ℝ→ℝ}
    (ck:Continuous k) (image:∀t,u.curve.map (k t:OrientationCircle)=v.curve.map (t:OrientationCircle)) :
    ContDiff ℝ ∞ k ∧ ∀t,deriv k t≠0 := by
  have many (t:ℝ):ContDiffAt ℝ ∞ k t ∧ deriv k t≠0 := by
    let a:=u.curve.map (k t:OrientationCircle)
    let c:=chartAt ℂ a
    let f:=c ∘ circleRealParameter u.curve.map
    let g:=c ∘ circleRealParameter v.curve.map
    have src:a∈c.source:=mem_chart_source ℂ a
    have sf:ContDiffAt ℝ ∞ f (k t) := ((smoothSurfaceChart_at a src).comp (k t) (u.smooth _)).contDiffAt
    have gh:v.curve.map (t:OrientationCircle)=a := (image t).symm
    have sg:ContDiffAt ℝ ∞ g t := ((smoothSurfaceChart_at a (gh.symm ▸ src)).comp t (v.smooth _)).contDiffAt
    have eqf:f ∘ k=g := funext (fun x=>congrArg c (image x))
    have sk:=spin_parameter_smooth_of_regular_image ck.continuousAt sf sg (u.curve.regular (k t)) (Filter.EventuallyEq.of_eq eqf)
    refine ⟨sk,?_⟩
    intro zero
    have dz:=((sf.differentiableAt (by simp)).hasDerivAt.scomp t (sk.differentiableAt (by simp)).hasDerivAt).deriv
    rw [eqf,zero,zero_smul] at dz
    apply v.curve.regular t
    change deriv (chartAt ℂ (v.curve.map (t:OrientationCircle)) ∘ circleRealParameter v.curve.map) t=0
    rw [gh]
    exact dz
  exact ⟨contDiff_iff_contDiffAt.mpr (fun t=>(many t).1),fun t=>(many t).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_reparametrization_lift_smooth
