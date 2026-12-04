import TwoAxisHelicoid.ConformalDomainChristoffel
import TwoAxisHelicoid.PaperPhysicalSprayCoordinates
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.FiniteMetric.SmoothSpray
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Naturality.MetricSpray

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Manifold Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped ContDiff Manifold Topology
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : ContinuousDualEquiv ℂ := IsCoercive.continuousDualEquivOfFiniteDimensional

def curvePhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ→E) (t : ℝ) : E × E :=
  (γ t,deriv γ t)

/-- The usual position and velocity of an intrinsic geodesic in an open
plane domain solve the metric spray in the actual plane coordinates. -/
theorem geodesic_phase_open_domain (U : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) U)
    {γ : ℝ → U} {t : ℝ} (eqn : HasGeodesicEquationAt g γ t) :
    let β := fun s : ℝ => (γ s : ℂ)
    let b := pullbackMetricCoefficients g (extChartAt 𝓘(ℝ,ℂ) (γ t)).symm
    HasDerivAt (curvePhase β) (MetricKoszul.metricSpray b (curvePhase β t)) t := by
  let β := fun s : ℝ => (γ s : ℂ)
  let b := pullbackMetricCoefficients g (extChartAt 𝓘(ℝ,ℂ) (γ t)).symm
  obtain ⟨v,a,hv,_,ha,ode⟩ := eqn
  have idc : chartLocalCurve (I:=𝓘(ℝ,ℂ)) γ t = β := funext (fun s => opens_model_extChartAt_apply U _ _)
  rw [idc] at hv ha
  have spr := Bundle.ContMDiffRiemannianMetric.geodesicSpray_eq_geodesicVectorField g (⟨γ t,v⟩ : TangentBundle 𝓘(ℝ,ℂ) U)
  change MetricKoszul.metricSpray b (extChartAt 𝓘(ℝ,ℂ) (γ t) (γ t),v) = (v,-_) at spr
  rw [opens_model_extChartAt_apply U] at spr
  rw [opens_model_extChartAt_apply U] at ode
  have aa := eq_neg_of_add_eq_zero_left ode
  change HasDerivAt (curvePhase β) (MetricKoszul.metricSpray b (β t,deriv β t)) t
  rw [hv.deriv,spr,← aa]
  exact hv.prodMk ha

/-- Composing the position of a curve with a smooth chart commutes as a
germ with lifting to position and velocity. -/
theorem curvePhase_comp_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E→F} {β : ℝ→E} {t : ℝ}
    (sk : ContDiffAt ℝ ∞ k (β t)) (sb : ContDiffAt ℝ ∞ β t) :
    curvePhase (k ∘ β) =ᶠ[𝓝 t] coordinateTangentLift k ∘ curvePhase β := by
  have kd := ((sk.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)).mono
    (fun _ hy => hy.differentiableAt (by simp))
  have bd := ((sb.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)).mono
    (fun _ hy => hy.differentiableAt (by simp))
  filter_upwards [sb.continuousAt.tendsto.eventually kd,bd] with s k' b'
  exact Prod.ext rfl (k'.hasFDerivAt.comp_hasDerivAt s b'.hasDerivAt).deriv

/-- Whenever a chart carries one metric to another, a solution of the
coefficient spray in the first chart yields a solution in the second. -/
theorem curvePhase_metric_transition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ContinuousDualEquiv E] [FiniteDimensional ℝ E]
    {U V : Set E} (uo : IsOpen U) (vo : IsOpen V) {b c : E→E→L[ℝ] E→L[ℝ]ℝ} {k : E→E}
    (cs : ContDiffOn ℝ 1 c V) (sy : ∀ z∈V, ∀ u v, c z u v = c z v u)
    (co : ∀ z∈V, IsCoercive (c z)) (ks : ContDiffOn ℝ ∞ k U)
    (into : MapsTo k U V) (inv : ∀ z∈U,(fderiv ℝ k z).IsInvertible)
    (pull : ∀ z∈U,∀ u v,b z u v=c (k z) (fderiv ℝ k z u) (fderiv ℝ k z v))
    {β : ℝ→E} {t : ℝ} (m : β t∈U) (smooth : ContDiffAt ℝ ∞ β t)
    (eqn : HasDerivAt (curvePhase β) (MetricKoszul.metricSpray b (curvePhase β t)) t) :
    HasDerivAt (curvePhase (k ∘ β)) (MetricKoszul.metricSpray c (curvePhase (k ∘ β) t)) t := by
  have sk := ks.contDiffAt (uo.mem_nhds m)
  have germ := curvePhase_comp_germ sk smooth
  let q := curvePhase β t
  have sf : ContDiffAt ℝ ∞ (coordinateTangentLift k) q := by
    exact (sk.comp q contDiffAt_fst).prodMk (((sk.fderiv_right (m:=∞) (by simp)).comp q contDiffAt_fst).clm_apply contDiffAt_snd)
  have hh := (sf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t eqn
  have compat := MetricKoszul.fderiv_tangent_lift_metricSpray uo vo cs sy co (ks.of_le (by simp)) into inv pull (z := q) m
  have hv : fderiv ℝ (coordinateTangentLift k) q (MetricKoszul.metricSpray b q) = MetricKoszul.metricSpray c (curvePhase (k ∘ β) t) :=
    compat.trans (congrArg (MetricKoszul.metricSpray c) germ.eq_of_nhds.symm)
  rw [← hv]
  exact hh.congr_of_eventuallyEq germ

#print axioms geodesic_phase_open_domain
#print axioms curvePhase_metric_transition
end TwoAxisHelicoid.Paper

