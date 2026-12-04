import TwoAxisHelicoid.PaperGeodesicPhaseTransition
import TwoAxisHelicoid.PaperConformalChartSprayJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology DifferentialGeometry
open scoped ContDiff Topology
private local instance : ContinuousDualEquiv ℂ := IsCoercive.continuousDualEquivOfFiniteDimensional

theorem curvePhase_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ→E} {t : ℝ} (h : α=ᶠ[𝓝 t] β) : curvePhase α =ᶠ[𝓝 t] curvePhase β := by
  filter_upwards [h,h.eventuallyEq_nhds] with u h₁ h₂
  exact Prod.ext h₁ h₂.deriv_eq

/-- A smooth chart and its true local inverse push a phase solution to the
physical ambient ODE. All identities here are germs of actual curves. -/
theorem pushed_field_ordinary_curve {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : E→H) (g : H→E) (V : E × E → E × E) (α : ℝ→E) (Y : ℝ→H) {t : ℝ}
    (sf : ContDiffAt ℝ ∞ f (α t)) (sg : ContDiffAt ℝ 1 g (Y t))
    (sa : ContDiffAt ℝ ∞ α t) (same : Y=ᶠ[𝓝 t] f ∘ α)
    (left : g ∘ f =ᶠ[𝓝 (α t)] id)
    (ode : HasDerivAt (curvePhase α) (V (curvePhase α t)) t) :
    HasDerivAt (curvePhase Y) (pushedPhaseField f g V (curvePhase Y t)) t := by
  have forward := (curvePhase_eventuallyEq same).trans (curvePhase_comp_germ sf sa)
  have back : g ∘ Y =ᶠ[𝓝 t] α := (same.fun_comp g).trans (sa.continuousAt.tendsto.eventually left)
  have sy := (sf.comp t sa).congr_of_eventuallyEq same
  have invval : coordinateTangentLift g (curvePhase Y t) = curvePhase α t := by
    apply Prod.ext back.eq_of_nhds
    have dg := (sg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (sy.differentiableAt (by simp)).hasDerivAt
    exact dg.deriv.symm.trans back.deriv_eq
  have sl : ContDiffAt ℝ ∞ (coordinateTangentLift f) (curvePhase α t) :=
    (sf.comp (curvePhase α t) contDiffAt_fst).prodMk (((sf.fderiv_right (m:=∞) (by simp)).comp (curvePhase α t) contDiffAt_fst).clm_apply contDiffAt_snd)
  have h := (sl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ode
  change HasDerivAt _ (fderiv ℝ (coordinateTangentLift f) ((coordinateTangentLift g ∘ curvePhase Y) t)
    (V ((coordinateTangentLift g ∘ curvePhase Y) t))) t
  rw [show (coordinateTangentLift g ∘ curvePhase Y) t = curvePhase α t from invval]
  exact h.congr_of_eventuallyEq forward

def chartZeroSection (z : ℂ) : ℂ × ℝ := (z,0)
private def chartZeroPhase (z : ℂ × ℂ) : (ℂ × ℝ) × (ℂ × ℝ) := ((z.1,0),(z.2,0))

theorem zero_section_conformal_spray {s : ℂ→ℝ} {α : ℝ→ℂ} {t : ℝ}
    (sa : ContDiffAt ℝ ∞ α t) (pos : 0<s (α t))
    (ode : HasDerivAt (curvePhase α) (MetricKoszul.metricSpray (chartConformalForm s) (curvePhase α t)) t) :
    HasDerivAt (curvePhase (chartZeroSection ∘ α)) (thickChartSpray s (curvePhase (chartZeroSection ∘ α) t)) t := by
  let L : ℂ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prod 0
  let K : (ℂ × ℂ) →L[ℝ] (ℂ × ℝ) × (ℂ × ℝ) := (L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod (L.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have germ : curvePhase (chartZeroSection ∘ α) =ᶠ[𝓝 t] K ∘ curvePhase α := by
    have d := curvePhase_comp_germ (k:=L) L.contDiff.contDiffAt sa
    refine d.trans (Eventually.of_forall (fun u => ?_))
    exact Prod.ext rfl (by change fderiv ℝ L (α u) _ = _; rw [L.fderiv]; rfl)
  have d := K.hasFDerivAt.comp_hasDerivAt t ode
  apply (d.congr_of_eventuallyEq germ).congr_deriv
  rw [germ.eq_of_nhds]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact congrArg Neg.neg (chartRaisedTerm_eq s (α t) (deriv α t) pos).symm
    · rfl

#print axioms pushed_field_ordinary_curve
#print axioms zero_section_conformal_spray
end TwoAxisHelicoid.Paper

