import TwoAxisHelicoid.PaperLogDifferenceExponentialCoefficients
import TwoAxisHelicoid.PaperParabolicSeparationIntegral

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- Positive finite-integral separation of two physical logarithmic
minimal graphs with the actual jet bounds is impossible. -/
theorem finite_integrated_log_sheet_separation_impossible {u v:ℂ→ℝ}{X α H:ℝ}
    (xp:0≤X)(ap:0 < α)(hp:0≤H)
    (data:∀z∈logAngularHorn α X,ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z ∧ v z < u z ∧
      physicalLogMinimalEquation u z ∧ physicalLogMinimalEquation v z ∧
      ∀i,|parabolicD i u z|≤Real.exp (z.re/2) ∧ |parabolicD i v z|≤Real.exp (z.re/2))
    (hess:∀ᶠ x:ℝ in atTop,∀z∈logAngularHorn α X,z.re=x → ∀i j,|parabolicD i (parabolicD j v) z|≤H*Real.exp x)
    {x B:ℝ}(xd:X < x)
    (finite:∀t:ℝ,0≤t → (∫s in (0:ℝ)..t,u ((x+s:ℝ):ℂ)-v ((x+s:ℝ):ℂ))≤B):False:=by
  let w:=fun z=>u z-v z
  let A:=logSheetPrincipal u
  let b:=logSheetDrift u v
  have eq:logAngularHorn α X=parabolicWedge X α:=log_horn_eq_parabolic_wedge xp
  have d(z:ℂ)(hz:z∈parabolicWedge X α):=data z (eq ▸ hz)
  have cw:ContDiffOn ℝ 2 w (parabolicWedge X α):=by
    intro z hz
    exact (((d z hz).1.sub (d z hz).2.1).of_le (by simp)).contDiffWithinAt
  have sol(z:ℂ)(hz:z∈parabolicWedge X α):parabolicOp A b w z=0:=
    physical_log_minimal_difference_equation (d z hz).1 (d z hz).2.1 (d z hz).2.2.2.1 (d z hz).2.2.2.2.1
  have coef:=physical_log_difference_exponential_coefficients xp hp (u:=u) (v:=v)
    (fun z hz=>(data z hz).2.2.2.2.2) hess
  have diverge:=parabolic_positive_separation_integral ap A b w cw (fun z hz=>sub_pos.mpr (d z hz).2.2.1) sol coef
    (xp.trans_lt xd) xd
  have ev:∀ᶠ t:ℝ in atTop,B < (∫s in (0:ℝ)..t,w ((x+s:ℝ):ℂ)):=diverge (eventually_gt_atTop B)
  obtain ⟨t,large,nonneg⟩:=(ev.and (eventually_ge_atTop (0:ℝ))).exists
  exact (not_lt_of_ge (finite t nonneg)) large
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_integrated_log_sheet_separation_impossible
