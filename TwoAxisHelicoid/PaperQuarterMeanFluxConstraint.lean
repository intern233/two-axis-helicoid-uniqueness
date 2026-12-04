import TwoAxisHelicoid.PaperQuarterCircleFluxComparison
import TwoAxisHelicoid.PaperQuarterCircleMeanDerivative
import TwoAxisHelicoid.PaperPositiveMeanLogSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- A positive height on a quadrant forces a lower flux-difference bound
along an unbounded sequence of quarter circles, with the full integral
identity and a uniform error at every radius. -/
theorem positive_quarter_circle_flux_constraint (u v:ℂ→ℝ)
    {x y τ σ C d:ℝ}(xp:0≤x)(cp:0≤C)(dp:0<d)(tn:|τ|=1)
    (all:∀r:ℝ,0<r→∀t∈Icc (0:ℝ) (Real.pi/2),
      let z:=logFluxQuarterCircle x y τ r t
      0<u z ∧ ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z ∧
      |σ*fderiv ℝ v z 1+fderiv ℝ u z I|≤C*Real.exp (-d*(x+r*Real.cos t)) ∧
      |σ*fderiv ℝ v z I-fderiv ℝ u z 1|≤C*Real.exp (-d*(x+r*Real.cos t))):
    let A(r:ℝ):=∫t in (0:ℝ)..Real.pi/2,u (logFluxQuarterCircle x y τ r t)
    (∀r:ℝ,0<r→0≤A r ∧ DifferentiableAt ℝ A r ∧
      |r*deriv A r-(σ*τ)*(v ⟨x,y+τ*r⟩-v ⟨x+r,y⟩)|≤C*Real.pi/d) ∧
    ∀ε:ℝ,0<ε→∀R:ℝ,∃r:ℝ,R<r ∧ 0<r ∧
      -(C*Real.pi/d)-ε<(σ*τ)*(v ⟨x,y+τ*r⟩-v ⟨x+r,y⟩):=by
  let A(r:ℝ):=∫t in (0:ℝ)..Real.pi/2,u (logFluxQuarterCircle x y τ r t)
  have mean(r:ℝ)(rp:0<r):0≤A r ∧ DifferentiableAt ℝ A r ∧
      |r*deriv A r-(σ*τ)*(v ⟨x,y+τ*r⟩-v ⟨x+r,y⟩)|≤C*Real.pi/d:=by
    have hd:=log_quarter_circle_height_mean_derivative u x y τ (fun q qp t ht=>(all q qp t ht).2.1) rp
    refine ⟨intervalIntegral.integral_nonneg (by positivity) (fun t ht=>(all r rp t ht).1.le),hd.differentiableAt,?_⟩
    rw [show deriv A r=_ from hd.deriv]
    exact log_quarter_circle_radial_flux_comparison u v xp rp cp dp tn (fun t ht=>(all r rp t ht).2)
  refine ⟨mean,?_⟩
  intro ε ep R
  obtain ⟨r,lr,rp,b⟩:=nonnegative_mean_arbitrarily_large_log_slope A
    (fun r hr=>(mean r hr).1) (fun r hr=>(mean r hr).2.1) ep R
  have hi:=(abs_le.mp (mean r rp).2.2).2
  exact ⟨r,lr,rp,by linarith⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_quarter_circle_flux_constraint
