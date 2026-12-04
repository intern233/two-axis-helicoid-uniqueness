import TwoAxisHelicoid.PaperQuarterCircleFluxDifferential
import TwoAxisHelicoid.PaperPhysicalQuarterCircleCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- Integrated conormal comparison on a log-coordinate quarter circle:
the radial height integral equals the difference of the physical flux
potentials at its ends to within a radius-independent error. -/
theorem log_quarter_circle_radial_flux_comparison (u v:ℂ→ℝ)
    {x y τ σ r C d:ℝ}(xp:0≤x)(rp:0<r)(cp:0≤C)(dp:0<d)(tn:|τ|=1)
    (all:∀t∈Icc (0:ℝ) (Real.pi/2),
      let z:=logFluxQuarterCircle x y τ r t
      ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z ∧
      |σ*fderiv ℝ v z 1+fderiv ℝ u z I|≤C*Real.exp (-d*(x+r*Real.cos t)) ∧
      |σ*fderiv ℝ v z I-fderiv ℝ u z 1|≤C*Real.exp (-d*(x+r*Real.cos t))):
    |r*(∫t in (0:ℝ)..Real.pi/2,fderiv ℝ u (logFluxQuarterCircle x y τ r t) (logFluxQuarterRadial τ t))-
      (σ*τ)*(v ⟨x,y+τ*r⟩-v ⟨x+r,y⟩)|≤C*Real.pi/d:=by
  let q:=logFluxQuarterCircle x y τ r
  let R(t:ℝ):=fderiv ℝ u (q t) (logFluxQuarterRadial τ t)
  let A(t:ℝ):=fderiv ℝ v (q t) (logFluxQuarterAngular τ r t)
  let B(t:ℝ):=r*Real.exp (-d*(x+r*Real.cos t))
  let J:=Icc (0:ℝ) (Real.pi/2)
  have pp:0≤Real.pi/2:=by positivity
  have cq:Continuous q:=continuous_iff_continuousAt.mpr (fun t=>(logFluxQuarterCircle_angular_derivative x y τ r t).continuousAt)
  have cB:Continuous B:=by dsimp [B];fun_prop
  have cR:ContinuousOn R J:=by
    intro t ht
    have a:=((all _ ht).1.continuousAt_fderiv (by simp)).comp (cq.continuousAt (x:=t))
    have b:Continuous (logFluxQuarterRadial τ):=by unfold logFluxQuarterRadial;fun_prop
    exact (a.clm_apply b.continuousAt).continuousWithinAt
  have cA:ContinuousOn A J:=by
    intro t ht
    have a:=((all _ ht).2.1.continuousAt_fderiv (by simp)).comp (cq.continuousAt (x:=t))
    have b:Continuous (logFluxQuarterAngular τ r):=by unfold logFluxQuarterAngular;fun_prop
    exact (a.clm_apply b.continuousAt).continuousWithinAt
  have iR:=cR.intervalIntegrable_of_Icc pp (μ:=volume)
  have iA:=cA.intervalIntegrable_of_Icc pp (μ:=volume)
  have ftc:(∫t in (0:ℝ)..Real.pi/2,A t)=v ⟨x,y+τ*r⟩-v ⟨x+r,y⟩:=by
    have df(t:ℝ)(ht:t∈uIcc (0:ℝ) (Real.pi/2)):HasDerivAt (v ∘ q) (A t) t:=by
      have tj:t∈J:=by simpa only [uIcc_of_le pp] using ht
      exact (((all _ tj).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (logFluxQuarterCircle_angular_derivative x y τ r t))
    have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt df iA
    simpa only [Function.comp_apply,q,(logFluxQuarterCircle_endpoints x y τ r).1,
      (logFluxQuarterCircle_endpoints x y τ r).2] using e
  have point(t:ℝ)(ht:t∈J):|r*R t-(σ*τ)*A t|≤(2*C)*B t:=by
    have e:=quarter_circle_radial_flux_differential (fderiv ℝ u (q t)) (fderiv ℝ v (q t)) r t τ σ _
      rp.le tn (all _ ht).2.2.1 (all _ ht).2.2.2
    exact e.trans_eq (by dsimp [B];ring)
  have ci:ContinuousOn (fun t:ℝ=>r*R t-(σ*τ)*A t) J:=(continuousOn_const.mul cR).sub (continuousOn_const.mul cA)
  change |r*(∫t in (0:ℝ)..Real.pi/2,R t)-(σ*τ)*(v _-v _)|≤_
  rw [←ftc,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (iR.const_mul r) (iA.const_mul (σ*τ))]
  calc
    _≤∫t in (0:ℝ)..Real.pi/2,|r*R t-(σ*τ)*A t|:=intervalIntegral.abs_integral_le_integral_abs pp
    _≤∫t in (0:ℝ)..Real.pi/2,(2*C)*B t:=intervalIntegral.integral_mono_on pp
      (ci.abs.intervalIntegrable_of_Icc pp) ((continuous_const.mul cB).intervalIntegrable _ _) point
    _=(2*C)*(∫t in (0:ℝ)..Real.pi/2,B t):=intervalIntegral.integral_const_mul _ _
    _≤(2*C)*(Real.pi/(2*d)):=mul_le_mul_of_nonneg_left (quarter_circle_exponential_error_uniform xp rp dp) (by positivity)
    _=C*Real.pi/d:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_quarter_circle_radial_flux_comparison
