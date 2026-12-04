import TwoAxisHelicoid.PaperQuarterCircleExponentialError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology ContDiff

def logFluxQuarterCircle (x y τ r t:ℝ):ℂ:=(x+r*Real.cos t) • (1:ℂ)+(y+τ*r*Real.sin t) • I
def logFluxQuarterRadial (τ t:ℝ):ℂ:=Real.cos t • (1:ℂ)+(τ*Real.sin t) • I
def logFluxQuarterAngular (τ r t:ℝ):ℂ:=(-r*Real.sin t) • (1:ℂ)+(τ*r*Real.cos t) • I

theorem logFluxQuarterCircle_angular_derivative (x y τ r t:ℝ):
    HasDerivAt (logFluxQuarterCircle x y τ r) (logFluxQuarterAngular τ r t) t:=by
  have a:HasDerivAt (fun s:ℝ=>x+r*Real.cos s) (-r*Real.sin t) t:=by
    convert (((Real.hasDerivAt_cos t).const_mul r).const_add x) using 1;ring
  have b:HasDerivAt (fun s:ℝ=>y+τ*r*Real.sin s) (τ*r*Real.cos t) t:=
    ((Real.hasDerivAt_sin t).const_mul (τ*r)).const_add y
  exact (a.smul_const (1:ℂ)).add (b.smul_const I)

theorem logFluxQuarterCircle_radial_derivative (x y τ r t:ℝ):
    HasDerivAt (fun s:ℝ=>logFluxQuarterCircle x y τ s t) (logFluxQuarterRadial τ t) r:=by
  have a:HasDerivAt (fun s:ℝ=>x+s*Real.cos t) (Real.cos t) r:=by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id r).mul_const (Real.cos t)).const_add x)
  have b:HasDerivAt (fun s:ℝ=>y+τ*s*Real.sin t) (τ*Real.sin t) r:=by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id r).const_mul τ).mul_const (Real.sin t)).const_add y)
  exact (a.smul_const (1:ℂ)).add (b.smul_const I)

theorem logFluxQuarterCircle_endpoints (x y τ r:ℝ):
    logFluxQuarterCircle x y τ r 0=(⟨x+r,y⟩:ℂ) ∧ logFluxQuarterCircle x y τ r (Real.pi/2)=(⟨x,y+τ*r⟩:ℂ):=by
  constructor <;> apply Complex.ext <;> simp [logFluxQuarterCircle]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.logFluxQuarterCircle_angular_derivative
#print axioms TwoAxisHelicoid.Paper.logFluxQuarterCircle_radial_derivative
#print axioms TwoAxisHelicoid.Paper.logFluxQuarterCircle_endpoints
