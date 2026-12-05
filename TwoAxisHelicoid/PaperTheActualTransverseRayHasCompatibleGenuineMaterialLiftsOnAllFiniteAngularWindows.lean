import TwoAxisHelicoid.PaperTheSameOriginalAngularStripHasUniformlySublinearHeightOnItsEntireSector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- Two original finite-angle lifts agree at every common angular
argument, by physical local uniqueness along the lift from the true ray. -/
theorem two_genuine_transverse_ray_lifts_agree_at_every_common_radius_and_angle
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    {B D:ℝ}(G:C(unitInterval×Ici B,s.carrier))(F:C(unitInterval×Ici D,s.carrier))
    {θ φ:ℝ}{r:Ici B}{r':Ici D}(rr:(r:ℝ)=(r':ℝ))
    (seed:G (0,r)=F (0,r'))
    (pg:∀w:unitInterval,P (coordinateToEuclidean (s.position (G (w,r))))=(r:ℂ)*Complex.exp (((θ*(w:ℝ):ℝ):ℂ)*Complex.I))
    (pf:∀w:unitInterval,P (coordinateToEuclidean (s.position (F (w,r'))))=(r':ℂ)*Complex.exp (((φ*(w:ℝ):ℝ):ℂ)*Complex.I))
    (reg:∀w:unitInterval,inner ℝ m (N (G (w,r)))≠0)
    {t v:unitInterval}(tv:θ*(t:ℝ)=φ*(v:ℝ)):G (t,r)=F (v,r'):=by
  let a:C(unitInterval,s.carrier):=⟨fun j=>G (t*j,r),G.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)⟩
  let b:C(unitInterval,s.carrier):=⟨fun j=>F (v*j,r'),F.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)⟩
  have same(j:unitInterval):fixedNormalProjection m (coordinateToEuclidean (s.position (a j)))=fixedNormalProjection m (coordinateToEuclidean (s.position (b j))):=by
    apply sub_eq_zero.mp
    rw [←map_sub,←norm_eq_zero,iso,map_sub]
    change ‖P (coordinateToEuclidean (s.position (G (t*j,r))))-P (coordinateToEuclidean (s.position (F (v*j,r'))))‖=0
    rw [pg,pf]
    have al:θ*((t*j:unitInterval):ℝ)=φ*((v*j:unitInterval):ℝ):=by
      change θ*((t:ℝ)*(j:ℝ))=φ*((v:ℝ)*(j:ℝ))
      rw [←mul_assoc,tv,mul_assoc]
    rw [al,rr,sub_self,norm_zero]
  have base:a 0=b 0:=by change G (t*0,r)=F (v*0,r');simpa only [mul_zero] using seed
  have eq:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu a b (fun j=>reg (t*j)) same 0 base 1
  change G (t*1,r)=F (v*1,r') at eq
  simpa only [mul_one] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_genuine_transverse_ray_lifts_agree_at_every_common_radius_and_angle

