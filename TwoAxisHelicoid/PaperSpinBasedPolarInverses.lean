import TwoAxisHelicoid.PaperSpinSphereLogPolarCover
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "R2" => ℝ × ℝ

theorem spinLogPolar_vector_add (p q:R2):spinLogPolarVector (p+q)=spinLogPolarVector p+spinLogPolarVector q:=by
  simp only [spinLogPolarVector,Prod.fst_add,Prod.snd_add,Complex.ofReal_add,Complex.ofReal_mul];push_cast;ring

theorem spinLogPolarExp_add (p q:R2):spinLogPolarExp (p+q)=spinLogPolarExp p*spinLogPolarExp q:=by
  rw [spinLogPolarExp,spinLogPolar_vector_add,Complex.exp_add];rfl

def spinLogPolarAt (p:R2) (z:ℂ):R2:=p+spinLogPolarCoordinates (Complex.log (z/spinLogPolarExp p))

theorem spinLogPolarAt_center (p:R2):spinLogPolarAt p (spinLogPolarExp p)=p:=by
  simp [spinLogPolarAt,spinLogPolarCoordinates]

theorem spinLogPolarAt_smooth (p:R2):ContDiffAt ℝ ∞ (spinLogPolarAt p) (spinLogPolarExp p):=by
  let c:=spinLogPolarExp p
  have nz:c≠0:=Complex.exp_ne_zero _
  have one:c/c∈Complex.slitPlane:=by rw [div_self nz];left;simp
  have dq:ContDiffAt ℂ ∞ (fun z:ℂ=>z/c) c:=by fun_prop
  have lg:ContDiffAt ℂ ∞ Complex.log ((fun z:ℂ=>z/c) c):=Complex.contDiffAt_log one
  exact contDiffAt_const.add (spinLogPolar_coords_regular.contDiffAt.comp c ((lg.comp c (f:=fun z:ℂ=>z/c) dq).restrict_scalars ℝ))

theorem spinLogPolarAt_right (p:R2) {z:ℂ} (nz:z≠0):spinLogPolarExp (spinLogPolarAt p z)=z:=by
  rw [spinLogPolarAt,spinLogPolarExp_add]
  have n:spinLogPolarExp p≠0:=Complex.exp_ne_zero _
  rw [show spinLogPolarExp (spinLogPolarCoordinates (Complex.log (z/spinLogPolarExp p)))=z/spinLogPolarExp p from
    spinLogPolar_section (div_ne_zero nz n)]
  field_simp

theorem spinLogPolarAt_left (p:R2):∀ᶠ q in 𝓝 p,spinLogPolarAt p (spinLogPolarExp q)=q:=by
  have cc:ContinuousAt (fun q=>spinLogPolarAt p (spinLogPolarExp q)-q) p:=
    ((spinLogPolarAt_smooth p).continuousAt.comp (f:=spinLogPolarExp) spinLogPolar_regular.continuous.continuousAt).sub continuousAt_id
  have center:spinLogPolarAt p (spinLogPolarExp p)-p=0:=by rw [spinLogPolarAt_center,sub_self]
  have near:∀ᶠ q in 𝓝 p,|((spinLogPolarAt p (spinLogPolarExp q)-q).1)|<1:=by
    have cc':ContinuousAt (fun q=>(spinLogPolarAt p (spinLogPolarExp q)-q).1) p:=continuous_fst.continuousAt.comp cc
    exact cc'.abs.eventually_lt_const (by change |(spinLogPolarAt p (spinLogPolarExp p)-p).1|<1;rw [center];norm_num)
  filter_upwards [near] with q h
  obtain ⟨k,e⟩:=(spinLogPolar_eq_iff _ _).mp (spinLogPolarAt_right p (Complex.exp_ne_zero (spinLogPolarVector q)))
  rw [e] at h
  change |q.1+(k:ℝ)-q.1|<1 at h
  rw [add_sub_cancel_left] at h
  have kn:|k|<1:=by exact_mod_cast h
  have kz:k=0:=by have := abs_lt.mp kn;omega
  rw [e,kz];exact Prod.ext (by dsimp [spinCylinderTranslate];simp) rfl

theorem spinLogPolar_ray (t:ℝ):spinLogPolarExp (t,0)=orientationRay (t:OrientationCircle):=by
  change Complex.exp ((0:ℂ)+((2*Real.pi*t:ℝ):ℂ)*Complex.I)=_
  rw [zero_add]
  change _=((orientationCircleHomeomorph (t:OrientationCircle)):ℂ)
  rw [orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLogPolarAt_left
#print axioms TwoAxisHelicoid.Paper.spinLogPolar_ray
