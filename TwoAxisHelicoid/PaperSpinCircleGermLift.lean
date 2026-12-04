import TwoAxisHelicoid.PaperSpinPhysicalCircleGerm
import TwoAxisHelicoid.PaperSpinUniformCollarStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ

theorem spinLogPolar_shift (k:ℤ) (p:R2):spinLogPolarExp (spinCylinderTranslate k p)=spinLogPolarExp p:=
  (spinLogPolar_eq_iff _ _).mpr ⟨k,rfl⟩

theorem spinLogPolarAt_shift (k:ℤ) (p:R2) (z:ℂ):spinLogPolarAt (spinCylinderTranslate k p) z=spinCylinderTranslate k (spinLogPolarAt p z):=by
  rw [spinLogPolarAt,spinLogPolar_shift,spinLogPolarAt]
  apply Prod.ext
  · change (p.1+k)+_=(p.1+_)+k;ring
  · rfl

namespace SpinUnitCircleGerm
variable (E:SpinUnitCircleGerm) (F:ℝ→ℝ)
def lift (p:R2):R2:=spinLogPolarAt (F p.1,0) (E.coord (spinLogPolarExp p))

theorem lift_center (act:∀x,spinLogPolarExp (F x,0)=E.coord (spinLogPolarExp (x,0))) (x:ℝ):E.lift F (x,0)=(F x,0):=by
  change spinLogPolarAt (F x,0) (E.coord (spinLogPolarExp (x,0)))=_
  rw [←act,spinLogPolarAt_center]

theorem lift_deck {d:ℤ} (per:∀x,F (x+1)=F x+d) (m:ℤ) (p:R2):E.lift F (spinCylinderTranslate m p)=spinCylinderTranslate (m*d) (E.lift F p):=by
  change spinLogPolarAt (F (p.1+m),0) (E.coord (spinLogPolarExp (spinCylinderTranslate m p)))=_
  rw [spinLogPolar_shift,orientationCircle_lift_integer_shift per]
  have eq:(F p.1+(m:ℝ)*d,(0:ℝ))=spinCylinderTranslate (m*d) (F p.1,0):=Prod.ext (by dsimp [spinCylinderTranslate];push_cast;rfl) rfl
  rw [eq,spinLogPolarAt_shift];rfl

def liftDomain (p:R2):Prop:=spinLogPolarExp p∈E.coord.source ∧ E.coord (spinLogPolarExp p)/spinLogPolarExp (F p.1,0)∈Complex.slitPlane

theorem lift_domain_strip (cf:Continuous F) (act:∀x,spinLogPolarExp (F x,0)=E.coord (spinLogPolarExp (x,0)))
    {d:ℤ} (per:∀x,F (x+1)=F x+d):∃ a:ℝ,0<a ∧ ∀p:R2,|p.2|<a→E.liftDomain F p:=by
  apply spinCollar_uniform_strip
  · intro x
    have src:spinLogPolarExp (x,0)∈E.coord.source:=E.source (by rw [mem_sphere,dist_zero_right,spinLogPolar_norm,Real.exp_zero])
    have cp:=spinLogPolar_regular.continuous.continuousAt (x:=(x,0))
    have num:ContinuousAt (fun p:R2=>E.coord (spinLogPolarExp p)) (x,0):=(E.coord.toOpenPartialHomeomorph.continuousAt src).comp (f:=spinLogPolarExp) cp
    have center:Continuous (fun p:R2=>spinLogPolarExp (F p.1,0)):=spinLogPolar_regular.continuous.comp ((cf.comp continuous_fst).prodMk continuous_const)
    have rat:=num.div center.continuousAt (Complex.exp_ne_zero (spinLogPolarVector (F x,0)))
    have reg:E.coord (spinLogPolarExp (x,0))/spinLogPolarExp (F x,0)∈Complex.slitPlane:=by rw [←act,div_self (show spinLogPolarExp (F x,0)≠0 from Complex.exp_ne_zero _)];left;simp
    filter_upwards [cp (E.coord.open_source.mem_nhds src),rat (Complex.isOpen_slitPlane.mem_nhds reg)] with p hp rp using ⟨hp,rp⟩
  · intro k p hp
    constructor
    · rw [spinLogPolar_shift];exact hp.1
    · change E.coord (spinLogPolarExp (spinCylinderTranslate k p))/spinLogPolarExp (F (p.1+k),0)∈_
      rw [spinLogPolar_shift,orientationCircle_lift_integer_shift per]
      have eq:(F p.1+(k:ℝ)*d,(0:ℝ))=spinCylinderTranslate (k*d) (F p.1,0):=Prod.ext (by dsimp [spinCylinderTranslate];push_cast;rfl) rfl
      rw [eq,spinLogPolar_shift];exact hp.2

theorem liftDomain_eventually (cf:Continuous F) {p:R2} (inside:E.liftDomain F p):∀ᶠ q in 𝓝 p,E.liftDomain F q:=by
  have cp:=spinLogPolar_regular.continuous.continuousAt (x:=p)
  have num:ContinuousAt (fun q:R2=>E.coord (spinLogPolarExp q)) p:=(E.coord.toOpenPartialHomeomorph.continuousAt inside.1).comp (f:=spinLogPolarExp) cp
  have den:Continuous (fun q:R2=>spinLogPolarExp (F q.1,0)):=spinLogPolar_regular.continuous.comp ((cf.comp continuous_fst).prodMk continuous_const)
  have rat:=num.div den.continuousAt (Complex.exp_ne_zero (spinLogPolarVector (F p.1,0)))
  filter_upwards [cp (E.coord.open_source.mem_nhds inside.1),rat (Complex.isOpen_slitPlane.mem_nhds inside.2)] with q h a using ⟨h,a⟩

theorem lift_projects {p:R2} (inside:E.liftDomain F p):spinLogPolarExp (E.lift F p)=E.coord (spinLogPolarExp p):=by
  apply spinLogPolarAt_right
  intro bad
  have:=inside.2
  rw [bad,zero_div] at this
  exact Complex.zero_notMem_slitPlane this

theorem lift_continuousAt (cf:Continuous F) {p:R2} (inside:E.liftDomain F p):ContinuousAt (E.lift F) p:=by
  have center:Continuous (fun q:R2=>(F q.1,(0:ℝ))):=(cf.comp continuous_fst).prodMk continuous_const
  have num:ContinuousAt (fun q:R2=>E.coord (spinLogPolarExp q)) p:=(E.coord.toOpenPartialHomeomorph.continuousAt inside.1).comp (f:=spinLogPolarExp) spinLogPolar_regular.continuous.continuousAt
  have den:=spinLogPolar_regular.continuous.comp center
  have rat:=num.div den.continuousAt (Complex.exp_ne_zero (spinLogPolarVector (F p.1,0)))
  exact center.continuousAt.add (spinLogPolar_coords_regular.continuous.continuousAt.comp
    ((Complex.contDiffAt_log (n:=∞) inside.2).continuousAt |>.comp (f:=fun q:R2=>E.coord (spinLogPolarExp q)/spinLogPolarExp (F q.1,0)) rat))

end SpinUnitCircleGerm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.lift_domain_strip
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.lift_continuousAt
