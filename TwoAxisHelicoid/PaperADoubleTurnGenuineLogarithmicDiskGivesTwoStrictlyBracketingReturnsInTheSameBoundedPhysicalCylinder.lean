import TwoAxisHelicoid.PaperAnEmbeddedLiftOfTwoFullProjectedCircleTurnsReturnsOnceAboveAndOnceBelowItsStartingMaterialHeight
import TwoAxisHelicoid.PaperOneActualProjectedLogarithmicDiskOfArbitraryFixedRadiusStartsOnEachDistantEquatorialSheet
import Mathlib.Topology.Order.ProjIcc
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Complex
/-- The imaginary diameter of a true logarithmic disk supplies above and
below returns in the same controlled-height projected cylinder. -/
theorem a_true_logarithmic_disk_of_radius_greater_than_two_pi_has_bracketing_returns_in_its_original_low_cylinder
    {X:Type*}[TopologicalSpace X](P:X→ℂ)(h:X→ℝ)(ch:Continuous h)(emb:Injective (fun q:X=>(P q,h q)))
    (p:X){D H:ℝ}(enough:2*Real.pi<D)
    (G:C(closedBall (0:ℂ) D,X))(inj:Injective G)(start:∀z:closedBall (0:ℂ) D,(z:ℂ)=0→G z=p)
    (data:∀z:closedBall (0:ℂ) D,P (G z)=exp z.val*P p ∧ |h (G z)|≤H):
    let C:={q:X|‖P q‖=‖P p‖ ∧ |h q|≤H}
    ∃u v:X,u∈connectedComponentIn C p ∧ v∈connectedComponentIn C p ∧ P u=P p ∧ P v=P p ∧ h u<h p ∧ h p<h v:=by
  intro C
  let T:=2*Real.pi
  have tp:0<T:=by dsimp [T];positivity
  have ordered:-T≤T:=by linarith
  let clip:=Set.projIcc (-T) T ordered
  have cc:Continuous clip:=continuous_projIcc
  let w:=fun t:ℝ=>(⟨(((clip t:ℝ):ℂ)*I),by
    rw [mem_closedBall_zero_iff,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr (clip t).property).trans enough.le⟩:closedBall (0:ℂ) D)
  let f:=G ∘ w
  have cf:Continuous f:=G.continuous.comp (((continuous_ofReal.comp (continuous_subtype_val.comp cc)).mul continuous_const).subtype_mk _)
  have val(t:ℝ)(ht:t∈Icc (-T) T):(w t:ℂ)=(t:ℂ)*I:=by simp only [w,clip,projIcc_of_mem ordered ht]
  have pp:f 0=p:=start _ (by rw [val 0 ⟨by linarith,by linarith⟩];simp)
  have incl:MapsTo f (Icc (-T) T) C:=by
    intro t ht
    refine ⟨?_,(data _).2⟩
    change ‖P (G (w t))‖=‖P p‖
    rw [(data _).1,val t ht,norm_mul,Complex.norm_exp]
    simp
  have one:InjOn f (Icc (-T) T):=by
    intro t ht v hv eq
    have eq':(w t:ℂ)=(w v:ℂ):=congrArg Subtype.val (inj eq)
    rw [val t ht,val v hv] at eq'
    exact Complex.ofReal_injective ((mul_left_inj' I_ne_zero).mp eq')
  have same(t:ℝ)(ht:t∈Icc (-T) 0):P (f (t+T))=P (f t):=by
    have h1:t+T∈Icc (-T) T:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h0:t∈Icc (-T) T:=⟨ht.1,ht.2.trans tp.le⟩
    change P (G (w (t+T)))=P (G (w t))
    rw [(data _).1,(data _).1,val t h0,val (t+T) h1,ofReal_add,add_mul,exp_add]
    have period:exp ((T:ℂ)*I)=1:=by simpa only [T,ofReal_mul,ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [period,mul_one]
  simpa only [pp] using two_turns_of_an_embedded_material_lift_return_to_opposite_sides_of_the_initial_height
    P h ch C emb.injOn tp f cf.continuousOn one incl same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_logarithmic_disk_of_radius_greater_than_two_pi_has_bracketing_returns_in_its_original_low_cylinder
