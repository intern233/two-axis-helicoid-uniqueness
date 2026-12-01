import TwoAxisHelicoid.PlaneOrientationCircleDegree
import TwoAxisHelicoid.PlaneOrientationRay
import TwoAxisHelicoid.OnePointRealCircle
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Topology.Order.IntermediateValue

/-! A nonidentity circle involution with a fixed point reverses the
actual circle degree. This supplies the sign of a compactified real-axis
reflection without requiring any chosen stereographic formula. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Topology

theorem orientationCircle_homeomorphism_degree (h : OrientationCircle ≃ₜ OrientationCircle) :
    ∃ n : ℤ, (n=1 ∨ n= -1) ∧ HasOrientationCircleDegree h n := by
  obtain ⟨n,hn⟩ := orientationCircle_degree_exists h.continuous
  obtain ⟨m,hm⟩ := orientationCircle_degree_exists h.symm.continuous
  have composition : (h.symm ∘ h : OrientationCircle → OrientationCircle)=id :=
    funext h.symm_apply_apply
  have product : m*n=1 := by
    have hc := hm.comp hn
    rw [composition] at hc
    exact hc.unique orientationCircle_degree_id
  exact ⟨n,(Int.mul_eq_one_iff_eq_one_or_neg_one.mp product).imp And.right And.right,hn⟩

theorem orientationCircle_degree_one_lift_strictMono
    {h : OrientationCircle → OrientationCircle} (injective : Injective h)
    {F : ℝ → ℝ} (continuous : Continuous F)
    (lift : ∀ t, (F t : OrientationCircle)=h (t : OrientationCircle))
    (period : ∀ t, F (t+1)=F t+1) : StrictMono F := by
  have one : ∀ t, F (t+1)=F t+(1 : ℤ) := by simpa using period
  have oneToOne : Injective F := by
    intro a b equal
    have classes : (a : OrientationCircle)=(b : OrientationCircle) := injective
      ((lift a).symm.trans ((congrArg (fun r : ℝ => (r : OrientationCircle)) equal).trans (lift b)))
    have zero : ((a-b : ℝ) : OrientationCircle)=0 := by rw [AddCircle.coe_sub,classes,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
    have difference : (n : ℝ)=a-b := by simpa using hn
    have aeq : a=b+n := by linarith
    have shift := orientationCircle_lift_integer_shift one n b
    rw [← aeq,equal] at shift
    norm_num at shift
    simpa only [shift,Int.cast_zero,add_zero] using aeq
  rcases continuous.strictMono_of_inj oneToOne with increasing|decreasing
  · exact increasing
  · have wrong := decreasing (show (0 : ℝ)<0+1 by norm_num)
    rw [period] at wrong
    linarith

theorem orientationCircle_degree_one_involution_eq_id
    (h : OrientationCircle ≃ₜ OrientationCircle) (involutive : Involutive h)
    {a : OrientationCircle} (fixed : h a=a) (degree : HasOrientationCircleDegree h 1) :
    (h : OrientationCircle → OrientationCircle)=id := by
  obtain ⟨F,continuous,lift,period⟩ := degree
  obtain ⟨r,hr⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) a
  have periodic : ∀ t, F (t+1)=F t+1 := by simpa using period
  have fixedClass : (F r : OrientationCircle)=(r : OrientationCircle) :=
    (lift r).trans ((congrArg h hr).trans (fixed.trans hr.symm))
  have zero : ((F r-r : ℝ) : OrientationCircle)=0 := by
    rw [AddCircle.coe_sub,fixedClass,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
  have shift : (k : ℝ)=F r-r := by simpa using hk
  let G : ℝ → ℝ := fun t => F t-k
  have continuousG : Continuous G := continuous.sub continuous_const
  have liftG (t : ℝ) : (G t : OrientationCircle)=h (t : OrientationCircle) := by
    change ((F t-k : ℝ) : OrientationCircle)=_
    rw [AddCircle.coe_sub,orientationCircle_int_zero,sub_zero,lift]
  have periodG (t : ℝ) : G (t+1)=G t+1 := by dsimp [G]; rw [periodic]; ring
  have fixedG : G r=r := by dsimp [G]; linarith
  have increasing := orientationCircle_degree_one_lift_strictMono h.injective continuousG liftG periodG
  have square : G ∘ G=id := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (continuousG.comp continuousG) continuous_id (by
      funext t
      change (G (G t) : OrientationCircle)=(t : OrientationCircle)
      rw [liftG,liftG,involutive]) r (by change G (G r)=r; rw [fixedG,fixedG])
  have identity (t : ℝ) : G t=t := by
    have squareAt : G (G t)=t := congrFun square t
    rcases lt_trichotomy (G t) t with lower|equal|higher
    · have impossible := increasing lower
      rw [squareAt] at impossible
      linarith
    · exact equal
    · have impossible := increasing higher
      rw [squareAt] at impossible
      linarith
  funext q
  obtain ⟨t,rfl⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) q
  rw [← liftG,identity]
  rfl

theorem orientationCircle_nontrivial_fixed_involution_degree
    (h : OrientationCircle ≃ₜ OrientationCircle) (involutive : Involutive h)
    {a : OrientationCircle} (fixed : h a=a)
    (nonidentity : (h : OrientationCircle → OrientationCircle)≠id) :
    HasOrientationCircleDegree h (-1) := by
  obtain ⟨n,sign,degree⟩ := orientationCircle_homeomorphism_degree h
  rcases sign with rfl|rfl
  · exact (nonidentity (orientationCircle_degree_one_involution_eq_id h involutive fixed degree)).elim
  · exact degree

def onePointRealOrientationCircle : OnePoint ℝ ≃ₜ OrientationCircle :=
  onePointRealComplexCircle.trans orientationCircleHomeomorph.symm

theorem onePoint_real_negation_circle_degree :
    HasOrientationCircleDegree
      (onePointRealOrientationCircle.symm.trans
        ((Homeomorph.neg ℝ).onePointCongr.trans onePointRealOrientationCircle)) (-1) := by
  let H := onePointRealOrientationCircle
  let h := H.symm.trans ((Homeomorph.neg ℝ).onePointCongr.trans H)
  have square : Involutive h := by
    intro q
    change H ((Homeomorph.neg ℝ).onePointCongr
      (H.symm (H ((Homeomorph.neg ℝ).onePointCongr (H.symm q)))))=q
    rw [H.symm_apply_apply]
    have negTwice (p : OnePoint ℝ) : (Homeomorph.neg ℝ).onePointCongr
        ((Homeomorph.neg ℝ).onePointCongr p)=p := by
      induction p using OnePoint.rec <;> simp
    rw [negTwice,H.apply_symm_apply]
  have fixed : h (H OnePoint.infty)=H OnePoint.infty := by
    change H ((Homeomorph.neg ℝ).onePointCongr (H.symm (H OnePoint.infty)))=_
    rw [H.symm_apply_apply]
    rfl
  have nonidentity : (h : OrientationCircle → OrientationCircle)≠id := by
    intro equal
    have atOne := congrFun equal (H ((1 : ℝ) : OnePoint ℝ))
    change H ((Homeomorph.neg ℝ).onePointCongr (H.symm (H ((1 : ℝ) : OnePoint ℝ))))=
      H ((1 : ℝ) : OnePoint ℝ) at atOne
    rw [H.symm_apply_apply] at atOne
    have impossible := H.injective atOne
    have real := OnePoint.coe_eq_coe.mp impossible
    norm_num at real
  exact orientationCircle_nontrivial_fixed_involution_degree h square fixed nonidentity

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.orientationCircle_nontrivial_fixed_involution_degree
#print axioms TwoAxisHelicoid.onePoint_real_negation_circle_degree
