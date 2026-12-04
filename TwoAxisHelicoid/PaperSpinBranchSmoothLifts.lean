import TwoAxisHelicoid.PaperSpinBranchRegularVelocity
import TwoAxisHelicoid.PaperSmoothClosedSpinField

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology BigOperators Manifold ContDiff

theorem spinCircle_representative (a : OrientationCircle) : ∃ t : unitInterval,(t.1:OrientationCircle)=a := by
  let z := AddCircle.equivIco (1:ℝ) 0 a
  exact ⟨⟨z.1,z.2.1,by simpa using z.2.2.le⟩,AddCircle.coe_equivIco⟩

theorem spinCircle_interval_closed {T : Type*} [TopologicalSpace T] (f : C(OrientationCircle,T)) :
    surfaceSpinCircleInterval f 1=surfaceSpinCircleInterval f 0 := by
  change f ((1:ℝ):OrientationCircle)=f ((0:ℝ):OrientationCircle)
  rw [AddCircle.coe_period,AddCircle.coe_zero]

theorem spinCircle_from_interval {T : Type*} [TopologicalSpace T] (p : C(unitInterval,T)) (per : p 1=p 0) :
    ∃ f : C(OrientationCircle,T),∀ t : unitInterval,f (t.1:OrientationCircle)=p t := by
  let a := fun t=>p (Set.projIcc 0 1 zero_le_one t)
  have read (t : unitInterval) : a t.1=p t := by simp [a,Set.projIcc_of_mem zero_le_one t.2]
  have endeq : a 0=a 1 := (read 0).trans (per.symm.trans (read 1).symm)
  let f : C(OrientationCircle,T) := ⟨AddCircle.liftIco 1 0 a,AddCircle.liftIco_zero_continuous endeq
    (p.continuous.comp continuous_projIcc).continuousOn⟩
  refine ⟨f,fun t=>?_⟩
  rcases lt_or_eq_of_le t.2.2 with h|h
  · exact (AddCircle.liftIco_zero_coe_apply ⟨t.2.1,h⟩).trans (read t)
  · obtain rfl : t=1 := Subtype.ext h
    change f ((1:ℝ):OrientationCircle)=p 1
    rw [AddCircle.coe_period,per]
    exact (AddCircle.liftIco_zero_coe_apply (f:=a) ⟨le_rfl,zero_lt_one⟩).trans (read 0)

def spinPlaneVelocity (x : C(OrientationCircle,ℂ)) (t : ℝ) := deriv (fun r:ℝ=>x (r:OrientationCircle)) t

def spinPlaneVelocityLoop (x : C(OrientationCircle,ℂ)) (sm : ContDiff ℝ 1 (fun t:ℝ=>x (t:OrientationCircle)))
    (reg : ∀ t,spinPlaneVelocity x t≠0) : SpinClosedScalarLoops.W := by
  let v : C(unitInterval,ℂ) := ⟨fun t=>spinPlaneVelocity x t.1,sm.continuous_deriv_one.comp continuous_subtype_val⟩
  refine ⟨v,fun t=>reg t.1,?_⟩
  have per : (fun t:ℝ=>x ((t+1:ℝ):OrientationCircle))=(fun t:ℝ=>x (t:OrientationCircle)) :=
    funext fun t=>by simp
  have d := deriv_comp_add_const (fun t:ℝ=>x (t:OrientationCircle)) 1 0
  rw [per,zero_add] at d
  exact d.symm

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def circleBranchFactor (x : C(OrientationCircle,ℂ)) (away : ∀ a,x a∉B.S) (e : B.S) : SpinClosedScalarLoops.W :=
  B.branchFactor (surfaceSpinCircleInterval x) (fun t=>away (t.1:OrientationCircle)) (spinCircle_interval_closed x) e

/-- Every smooth planar closed curve avoiding the branch values with even
total index lifts to a smooth closed curve of the actual compact surface.
The lift is regular whenever the original planar curve is regular. -/
theorem smooth_lift_even_base (x : C(OrientationCircle,ℂ)) (away : ∀ a,x a∉B.S)
    (smooth : ContDiff ℝ ∞ (fun t:ℝ=>x (t:OrientationCircle))) (reg : ∀ t,spinPlaneVelocity x t≠0)
    (even : Even (∑ e : B.S,SpinClosedScalarLoops.wind (B.circleBranchFactor x away e))) :
    ∃ u : C(OrientationCircle,B.Curve),∃ y : SpinClosedScalarLoops.W,
      (∀ a,B.X (u a)=x a ∧ u a∉B.marks) ∧
      (∀ t:unitInterval,(B.xy (u (t.1:OrientationCircle))).2=y.val t ∧ (y.val t)^2=spinBranchPolynomial B.S (x (t.1:OrientationCircle))) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t:ℝ=>u (t:OrientationCircle)) ∧
      (∀ t,surfaceCurveVelocity u t≠0) ∧ (Injective x→Injective u) := by
  obtain ⟨y,p,per,hp⟩ := B.lift_even_base_loop _ (fun t=>away (t.1:OrientationCircle)) (spinCircle_interval_closed x) even
  obtain ⟨u,point⟩ := spinCircle_from_interval p per
  have law (a) : B.X (u a)=x a ∧ u a∉B.marks := by
    obtain ⟨t,rfl⟩ := spinCircle_representative a
    rw [point]
    exact ⟨congrArg Prod.fst (hp t).2.1,(hp t).1⟩
  have coords (t:unitInterval) : (B.xy (u (t.1:OrientationCircle))).2=y.val t ∧ (y.val t)^2=spinBranchPolynomial B.S (x (t.1:OrientationCircle)) := by
    rw [point]
    exact ⟨congrArg Prod.snd (hp t).2.1,(hp t).2.2⟩
  have ux : (fun r:ℝ=>B.X (u (r:OrientationCircle)))=(fun r:ℝ=>x (r:OrientationCircle)) := funext fun r=>(law _).1
  refine ⟨u,y,law,coords,B.regular_lift_smooth u (fun a=>(law a).2) (ux ▸ smooth),?_,?_⟩
  · intro t
    rw [B.regular_curve_velocity u (fun a=>(law a).2),ux]
    exact reg t
  · intro inject a b eq
    exact inject ((law a).1.symm.trans ((congrArg B.X eq).trans (law b).1))

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlaneVelocityLoop
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.smooth_lift_even_base
