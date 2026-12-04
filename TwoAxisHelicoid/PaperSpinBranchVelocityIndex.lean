import TwoAxisHelicoid.PaperSpinFrameVelocityWinding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology BigOperators Manifold ContDiff

def spinClosedScalarLoops : Submonoid C(unitInterval,ℂ) where
  carrier := {f | (∀ t,f t≠0) ∧ f 1=f 0}
  one_mem' := ⟨fun _=>one_ne_zero,rfl⟩
  mul_mem' := by
    rintro f g ⟨nf,pf⟩ ⟨ng,pg⟩
    exact ⟨fun t=>mul_ne_zero (nf t) (ng t),congrArg₂ (·*·) pf pg⟩

namespace SpinClosedScalarLoops
abbrev W := ↥spinClosedScalarLoops

def direction (s : W) := spinScalarDirection s.val s.property.1

theorem direction_closed (s : W) : direction s 1=direction s 0 :=
  spinScalarDirection_closed s.val s.property.1 s.property.2

theorem direction_mul (s t : W) : direction (s*t)=direction s*direction t := by
  ext x
  change (s.val x*t.val x)/(‖s.val x*t.val x‖:ℂ)=
    (s.val x/(‖s.val x‖:ℂ))*(t.val x/(‖t.val x‖:ℂ))
  rw [norm_mul,Complex.ofReal_mul,mul_div_mul_comm]

def wind (s : W) : ℤ := circleLoopWinding (direction s) (direction_closed s)

/-- The winding of the product of two actual closed nonzero complex
scalars is the sum of their integer windings. -/
theorem wind_mul (s t : W) : wind (s*t)=wind s+wind t := by
  obtain ⟨a,ha⟩ := circleLoop_exists_angle (direction s) (direction_closed s)
  obtain ⟨b,hb⟩ := circleLoop_exists_angle (direction t) (direction_closed t)
  have use (x : unitInterval) : Circle.exp ((a+b) x)=direction (s*t) x := by
    rw [direction_mul]
    change Circle.exp (a x+b x)=direction s x*direction t x
    rw [Circle.exp_add,ha,hb]
  apply Int.cast_injective (α:=ℝ)
  unfold wind
  rw [Int.cast_add,circleLoopWinding_eq_lift _ _ (a+b) use,
    circleLoopWinding_eq_lift _ _ a ha,circleLoopWinding_eq_lift _ _ b hb]
  change (a 1+b 1-(a 0+b 0))/(2*Real.pi)=(a 1-a 0)/(2*Real.pi)+(b 1-b 0)/(2*Real.pi)
  ring

theorem wind_one : wind (1:W)=0 := by
  have h := wind_mul (1:W) 1
  rw [mul_one] at h
  omega

theorem wind_prod {T : Type*} (S : Finset T) (f : T→W) :
    wind (∏ a∈S,f a)=∑ a∈S,wind (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wind_one]
  | insert x S hx ih => rw [Finset.prod_insert hx,Finset.sum_insert hx,wind_mul,ih]

/-- On the double covering the coordinate functions satisfy y²=Π(x-e)
and the evaluation of the spin differential satisfies β(u')·y=P_D(x)x'.
Their winding numbers therefore determine the actual geometric sign. -/
theorem branch_velocity_index {T : Type*} (S D : Finset T) (f : T→W) (y dx β : W)
    (curve : y*y=∏ e∈S,f e) (value : β*y=(∏ e∈D,f e)*dx) :
    wind β= (∑ e∈D,wind (f e))+wind dx-(∑ e∈S,wind (f e))/2 := by
  have ylaw := congrArg wind curve
  have law := congrArg wind value
  rw [wind_mul,wind_prod] at ylaw
  rw [wind_mul,wind_mul,wind_prod] at law
  omega

end SpinClosedScalarLoops
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinClosedScalarLoops.wind_mul
#print axioms TwoAxisHelicoid.Paper.SpinClosedScalarLoops.branch_velocity_index
