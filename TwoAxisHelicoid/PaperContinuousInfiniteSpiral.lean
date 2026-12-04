import TwoAxisHelicoid.PaperSpatialInfiniteTurns
import TwoAxisHelicoid.PaperGlueRadialTimeStrips

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Function Metric Topology
open scoped Topology

/-- Exact continuous angular-phase expression for each forward or
backward traversal, including all preceding complete windings. -/
theorem angular_traversal_unwrapped_exp (b:Bool)(n:ℕ)(t:unitInterval):
    orientationRay (((chooseTraversal b t:unitInterval):ℝ):OrientationCircle)=
      Complex.exp (((2*Real.pi*(traversalDegree b*((n:ℝ)+(t:ℝ))):ℝ):ℂ)*I):=by
  let f(x:ℝ):ℂ:=Complex.exp (((2*Real.pi*x:ℝ):ℂ)*I)
  have add(x y:ℝ):f (x+y)=f x*f y:=by dsimp [f];push_cast;rw [←Complex.exp_add];congr 1;ring
  have neg(x:ℝ):f (-x)=(f x)⁻¹:=by dsimp [f];push_cast;rw [←Complex.exp_neg];congr 1;ring
  have one:f 1=1:=by simp [f]
  have nat(n:ℕ):f n=1:=by induction n with
    | zero=>simp [f]
    | succ n ih=>rw [Nat.cast_succ,add,ih,one,one_mul]
  have ev(x:ℝ):orientationRay (x:OrientationCircle)=f x:=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,f]
  rw [ev,chooseTraversal_affine,add]
  have start:f ((chooseTraversal b 0:unitInterval):ℝ)=1:=by
    cases b <;> simp [chooseTraversal,unitInterval.symm,f,Complex.exp_two_pi_mul_I]
  rw [start,one_mul]
  change f (traversalDegree b*(t:ℝ))=f (traversalDegree b*((n:ℝ)+(t:ℝ)))
  rw [mul_add,add]
  have gone:f (traversalDegree b*n)=1:=by
    cases b <;> simp [traversalDegree,nat,neg]
  rw [gone,one_mul]

/-- Gluing the successive turns with uniform decay gives a continuous
positive height on the whole angular half-line. -/
theorem continuous_height_of_infinite_spiral {ε:ℝ}(F:ℕ→C(unitInterval,ℝ))
    (seam:∀n,F (n+1) 0=F n 1)(bound:∀n t,0<F n t ∧ F n t<ε)
    (lim:∀e:ℝ,0<e→∀ᶠ n in atTop,∀t,F n t<e):
    ∃H:C(Ici (0:ℝ),ℝ),(∀n:ℕ,∀t:unitInterval,H ⟨(n:ℝ)+(t:ℝ),add_nonneg n.cast_nonneg t.2.1⟩=F n t) ∧
      (∀t,0<H t ∧ H t<ε) ∧ ∀e:ℝ,0<e→∃N:ℕ,∀t:Ici (0:ℝ),(N:ℝ)≤t→H t<e:=by
  let γ(n:ℕ):C(unitInterval×Unit,ℝ):=⟨fun z=>F n z.1,(F n).continuous.comp continuous_fst⟩
  obtain ⟨G,gr⟩:=glue_continuous_halfline_strips γ (fun n _=>(seam n).symm)
  let H:C(Ici (0:ℝ),ℝ):=⟨fun t=>G (t,()),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have step(n:ℕ)(t:unitInterval):H ⟨(n:ℝ)+(t:ℝ),add_nonneg n.cast_nonneg t.2.1⟩=F n t:=gr n t ()
  have dec(t:Ici (0:ℝ)):∃z:unitInterval,H t=F ⌊(t:ℝ)⌋₊ z:=by
    let n:=⌊(t:ℝ)⌋₊
    have lower:(n:ℝ)≤(t:ℝ):=Nat.floor_le t.2
    have upper:(t:ℝ)<(n:ℝ)+1:=Nat.lt_floor_add_one _
    let z:unitInterval:=⟨(t:ℝ)-n,sub_nonneg.mpr lower,by linarith⟩
    have eq:t=⟨(n:ℝ)+(z:ℝ),add_nonneg n.cast_nonneg z.2.1⟩:=Subtype.ext (by dsimp [z];ring)
    exact ⟨z,(congrArg H eq).trans (step n z)⟩
  refine ⟨H,step,fun t=>?_,?_⟩
  · obtain ⟨z,eq⟩:=dec t
    rw [eq];exact bound _ _
  · intro e ep
    obtain ⟨N,good⟩:=eventually_atTop.mp (lim e ep)
    refine ⟨N,fun t lower=>?_⟩
    obtain ⟨z,eq⟩:=dec t
    rw [eq];exact good _ (Nat.le_floor lower) z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_traversal_unwrapped_exp
#print axioms TwoAxisHelicoid.Paper.continuous_height_of_infinite_spiral
