import TwoAxisHelicoid.PaperSpinCutCircleIntervals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_oriented_open_interval_image {g:ℝ→ℝ} {a b:ℝ} (ab:a<b) (cg:ContinuousOn g (Icc a b)) (mon:StrictMonoOn g (Icc a b)):
    g '' Ioo a b=Ioo (g a) (g b) := by
  ext x;constructor
  · rintro ⟨t,ht,rfl⟩
    have hc:t∈Icc a b:=⟨ht.1.le,ht.2.le⟩
    exact ⟨mon (left_mem_Icc.mpr ab.le) hc ht.1,mon hc (right_mem_Icc.mpr ab.le) ht.2⟩
  · intro hx
    obtain ⟨t,ht,rfl⟩:=intermediate_value_Icc ab.le cg (show x∈Icc (g a) (g b) from ⟨hx.1.le,hx.2.le⟩)
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun eq=>hx.1.ne (congrArg g eq)),lt_of_le_of_ne ht.2 (fun eq=>hx.2.ne (congrArg g eq))⟩,rfl⟩

theorem spin_measured_arm_shift_image (u:SpinEmbeddedCircle Y) {g:ℝ→ℝ} {A:ℝ→Y} {a:ℝ} (ap:0<a)
    (cg:Continuous g) (inc:StrictMonoOn g (Icc (-(4*a)) (4*a)))
    (hit:∀t∈Icc (-(4*a)) (4*a),u.curve.map (g t:OrientationCircle)=A t) (n:ℤ):
    let L:=g (-(3*a))+(n:ℝ)
    let R:=g (3*a)+(n:ℝ)
    L<R ∧
      (A '' Icc (-(3*a)) (3*a)=circleRealParameter u.curve.map '' Icc L R) ∧
      (A '' Ioo (-(3*a)) (3*a)=circleRealParameter u.curve.map '' Ioo L R) := by
  intro L R
  let b:=3*a
  let S:=Icc (-b) b
  have bp:0<b:=by dsimp [b];positivity
  have size:S⊆Icc (-(4*a)) (4*a):=by rintro t ⟨ht,ht'⟩;dsimp [b] at ht ht';constructor <;> linarith
  let G (t:ℝ):=g t+(n:ℝ)
  let U:=circleRealParameter u.curve.map
  have agree:Set.EqOn A (U ∘ G) S:=fun t ht=>(hit t (size ht)).symm.trans (congrArg u.curve.map (spin_parameter_int_shift (g t) n).symm)
  have mon:StrictMonoOn G S:=fun x hx y hy xy=>by dsimp [G];linarith [inc (size hx) (size hy) xy]
  have order:-b<b:=by linarith
  have cg':ContinuousOn G S:=(cg.add continuous_const).continuousOn
  refine ⟨mon (left_mem_Icc.mpr order.le) (right_mem_Icc.mpr order.le) order,?_,?_⟩
  · calc
      _=(U ∘ G) '' S:=Set.EqOn.image_eq agree
      _=U '' Icc L R:=by rw [Set.image_comp,spin_oriented_arc_interval_image order.le cg' mon.monotoneOn]
  · calc
      _=(U ∘ G) '' Ioo (-b) b:=Set.EqOn.image_eq (agree.mono Ioo_subset_Icc_self)
      _=U '' Ioo L R:=by rw [Set.image_comp,spin_oriented_open_interval_image order cg' mon]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_measured_arm_shift_image
