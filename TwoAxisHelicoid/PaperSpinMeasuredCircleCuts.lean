import TwoAxisHelicoid.PaperSpinMeasuredArmImages
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinMeasuredArmOn (u:SpinEmbeddedCircle Y) (A:ℝ→Y) (a:ℝ) where
  g:ℝ→ℝ
  continuous:Continuous g
  hits:∀t∈Icc (-(4*a)) (4*a),u.curve.map (g t:OrientationCircle)=A t
  increasing:StrictMonoOn g (Icc (-(4*a)) (4*a))
  short:g (4*a)<g (-(4*a))+1
  jet:∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ g t ∧ 0<deriv g t

structure SpinExteriorArc (A B:ℝ→Y) (a:ℝ) where
  path:ℝ→Y
  leftGerm:path=ᶠ[𝓝 0] (fun t=>A (3*a+t))
  rightGerm:path=ᶠ[𝓝 1] (fun t=>B (-(3*a)+(t-1)))
  regular:∀t∈Icc 0 1,SmoothRegularSurfaceGerm path t
  injective:InjOn path (Icc 0 1)

variable [IsManifold 𝓘(ℂ) ω Y]

theorem spin_cut_one_measured_component (u:SpinEmbeddedCircle Y) (A:ℝ→Y) {a:ℝ} (ap:0<a) (g:SpinMeasuredArmOn u A a) :
    ∃P:SpinExteriorArc A A a,range u.curve.map \ (A '' Ioo (-(3*a)) (3*a))=P.path '' Icc 0 1 := by
  let L:=g.g (-(3*a))
  let R:=g.g (3*a)
  have image:=spin_measured_arm_shift_image u ap g.continuous g.increasing g.hits (0:ℤ)
  simp only [Int.cast_zero,add_zero] at image
  have ab:L<R:=image.1
  have s (t:ℝ) (ht:t∈Icc (-(3*a)) (3*a)):t∈Icc (-(4*a)) (4*a):=by constructor <;> linarith [ht.1,ht.2]
  have wide: -(3*a)≤3*a:=by linarith
  have ll:g.g (-(4*a))≤L:=g.increasing.monotoneOn (left_mem_Icc.mpr (by linarith)) (s _ (left_mem_Icc.mpr wide)) (by linarith)
  have rr:R≤g.g (4*a):=g.increasing.monotoneOn (s _ (right_mem_Icc.mpr wide)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have short:R<L+1:=by linarith [g.short]
  obtain ⟨P,h₀,h₁,reg,inj,img⟩:=spin_exterior_arc_with_actual_collars u ap g.hits g.hits g.jet g.jet 0 1
    (by simpa only [Int.cast_zero,Int.cast_one,add_zero] using short) (by simp only [Int.cast_zero,Int.cast_one,add_zero];linarith)
  refine ⟨⟨P,h₀,h₁,reg,inj⟩,?_⟩
  simp only [Int.cast_zero,Int.cast_one,add_zero] at img
  change range u.curve.map \ (A '' Ioo (-(3*a)) (3*a))=P '' Icc 0 1
  rw [image.2.2,img];exact spin_cut_one_embedded_circle _ u.injective ab short

theorem spin_cut_two_measured_arcs_on_one_component (u:SpinEmbeddedCircle Y) (A B:ℝ→Y) {a:ℝ} (ap:0<a)
    (g:SpinMeasuredArmOn u A a) (k:SpinMeasuredArmOn u B a) (apart:Disjoint (A '' Icc (-(3*a)) (3*a)) (B '' Icc (-(3*a)) (3*a))) :
    ∃(P:SpinExteriorArc A B a) (Q:SpinExteriorArc B A a),
      range u.curve.map \ (A '' Ioo (-(3*a)) (3*a) ∪ B '' Ioo (-(3*a)) (3*a))=P.path '' Icc 0 1 ∪ Q.path '' Icc 0 1 ∧
      Disjoint (P.path '' Icc 0 1) (Q.path '' Icc 0 1) := by
  let b:=3*a
  let U:=circleRealParameter u.curve.map
  let C (t:ℝ):OrientationCircle:=t
  have ga:=spin_measured_arm_shift_image u ap g.continuous g.increasing g.hits (0:ℤ)
  have kb:=spin_measured_arm_shift_image u ap k.continuous k.increasing k.hits (0:ℤ)
  simp only [Int.cast_zero,add_zero] at ga kb
  have dis:Disjoint (C '' Icc (g.g (-b)) (g.g b)) (C '' Icc (k.g (-b)) (k.g b)) := by
    rw [ga.2.1,kb.2.1] at apart
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp apart ⟨t,ht,rfl⟩ ⟨y,hy,congrArg u.curve.map eq⟩
  obtain ⟨n,order,wrap⟩:=spin_cyclic_order_two_closed_arcs ga.1.le kb.1.le dis
  have shifted:=spin_measured_arm_shift_image u ap k.continuous k.increasing k.hits n
  have ga':g.g (-b)<g.g b:=ga.1
  have kn:k.g (-b)+(n:ℝ)<k.g b+n:=shifted.1
  obtain ⟨P,p₀,p₁,pr,pi,pim⟩:=spin_exterior_arc_with_actual_collars u ap g.hits k.hits g.jet k.jet 0 n
    (by simpa only [Int.cast_zero,add_zero] using order) (by simp only [Int.cast_zero,add_zero];change k.g (-b)+(n:ℝ)<g.g b+1;linarith)
  obtain ⟨Q,q₀,q₁,qr,qi,qim⟩:=spin_exterior_arc_with_actual_collars u ap k.hits g.hits k.jet g.jet n 1
    (by simpa only [Int.cast_one] using wrap) (by simp only [Int.cast_one];change g.g (-b)+1<k.g b+(n:ℝ)+1;linarith)
  simp only [Int.cast_zero,add_zero] at pim
  simp only [Int.cast_one] at qim
  have cut:=spin_cut_two_embedded_arcs _ u.injective ga' order kn wrap
  refine ⟨⟨P,p₀,p₁,pr,pi⟩,⟨Q,q₀,q₁,qr,qi⟩,?_,?_⟩
  · change range u.curve.map \ (A '' Ioo (-b) b ∪ B '' Ioo (-b) b)=P '' Icc 0 1 ∪ Q '' Icc 0 1
    rw [ga.2.2,shifted.2.2,pim,qim];exact cut.1
  · change Disjoint (P '' Icc 0 1) (Q '' Icc 0 1)
    rw [pim,qim];exact cut.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cut_one_measured_component
#print axioms TwoAxisHelicoid.Paper.spin_cut_two_measured_arcs_on_one_component
