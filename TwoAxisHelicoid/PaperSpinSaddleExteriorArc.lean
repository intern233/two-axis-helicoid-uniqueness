import TwoAxisHelicoid.PaperSpinCyclicArcOrdering
import TwoAxisHelicoid.PaperSpinSaddleInteriorArcs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_exterior_arc_with_actual_collars (u:SpinEmbeddedCircle Y)
    {g k:ℝ→ℝ} {A B:ℝ→Y} {a:ℝ} (ap:0<a)
    (g₀:∀t∈Icc (-(4*a)) (4*a),u.curve.map (g t:OrientationCircle)=A t)
    (k₁:∀t∈Icc (-(4*a)) (4*a),u.curve.map (k t:OrientationCircle)=B t)
    (pg:∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ g t ∧ 0<deriv g t)
    (pk:∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ k t ∧ 0<deriv k t)
    (n m:ℤ) (order:g (3*a)+(n:ℝ)<k (-(3*a))+(m:ℝ)) (short:k (-(3*a))+(m:ℝ)<g (3*a)+(n:ℝ)+1) :
    ∃P:ℝ→Y,P=ᶠ[𝓝 0] (fun t=>A (3*a+t)) ∧ P=ᶠ[𝓝 1] (fun t=>B (-(3*a)+(t-1))) ∧
      (∀t∈Icc 0 1,SmoothRegularSurfaceGerm P t) ∧ InjOn P (Icc 0 1) ∧
      P '' Icc 0 1=circleRealParameter u.curve.map '' Icc (g (3*a)+n) (k (-(3*a))+m) := by
  let s (t:ℝ):=3*a+t
  let z (t:ℝ):= -(3*a)+(t-1)
  let f (t:ℝ):=g (s t)+(n:ℝ)
  let h (t:ℝ):=k (z t)+(m:ℝ)
  have ss:ContDiff ℝ ∞ s:=contDiff_const.add contDiff_id
  have sz:ContDiff ℝ ∞ z:=contDiff_const.add (contDiff_id.sub contDiff_const)
  have ds (t:ℝ):HasDerivAt s 1 t:=(hasDerivAt_id t).const_add _
  have dz (t:ℝ):HasDerivAt z 1 t:=((hasDerivAt_id t).sub_const _).const_add _
  have at₀:s 0=3*a:=by simp [s]
  have at₁:z 1= -(3*a):=by simp [z]
  have near₀:∀ᶠ t in 𝓝 0,s t∈Ioo (-(4*a)) (4*a):=
    ss.continuous.continuousAt (Ioo_mem_nhds (by rw [at₀];linarith) (by rw [at₀];linarith))
  have near₁:∀ᶠ t in 𝓝 1,z t∈Ioo (-(4*a)) (4*a):=
    sz.continuous.continuousAt (Ioo_mem_nhds (by rw [at₁];linarith) (by rw [at₁];linarith))
  have gf:∀ᶠ t in 𝓝 0,ContDiffAt ℝ ∞ f t ∧ 0<deriv f t:=by
    filter_upwards [near₀] with t ht
    obtain ⟨sm,dp⟩:=pg _ ht
    have d:HasDerivAt f (deriv g (s t)*1) t:=((sm.differentiableAt (by simp)).hasDerivAt.comp t (ds t)).add_const _
    exact ⟨(sm.comp t ss.contDiffAt).add contDiffAt_const,d.deriv ▸ by simpa only [mul_one] using dp⟩
  have kh:∀ᶠ t in 𝓝 1,ContDiffAt ℝ ∞ h t ∧ 0<deriv h t:=by
    filter_upwards [near₁] with t ht
    obtain ⟨sm,dp⟩:=pk _ ht
    have d:HasDerivAt h (deriv k (z t)*1) t:=((sm.differentiableAt (by simp)).hasDerivAt.comp t (dz t)).add_const _
    exact ⟨(sm.comp t sz.contDiffAt).add contDiffAt_const,d.deriv ▸ by simpa only [mul_one] using dp⟩
  have p:f 0=g (3*a)+n:=congrArg (fun x=>g x+n) at₀
  have q:h 1=k (-(3*a))+m:=congrArg (fun x=>k x+m) at₁
  obtain ⟨P,P₀,P₁,reg,inj,img⟩:=spin_interpolate_embedded_exterior_arc u (by simpa only [p,q] using order:f 0<h 1) (by simpa only [p,q] using short) gf kh
  refine ⟨P,P₀.trans ?_,P₁.trans ?_,reg,inj,by rwa [p,q] at img⟩
  · filter_upwards [near₀] with t ht
    exact (congrArg u.curve.map (spin_parameter_int_shift (g (s t)) n)).trans (g₀ _ ⟨ht.1.le,ht.2.le⟩)
  · filter_upwards [near₁] with t ht
    exact (congrArg u.curve.map (spin_parameter_int_shift (k (z t)) m)).trans (k₁ _ ⟨ht.1.le,ht.2.le⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_exterior_arc_with_actual_collars
