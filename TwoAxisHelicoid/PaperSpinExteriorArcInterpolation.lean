import TwoAxisHelicoid.PaperSpinIncreasingArcJoin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_interpolate_embedded_exterior_arc (u:SpinEmbeddedCircle Y) {f g:ℝ→ℝ}
    (order:f 0<g 1) (short:g 1<f 0+1)
    (hf:∀ᶠ t in 𝓝 0,ContDiffAt ℝ ∞ f t ∧ 0<deriv f t)
    (hg:∀ᶠ t in 𝓝 1,ContDiffAt ℝ ∞ g t ∧ 0<deriv g t) :
    ∃P:ℝ→Y,P=ᶠ[𝓝 0] circleRealParameter u.curve.map ∘ f ∧
      P=ᶠ[𝓝 1] circleRealParameter u.curve.map ∘ g ∧
      (∀t∈Icc 0 1,SmoothRegularSurfaceGerm P t) ∧ InjOn P (Icc 0 1) ∧
      P '' Icc 0 1 = circleRealParameter u.curve.map '' Icc (f 0) (g 1) := by
  obtain ⟨H,eq₀,eq₁,jet,mon⟩:=spin_join_increasing_parameter_germs order hf hg
  let U:=circleRealParameter u.curve.map
  have h₀:=eq₀.self_of_nhds
  have h₁:=eq₁.self_of_nhds
  have ends: (0:ℝ)≤1 := by norm_num
  have bounds {t:ℝ} (ht:t∈Icc 0 1):H t∈Icc (f 0) (g 1):= by
    rw [←h₀,←h₁]
    exact ⟨mon.monotoneOn (left_mem_Icc.mpr ends) ht ht.1,mon.monotoneOn ht (right_mem_Icc.mpr ends) ht.2⟩
  have image:H '' Icc 0 1=Icc (f 0) (g 1):=by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩;exact bounds ht
    · rw [←h₀,←h₁]
      exact intermediate_value_Icc ends (fun t ht=>(jet t ht).1.continuousAt.continuousWithinAt)
  refine ⟨U ∘ H,eq₀.fun_comp U,eq₁.fun_comp U,?_,?_,?_⟩
  · intro t ht
    have original:SmoothRegularSurfaceGerm U (H t):=⟨u.smooth _,u.curve.regular _⟩
    exact original.reparam (jet t ht).1 (jet t ht).2.ne'
  · intro x hx y hy eq
    apply mon.injOn hx hy
    have he:(H x:OrientationCircle)=H y:=u.injective eq
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=f 0) (p:=1) _ _).mp he
    · exact ⟨(bounds hx).1,(bounds hx).2.trans_lt short⟩
    · exact ⟨(bounds hy).1,(bounds hy).2.trans_lt short⟩
  · rw [Set.image_comp,image]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_interpolate_embedded_exterior_arc
