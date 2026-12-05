import TwoAxisHelicoid.MinimalGraphClosedForm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff

/-- Local primitive coordinates agree up to translations.  The global primitive
therefore preserves each holomorphic Gauss germ with no choice of orientation
or additive period at seams. -/
theorem locally_exact_smooth_forms_on_a_convex_open_complex_window_have_one_global_primitive_preserving_all_local_holomorphic_germs
    {Ω:Set ℂ}(op:IsOpen Ω)(conv:Convex ℝ Ω)
    {form:ℂ→ℂ→L[ℝ]ℂ}{g:ℂ→ℂ}
    (germs:∀z∈Ω,∃V A:ℂ→ℂ,AnalyticAt ℂ A (V z) ∧
      ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ V x ∧ HasFDerivAt V (form x) x ∧ g x=A (V x)):
    ∃W:ℂ→ℂ,∀z∈Ω,ContDiffAt ℝ ∞ W z ∧ HasFDerivAt W (form z) z ∧
      ∃A:ℂ→ℂ,AnalyticAt ℂ A (W z) ∧ g =ᶠ[𝓝 z] A ∘ W:=by
  have exactness (z:ℂ)(hz:z∈Ω):∃V:ℂ→ℂ,ContDiffAt ℝ ∞ V z ∧ fderiv ℝ V=ᶠ[𝓝 z] form:=by
    obtain ⟨V,_,_,ne⟩:=germs z hz
    exact ⟨V,ne.self_of_nhds.1,ne.mono fun x hx=>hx.2.1.fderiv⟩
  obtain ⟨W,primitive⟩:=conv.exists_forall_hasFDerivAt_of_fderiv_symmetric («ω»:=form) op (by
    intro z hz
    obtain ⟨V,sm,eq⟩:=exactness z hz
    exact (((sm.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).congr_of_eventuallyEq eq.symm).differentiableWithinAt)
    (by
      intro z hz x y
      obtain ⟨V,sm,eq⟩:=exactness z hz
      rw [←eq.fderiv_eq]
      exact (sm.isSymmSndFDerivAt (by simp)).eq x y)
  refine ⟨W,fun z hz=>?_⟩
  obtain ⟨V,A,an,ne⟩:=germs z hz
  obtain ⟨r,rp,ins⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hz) ne)
  let c:=W z-V z
  have const (x:ℂ)(hx:x∈ball z r):HasFDerivAt (fun y=>V y+c) (form x) x:=(ins hx).2.2.1.add_const c
  have agree:EqOn W (fun y=>V y+c) (ball z r):=
    isOpen_ball.eqOn_of_fderiv_eq (convex_ball z r).isPreconnected
      (fun x hx=>(primitive x (ins hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx=>(const x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>(primitive x (ins hx).1).fderiv.trans (const x hx).fderiv.symm)
      (mem_ball_self rp) (by dsimp [c];abel)
  have eq:W=ᶠ[𝓝 z] (fun y=>V y+c):=by filter_upwards [ball_mem_nhds z rp] with x hx;exact agree hx
  have vz:W z-c=V z:=by dsimp [c];abel
  refine ⟨(ne.self_of_nhds.1.add contDiffAt_const).congr_of_eventuallyEq eq,primitive z hz,fun w=>A (w-c),?_,?_⟩
  · have base:AnalyticAt ℂ A (W z-c):=by rwa [vz]
    have diff:AnalyticAt ℂ (fun w:ℂ=>w-c) (W z):=analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (f:=fun w:ℂ=>w-c) (x:=W z) base diff
  · filter_upwards [eq,ne] with x ex near
    change g x=A (W x-c)
    rw [ex,add_sub_cancel_right,near.2.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_exact_smooth_forms_on_a_convex_open_complex_window_have_one_global_primitive_preserving_all_local_holomorphic_germs
