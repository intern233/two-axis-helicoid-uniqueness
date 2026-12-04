import TwoAxisHelicoid.PaperSpinFiniteParametrizedDiskMatching
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

omit [T2Space Y] in
theorem SpinParamDisk.matching_germ_implies_positive (c d:SpinParamDisk Y) (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y)
    (eq:((H:Y→Y) ∘ c.chart.symm)=ᶠ[𝓝 (0:ℂ)] d.chart.symm):
    ∀y,0<LinearMap.det (mfderiv Rp Rp H y).toLinearMap:=by
  let F:SpinPlaneLinear:=mfderiv Rp Rp H c.center
  let C:SpinPlaneLinear:=mfderiv Rp Rp c.chart.symm (0:ℂ)
  let D:SpinPlaneLinear:=mfderiv Rp Rp d.chart.symm (0:ℂ)
  have chain:=mfderiv_comp (0:ℂ) (H.contMDiff.mdifferentiable (by simp) (c.chart.symm (0:ℂ)))
    ((c.inverse_smooth c.zero_target).mdifferentiableAt (by simp))
  have same:=eq.mfderiv_eq (I:=Rp) (I':=Rp)
  have lin:F.toLinearMap.comp C.toLinearMap=D.toLinearMap:=by
    ext v
    have r:=congrArg (fun (A:SpinPlaneLinear)=>A v) (chain.symm.trans same)
    exact r
  have det:=congrArg LinearMap.det lin
  rw [LinearMap.det_comp] at det
  have cc:0<LinearMap.det C.toLinearMap:=c.orientation
  have dd:0<LinearMap.det D.toLinearMap:=d.orientation
  have pp:0<LinearMap.det F.toLinearMap:=lt_of_not_ge (fun h=>by have n:=mul_nonpos_of_nonpos_of_nonneg h cc.le;linarith)
  rcases spinMark_orientation_constant H with yes|no
  · exact yes
  · exact False.elim ((no c.center).not_gt pp)

variable {ι:Type*} [Fintype ι]

/-- Positively oriented parametrization matching, with compactly supported
ambient diffeomorphism. Any previously chosen holes outside U are fixed
pointwise, including their neighborhoods wherever those avoid the support. -/
theorem spin_oriented_disk_matching (U:Set Y) (op:IsOpen U) (conn:IsPreconnected U)
    (c d:ι→SpinParamDisk Y) (a:ι→ℝ) (ap:∀i,0<a i) (ac:∀i,a i<(c i).radius) (ad:∀i,a i<(d i).radius)
    (insideC:∀i,(c i).disk (c i).radius⊆U) (insideD:∀i,(d i).disk (d i).radius⊆U)
    (disC:∀i j,i≠j→Disjoint ((c i).disk (c i).radius) ((c j).disk (c j).radius))
    (disD:∀i j,i≠j→Disjoint ((d i).disk (d i).radius) ((d j).disk (d j).radius)):
    ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y) (b:ι→ℝ),IsCompact K ∧ K⊆U ∧
      (∀y,0<LinearMap.det (mfderiv Rp Rp H y).toLinearMap) ∧
      (∀i,a i<b i ∧ b i<(c i).radius ∧ b i<(d i).radius) ∧
      (∀i z,‖z‖≤b i→H ((c i).chart.symm z)=(d i).chart.symm z) ∧
      (∀x∉K,H x=x) ∧ (∀x∉U,(H:Y→Y)=ᶠ[𝓝 x] id):=by
  classical
  by_cases empty:IsEmpty ι
  · let :=empty
    let H:=Diffeomorph.refl Rp Y ∞
    refine ⟨H,∅,fun _=>0,isCompact_empty,empty_subset _,?_,fun i=>isEmptyElim i,fun i=>isEmptyElim i,fun _ _=>rfl,fun _ _=>Filter.EventuallyEq.rfl⟩
    exact spin_fixed_germ_diffeomorphism_positive H (Classical.choice inferInstance) Filter.EventuallyEq.rfl
  · obtain ⟨i⟩:=not_isEmpty_iff.mp empty
    obtain ⟨H,K,b,kc,ku,margin,act,off⟩:=spin_finite_parametrized_disk_matching U op conn c d a ap ac ad insideC insideD disC disD
    have eq:((H:Y→Y) ∘ (c i).chart.symm)=ᶠ[𝓝 (0:ℂ)] (d i).chart.symm:=by
      filter_upwards [closedBall_mem_nhds (0:ℂ) ((ap i).trans (margin i).1)] with z hz
      exact act i z (by simpa only [mem_closedBall,dist_zero_right] using hz)
    refine ⟨H,K,b,kc,ku,(c i).matching_germ_implies_positive (d i) H eq,margin,act,off,?_⟩
    intro x outside
    exact Filter.Eventually.mono (kc.isClosed.isOpen_compl.mem_nhds (fun k=>outside (ku k))) (fun z hz=>off z hz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_oriented_disk_matching
