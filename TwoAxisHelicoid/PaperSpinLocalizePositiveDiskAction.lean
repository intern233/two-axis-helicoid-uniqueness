import TwoAxisHelicoid.PaperSpinDiskNeighborhoodMargin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_localize_positive_disk_action (C:SpinParamDisk SpinRiemannSphere) {r:ℝ} (rp:0<r) (room:r<C.radius)
    (F:SpinSphereDiffeomorphism) (pos:0<LinearMap.det (mfderiv Rp Rp F C.center).toLinearMap)
    {U:Set SpinRiemannSphere} (op:IsOpen U) (conn:IsPreconnected U)
    (sub:C.disk r⊆U) (map:MapsTo F (C.disk r) U):
    ∃H:SpinSphereDiffeomorphism,(∀p∈C.disk r,(H:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] F) ∧
      ∀p∉U,(H:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] id:=by
  have both:C.disk r⊆U∩F ⁻¹' U:=fun x h=>⟨sub h,map h⟩
  obtain ⟨a,ra,ar,step⟩:=C.enlarged_inside_open rp room (op.inter (op.preimage F.continuous)) both
  let D:=C.shrinkDisk (rp.trans ra) ar.le
  let P:=F.symm.toPartialDiffeomorph.trans C.chart
  have jac:0<LinearMap.det (mfderiv Rp Rp P.symm 0).toLinearMap:=by
    change 0<LinearMap.det (mfderiv Rp Rp ((F:SpinRiemannSphere→SpinRiemannSphere) ∘ C.chart.symm) 0).toLinearMap
    rw [spinPlaneDet_comp (0:ℂ) (F.contMDiff.mdifferentiable (by simp) _) ((C.inverse_smooth C.zero_target).mdifferentiableAt (by simp))]
    exact mul_pos pos C.orientation
  let E:SpinParamDisk SpinRiemannSphere:=⟨P,a,rp.trans ra,fun z h=>⟨C.domain (closedBall_subset_closedBall ar.le h),mem_univ _⟩,jac⟩
  have di:D.disk D.radius⊆U:=fun x h=>(step h).1
  have ei:E.disk E.radius⊆U:=by rintro _ ⟨z,hz,rfl⟩;exact (step (mem_image_of_mem C.chart.symm hz)).2
  obtain ⟨H,_,b,_,_,_,br,act,_,off⟩:=spin_oriented_disk_matching U op conn (fun _:Unit=>D) (fun _=>E) (fun _=>r)
    (fun _=>rp) (fun _=>ra) (fun _=>ra) (fun _=>di) (fun _=>ei) (fun i j ne=>False.elim (ne (Subsingleton.elim i j))) (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
  refine ⟨H,C.disk_germs_from_parameters (br ()).1 ((br ()).2.1.le.trans ar.le) (fun z nz=>act () z nz),off⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_localize_positive_disk_action
