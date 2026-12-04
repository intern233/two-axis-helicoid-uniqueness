import TwoAxisHelicoid.PaperSpinHandleSideExchange
import TwoAxisHelicoid.PaperSpinMatchAllSphereHoles
import TwoAxisHelicoid.PaperSpinTwoAnnularSeamExtension
import TwoAxisHelicoid.PaperSpinHandleChartSigns
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
variable (P:SpinSphereHandlePresentation Y H) (Q:SpinSphereHandlePresentation Z H)

theorem transition_domain (h:H) (b:Bool): (P.arm h).circle b⊆(P.seamTransition h).source:=by
  intro z hz
  exact ⟨P.armTarget h ((P.arm h).circle_inside b hz),spinPiece_inside _ _ P.centerTarget (P.center_read_on_arm h b hz).1⟩

theorem one_arm_endpoint (F:SpinSphereDiffeomorphism) (Hf:SpinBlockMatching P.center Q.center F) (h:H) (b:Bool):
    ∃K:SpinSphereDiffeomorphism,
       K '' ((P.arm h).disk b).disk ((P.arm h).cut b)=((Q.arm h).disk b).disk ((Q.arm h).cut b) ∧
       K '' (P.arm h).circle b=(Q.arm h).circle b ∧
       ∀z∈(P.arm h).circle b,(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 z] P.armComparison Q F h:=by
  obtain ⟨S,se,sd,sc⟩:=P.seam_exchange_diffeomorphism h b
  obtain ⟨T,te,td,tc⟩:=Q.seam_exchange_diffeomorphism h b
  let K:=S.trans (F.trans T.symm)
  have comp (U:Set SpinRiemannSphere):K '' U=T.symm '' (F '' (S '' U)):=by rw [image_image,image_image];rfl
  have rev (U:Set SpinRiemannSphere):T.symm '' (T '' U)=U:=by
    rw [image_image];exact (Set.EqOn.image_eq (fun z _=>T.symm_apply_apply z)).trans (image_id _)
  refine ⟨K,?_,?_,?_⟩
  · rw [comp,sd,show F '' (P.center.openHole (h,b))ᶜ=(F '' P.center.openHole (h,b))ᶜ from F.toEquiv.image_compl _,Hf.opens,←td,rev]
  · rw [comp,sc,Hf.circles,←tc,rev]
  · intro z hz
    have sz:S z∈P.center.circle (h,b):=sc ▸ mem_image_of_mem S hz
    have fz:F (S z)∈Q.center.circle (h,b):=Hf.circles (h,b) ▸ mem_image_of_mem F sz
    have qz:T.symm (F (S z))∈(Q.arm h).circle b:=by
      rw [←tc] at fz
      obtain ⟨u,hu,e⟩:=fz
      simpa only [←e,T.symm_apply_apply] using hu
    have inv: (T.symm:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 (F (S z))] (Q.seamTransition h).symm:=by
      have e:=spin_equal_chart_germs_inverse T.toPartialDiffeomorph (Q.seamTransition h) (mem_univ _) (Q.transition_domain h b qz) (te _ qz)
      change (T.symm:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 (T (T.symm (F (S z))))] (Q.seamTransition h).symm at e
      rwa [T.apply_symm_apply] at e
    have cont:ContinuousAt (fun w=>F (S w)) z:=F.continuous.continuousAt.comp S.continuous.continuousAt
    filter_upwards [se z hz,cont inv] with u left right
    change T.symm (F (S u))=(Q.seamTransition h).symm (F ((P.seamTransition h) u))
    rw [←left];exact right

theorem full_arm_endpoint [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] [Finite H]
    (F:SpinSphereDiffeomorphism) (Hf:SpinBlockMatching P.center Q.center F) (h:H):
    ∃K:SpinSphereDiffeomorphism,SpinBlockMatching (P.arm h) (Q.arm h) K ∧
       ∀b,∀z∈(P.arm h).circle b,(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 z] P.armComparison Q F h:=by
  have one:=P.one_arm_endpoint Q F Hf h
  let T:=P.armComparison Q F h
  obtain ⟨K,disks,eq⟩:=spin_two_compatible_disk_extensions (P.arm h) (Q.arm h) (fun _=>T)
    (fun b=>let ⟨L,ld,_,le⟩:=one b;⟨L,ld,le⟩) (P.armComparison_sign Q F h (fun b=>Hf.circles (h,b)))
  refine ⟨K,⟨disks,?_⟩,eq⟩
  intro b
  obtain ⟨L,_,lc,le⟩:=one b
  exact (Set.EqOn.image_eq (fun z hz=>((eq b z hz).trans (le z hz).symm).self_of_nhds)).trans lc
end TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.full_arm_endpoint
