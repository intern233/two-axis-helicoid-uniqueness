import TwoAxisHelicoid.PaperEveryClosedOriginalTrackInAnOffOriginScaledBallHasAGenuineMaterialDiskWithTheExactSameBoundary
import TwoAxisHelicoid.PaperUniformEndDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter
open scoped Topology OnePoint
/-- A prescribed simple rim in a chart of the one-point compactification cuts off a
relatively compact side of the material surface. When it does not separate the end
from the fixed core, that side carries an actual filling of the prescribed rim. -/
theorem a_one_point_chart_filling_of_a_material_circle_selects_a_compact_side_containing_the_core_or_the_actual_parameter_disk
    {M:Type*}[TopologicalSpace M][T2Space M][LocallyCompactSpace M]
    (core:M)(g:ℂ→OnePoint M)(ge:IsOpenEmbedding g)(outside:(core:OnePoint M)∉range g)
    (γ:sphere (0:ℂ) 1→M)(rim:∀t:sphere (0:ℂ) 1,g t=(γ t:OnePoint M)):
    ∃Ω:Set M,IsOpen Ω ∧ IsCompact (closure Ω) ∧ frontier Ω⊆range γ ∧
      (core∈Ω ∨ ∃F:ℂ→M,ContinuousOn F (closedBall 0 1) ∧
        (∀t:sphere (0:ℂ) 1,F t=γ t) ∧ ∀z∈ball (0:ℂ) 1,F z∈Ω):=by
  let O:=g '' ball (0:ℂ) 1
  let K:=g '' closedBall (0:ℂ) 1
  let j:= (OnePoint.some:M→OnePoint M)
  have jo:Continuous j:=OnePoint.continuous_coe
  have op:IsOpen O:=ge.isOpenMap _ isOpen_ball
  have ck:IsClosed K:=((isCompact_closedBall (0:ℂ) 1).image ge.continuous).isClosed
  have sub:O⊆K:=image_mono ball_subset_closedBall
  have boundary {u:OnePoint M}(uk:u∈K)(uo:u∉O):∃t:sphere (0:ℂ) 1,j (γ t)=u:=by
    obtain ⟨z,zc,rfl⟩:=uk
    have zn:‖z‖=1:=le_antisymm (mem_closedBall_zero_iff.mp zc) (le_of_not_gt (fun h=>uo ⟨z,mem_ball_zero_iff.mpr h,rfl⟩))
    let t:sphere (0:ℂ) 1:=⟨z,mem_sphere_zero_iff_norm.mpr zn⟩
    exact ⟨t,(rim t).symm⟩
  by_cases contains:(∞:OnePoint M)∈K
  · have inner:(∞:OnePoint M)∈O:=by
      by_contra off
      obtain ⟨t,e⟩:=boundary contains off
      exact OnePoint.coe_ne_infty (γ t) e
    let Ω:Set M:=j ⁻¹' Kᶜ
    have oo:IsOpen Ω:=ck.isOpen_compl.preimage jo
    have comp:IsCompact (j ⁻¹' Oᶜ):=((OnePoint.isOpen_iff_of_mem' inner).mp op).1
    have incl:closure Ω⊆j ⁻¹' Oᶜ:=closure_minimal (preimage_mono (compl_subset_compl.mpr sub)) comp.isClosed
    refine ⟨Ω,oo,comp.of_isClosed_subset isClosed_closure incl,?_,Or.inl ?_⟩
    · intro q qf
      have qk:j q∈K:=by by_contra e;exact (qf.2) (oo.interior_eq.symm ▸ (show q∈Ω from e))
      obtain ⟨t,eq⟩:=boundary qk (incl (frontier_subset_closure qf))
      exact ⟨t,OnePoint.coe_injective eq⟩
    · rintro ⟨z,_,e⟩
      exact outside ⟨z,e⟩
  · let Ω:Set M:=j ⁻¹' O
    have oo:IsOpen Ω:=op.preimage jo
    have comp:IsCompact (j ⁻¹' K):=by simpa only [j,preimage_compl,compl_compl] using ((OnePoint.isOpen_iff_of_mem' (show (∞:OnePoint M)∈Kᶜ from contains)).mp ck.isOpen_compl).1
    have incl:closure Ω⊆j ⁻¹' K:=closure_minimal (preimage_mono sub) comp.isClosed
    refine ⟨Ω,oo,comp.of_isClosed_subset isClosed_closure incl,?_,Or.inr ?_⟩
    · intro q qf
      have no:q∉Ω:=by rw [←oo.interior_eq];exact qf.2
      obtain ⟨t,eq⟩:=boundary (incl (frontier_subset_closure qf)) no
      exact ⟨t,OnePoint.coe_injective eq⟩
    · let F:=fun z=>(g z).elim core id
      have coe(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):j (F z)=g z:=by
        have ne:g z≠∞:=by intro e;exact contains ⟨z,hz,e⟩
        obtain ⟨m,e⟩:=OnePoint.ne_infty_iff_exists.mp ne
        change (((g z).elim core id:M):OnePoint M)=g z
        rw [←e];rfl
      refine ⟨F,?_,fun t=>OnePoint.coe_injective ((coe t (sphere_subset_closedBall t.property)).trans (rim t)),?_⟩
      · intro z hz
        have atQ:ContinuousAt (fun u:OnePoint M=>u.elim core id) (j (F z)):=OnePoint.continuousAt_coe.mpr continuousAt_id
        rw [coe z hz] at atQ
        exact (atQ.comp ge.continuous.continuousAt).continuousWithinAt
      · intro z hz
        exact ⟨z,hz,(coe z (ball_subset_closedBall hz)).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_one_point_chart_filling_of_a_material_circle_selects_a_compact_side_containing_the_core_or_the_actual_parameter_disk
