import TwoAxisHelicoid.PaperAUniformTimeSubdivisionGluesLocalHeightControlledLiftsForArbitraryIndexedPhysicalPaths
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval
/-- At fixed positive relative distance from the axis, every compact
family of projected paths through the same initial point lifts jointly.
Its initial point can be any sufficiently low and distant material sheet. -/
theorem compact_projected_path_families_lift_jointly_from_each_low_distant_material_point
    {M K:Type*}[TopologicalSpace M][T2Space M][PseudoMetricSpace K][CompactSpace K]
    (P:M→ℂ)(h:M→ℝ){U:Set M}(uo:IsOpen U)(loc:IsLocalHomeomorphOn P U)
    (regular:∃R>0,∀q:M,R≤‖P q‖→|h q|≤‖P q‖→q∈U)
    (disks:∀η>0,∃R>0,∀q:M,R≤‖P q‖→|h q|≤‖P q‖→
      ∃F:ℂ→M,F 0=q ∧ ContinuousOn F (ball 0 (‖P q‖/32)) ∧
        ∀v∈ball (0:ℂ) (‖P q‖/32),P (F v)=v+P q ∧ |h (F v)-h q|≤η*‖v‖)
    (β:C(unitInterval×K,ℂ)){d:ℝ}(dp:0<d)(initial:∀w:K,β (0,w)=1)(away:∀t w,d≤‖β (t,w)‖):
    ∃B>0,∀p:M,B≤‖P p‖→|h p|≤(d/4)*‖P p‖→
      ∃G:C(unitInterval×K,M),(∀w,G (0,w)=p) ∧ ∀t w,
        P (G (t,w))=β (t,w)*P p ∧ |h (G (t,w))|≤d*‖P p‖ ∧ G (t,w)∈U:=by
  obtain ⟨ρ,rp,near⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous β.continuous) (d/32) (by positivity)
  obtain ⟨n,np,chain⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths (ContinuousMap.id unitInterval) rp
  let η:=1/((n:ℝ)+1)
  have ep:0<η:=by dsimp [η];positivity
  have small:(n:ℝ)*η≤1:=by
    have e:((n:ℝ)+1)*η=1:=by dsimp [η];field_simp
    linarith only [ep,e,show ((n:ℝ)+1)*η=(n:ℝ)*η+η by ring]
  obtain ⟨R,rr,localDisk⟩:=disks η ep
  obtain ⟨T,tt,reg⟩:=regular
  let B:=max R T/d
  have bp:0<B:=div_pos (rr.trans_le (le_max_left _ _)) dp
  refine ⟨B,bp,?_⟩
  intro p far low
  let r:=‖P p‖
  have pr:0<r:=bp.trans_le far
  have big:max R T≤d*r:=by
    rw [mul_comm];exact (div_le_iff₀ dp).mp far
  let δ:=η*(d*r/4)
  have delta:0≤δ:=by dsimp [δ];positivity
  have budget:(n:ℝ)*δ≤d*r/4:=by
    dsimp [δ];rw [←mul_assoc];simpa only [one_mul] using mul_le_mul_of_nonneg_right small (by positivity : 0≤d*r/4)
  have control(q:M)(err:|h q-h p|≤(n:ℝ)*δ):|h q|≤d*r:=by
    have tri:=abs_add_le (h q-h p) (h p)
    rw [sub_add_cancel] at tri
    linarith only [low,budget,err,tri,mul_pos dp pr,show (d/4)*r=d*r/4 by ring]
  let b:C(unitInterval×K,ℂ):=⟨fun z=>β z*P p,β.continuous.mul continuous_const⟩
  let C:=fun (_:K)(_t:unitInterval)(q:M)=>|h q|≤d*r
  have lifts(w:K):∃γ:C(unitInterval,M),γ 0=p ∧ ∀t:unitInterval,γ t∈U ∧ P (γ t)=b (t,w) ∧ C w t (γ t):=by
    let rel:=fun (t:unitInterval)(q:M)=>P q=β (t,w)*P p
    have base:rel 0 p:=by simp [rel,initial]
    have size(t:unitInterval)(q:M)(eq:rel t q):d*r≤‖P q‖:=by
      change P q=β (t,w)*P p at eq
      rw [eq,norm_mul];exact mul_le_mul_of_nonneg_right (away t w) pr.le
    obtain ⟨γ,start,good⟩:=chain rel h p delta base (by
      intro t q qt cost
      have lb:=size t q qt
      obtain ⟨F,center,fc,chart⟩:=localDisk q (((le_max_left _ _).trans big).trans lb) ((control q cost).trans lb)
      let v:=fun j:unitInterval=>(β (j,w)-β (t,w))*P p
      have vc:Continuous v:=( (β.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).mul continuous_const
      have stepDist(j:unitInterval)(close:dist j t<ρ):‖v j‖<(d/32)*r:=by
        have nearPair:dist (j,w) (t,w)<ρ:=by simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using close
        have val:=near nearPair
        change ‖(β (j,w)-β (t,w))*P p‖<_
        rw [norm_mul,←dist_eq_norm]
        exact mul_lt_mul_of_pos_right val pr
      have inside(j:unitInterval)(close:dist j t<ρ):v j∈ball 0 (‖P q‖/32):=by
        apply mem_ball_zero_iff.mpr
        exact (stepDist j close).trans_le (by linarith only [lb,show (d/32)*r=d*r/32 by ring])
      refine ⟨F ∘ v,fc.comp vc.continuousOn (fun j hj=>inside j hj),?_,?_⟩
      · simpa only [Function.comp_apply,v,sub_self,zero_mul] using center
      intro j close
      obtain ⟨proj,err⟩:=chart _ (inside j close)
      refine ⟨?_,err.trans (mul_le_mul_of_nonneg_left (le_of_lt (by linarith only [stepDist j close,mul_pos dp pr,show (d/32)*r=d*r/32 by ring] : ‖v j‖<d*r/4)) ep.le)⟩
      change P (F (v j))=β (j,w)*P p
      rw [proj,show P q=β (t,w)*P p from qt]
      dsimp [v];ring)
    refine ⟨γ,start,?_⟩
    intro t
    obtain ⟨eq,bd⟩:=good t
    have lb:=size t _ eq
    exact ⟨reg _ (((le_max_right _ _).trans big).trans lb) ((control _ bd).trans lb),eq,control _ bd⟩
  obtain ⟨G,start,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family P uo loc b (fun _=>p) continuous_const C lifts
  exact ⟨G,start,fun t w=>⟨(all t w).2.1,(all t w).2.2,(all t w).1⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_projected_path_families_lift_jointly_from_each_low_distant_material_point
