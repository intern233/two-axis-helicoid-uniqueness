import TwoAxisHelicoid.PaperSpinLocalTwoPointAction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem spin_move_second_point_into_neighborhood (p q:Y) (U:Set Y) (ou:IsOpen U) (pu:p∈U):
    ∃F:Y ≃ₘ^∞⟮P,P⟯ Y,F p=p ∧ F q∈U:=by
  let S:Set Y:={y|∃F:Y ≃ₘ^∞⟮P,P⟯ Y,F p=p ∧ F y∈U}
  have basic:U⊆S:=fun y hy=>⟨Diffeomorph.refl P Y ∞,rfl,hy⟩
  have op:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨F,fixed,hit⟩
    filter_upwards [F.continuous.continuousAt (ou.mem_nhds hit)] with z hz
    exact ⟨F,fixed,hz⟩
  have opC:IsOpen Sᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y out
    have ne:y≠p:=fun eq=>out (eq ▸ basic pu)
    filter_upwards [spin_diffeos_move_nearby_fixing_point ne] with z ⟨G,gp,toZ⟩
    rintro ⟨F,fp,fz⟩
    exact out ⟨G.trans F,by change F (G p)=p;rw [gp,fp],by change F (G y)∈U;rw [toZ];exact fz⟩
  have all:S=univ:=(show IsClopen S from ⟨isOpen_compl_iff.mp opC,op⟩).eq_univ ⟨p,basic pu⟩
  change q∈S
  rw [all]
  exact mem_univ q

theorem spin_two_points_in_smooth_round_chart (p q:Y):
    ∃ (e:OpenPartialHomeomorph Y ℂ) (a:ℂ) (r:ℝ),0<r ∧ closedBall a (3*r)⊆e.target ∧
      p∈e.source ∧ q∈e.source ∧ e p=a ∧ ‖e q-a‖<r ∧
      (∀x∈e.source,ContMDiffAt P P ∞ e x) ∧ (∀z∈e.target,ContMDiffAt P P ∞ e.symm z):=by
  let c:=chartAt ℂ p
  let a:=c p
  have ps:p∈c.source:=mem_chart_source ℂ _
  obtain ⟨s,sp,inside⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds (c.map_source ps))
  let r:=s/4
  have rp:0<r:=div_pos sp (by norm_num)
  let U:=c.source ∩ c ⁻¹' ball a r
  have ou:IsOpen U:=c.isOpen_inter_preimage isOpen_ball
  have pu:p∈U:=⟨ps,mem_ball_self rp⟩
  obtain ⟨F,fp,fq⟩:=spin_move_second_point_into_neighborhood p q U ou pu
  let e:=F.toHomeomorph.toOpenPartialHomeomorph.trans c
  have ps':p∈e.source:=⟨mem_univ _,by change F p∈c.source;rw [fp];exact ps⟩
  refine ⟨e,a,r,rp,?_,ps',⟨mem_univ _,fq.1⟩,by change c (F p)=c p;rw [fp],?_,?_,?_⟩
  · intro z hz
    exact ⟨inside (closedBall_subset_closedBall (by dsimp [r];linarith) hz),mem_univ _⟩
  · rw [←dist_eq_norm];exact fq.2
  · intro x hx
    exact (smoothSurfaceChart_at p hx.2).comp x F.contMDiff.contMDiffAt
  · intro z hz
    exact F.symm.contMDiff.contMDiffAt.comp z (smoothSurfaceChartInverse_at p hz.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_two_points_in_smooth_round_chart
