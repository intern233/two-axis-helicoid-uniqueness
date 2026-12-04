import TwoAxisHelicoid.PaperSpinSurfaceChartMotion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_diffeos_move_nearby_fixing_point {x p:Y} (ne:x≠p):
    ∀ᶠ y in 𝓝 x,∃F:Y ≃ₘ^∞⟮P,P⟯ Y,F p=p ∧ F x=y:=by
  let c:=chartAt ℂ x
  let a:=c x
  have xs:x∈c.source:=mem_chart_source ℂ x
  have atg:a∈c.target:=c.map_source xs
  have av:c.symm a≠p:=by rw [c.left_inv xs];exact ne
  have W:c.target ∩ c.symm ⁻¹' {p}ᶜ∈𝓝 a:=inter_mem (c.open_target.mem_nhds atg)
    ((c.symm.continuousAt atg) (isClosed_singleton.isOpen_compl.mem_nhds av))
  obtain ⟨r,rp,contain⟩:=Metric.nhds_basis_closedBall.mem_iff.mp W
  filter_upwards [c.open_source.mem_nhds xs,(c.continuousAt xs) (ball_mem_nhds a (show 0<r/4 by linarith))] with y ys near
  let b:=c y
  let m:ℂ:=a+(b-a)/2
  have close:‖b-a‖<r/4:=by simpa only [Metric.mem_ball,dist_eq_norm] using (show b∈ball a (r/4) from near)
  have dm:‖m-a‖=‖b-a‖/2:=by dsimp only [m];rw [add_sub_cancel_left,norm_div];norm_num
  have Ksub:closedBall m (r/2)⊆closedBall a r:=by
    intro z hz
    have hm:dist m a=‖b-a‖/2:=by rwa [dist_eq_norm]
    exact mem_closedBall.mpr (by linarith [dist_triangle z m a,mem_closedBall.mp hz,hm])
  obtain ⟨D,flip,fix,_⟩:=spin_small_half_turn m (show 0<r/2 by linarith)
  have dfix (z:ℂ) (hz:z∉closedBall m (r/2)):D z=z:=fix z (by rw [←dist_eq_norm];exact (lt_of_not_ge hz).le)
  obtain ⟨F,form,still⟩:=spin_extend_chart_diffeomorphism x D (closedBall m (r/2)) (isCompact_closedBall _ _) (Ksub.trans (contain.trans inter_subset_left)) dfix
  refine ⟨F,still p ?_,?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact (contain (Ksub hz)).2 rfl
  · rw [form x xs]
    have ha:‖a-m‖≤r/2/2:=by rw [norm_sub_rev,dm];linarith
    have atX:D (c x)=b:=by rw [show c x=a from rfl,flip a ha];dsimp [m];ring
    rw [atX,c.left_inv ys]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_diffeos_move_nearby_fixing_point
