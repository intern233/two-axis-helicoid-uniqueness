import TwoAxisHelicoid.PaperEveryTransverseMaterialLiftOfOneProjectedCircleHasUniformTruePhysicalSpeedOverOneFullTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval
theorem a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(un:‖n‖=1)(γ:C(unitInterval,s.carrier)){C:ℝ}:
    let V:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection un
    (∀u t:unitInterval,dist (P (V (γ u))) (P (V (γ t)))≤C*dist u t) →
    (∀t,1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position (γ t))))|) →
    ∀u t:unitInterval,dist (V (γ u)) (V (γ t))≤(4*C)*dist u t:=by
  intro V P speed dot
  let G:=P ∘ V
  let Y:=V ∘ γ
  have cG:Continuous G:=P.continuous.comp ((continuous_const_smul a).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))
  have cont:=γ.continuous
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have near(t:unitInterval):∀ᶠ u in 𝓝 t,dist (Y u) (Y t)≤(4*C)*dist u t:=by
    let q:=γ t
    have charts:=scaled_original_surface_smooth_normal_chart s orth ap q
    obtain ⟨r,rp,D,agree⟩:=(transverse_physical_chart_has_bounded_inverse V P (chartAt ℂ q) (mem_chart_source ℂ q) isOpen_univ
      (mem_univ q) (C:=1+1/(1/2:ℝ)) (by norm_num) (charts.1.of_le (by simp)) charts.2.1
      (fun v=>uniform_transverse_tangent_projection_bound un (unit q) (δ:=1/2) (by norm_num) (dot t) _ (charts.2.2 v))).2
    have nb:∀ᶠ u in 𝓝 t,G (γ u)∈ball (G q) r:=((cG.comp cont).tendsto t).eventually (ball_mem_nhds _ rp)
    filter_upwards [cont.continuousAt.eventually agree,nb] with u eq hu
    have bound:=D.speed (G (γ u)) hu (G q) (mem_ball_self rp)
    change D.sectionMap (G (γ u))=γ u at eq
    rw [eq,D.center] at bound
    change dist (Y u) (Y t)≤(1+1/(1/2:ℝ)+1)*dist (G (γ u)) (G (γ t)) at bound
    norm_num at bound
    exact bound.trans (by simpa only [G,Function.comp_apply,mul_assoc] using mul_le_mul_of_nonneg_left (speed u t) (by norm_num : 0≤(4:ℝ)))
  exact unit_interval_centered_speed_bounds_control_every_pair Y near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed
