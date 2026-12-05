import TwoAxisHelicoid.PaperAnyTwoPointsInOneMaterialUnitSphereComponentInAFlatOriginalShellHaveABoundedLengthPathInTheSameShell
import TwoAxisHelicoid.ComplexCircleTraversal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval
/-- Every continuous material lift of the full normalized projected circle
with transverse original normals has bounded physical speed on one positive
turn. The bound is independent of the scale and the chosen sheet. -/
theorem a_single_transverse_lift_of_the_unit_projection_circle_has_physical_speed_at_most_thirty_two
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){n:E3}(un:‖n‖=1)(g:sphere (0:ℂ) 1→s.carrier)(cg:Continuous g)
    (proj:∀z:sphere (0:ℂ) 1,concentrationPlaneProjection un (a • coordinateToEuclidean (s.position (g z)))=z)
    (dot:∀z:sphere (0:ℂ) 1,1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position (g z))))|):
    let Y:=fun t:unitInterval=>a • coordinateToEuclidean (s.position (g (complexCircleTraversal (t:ℝ))))
    LipschitzWith 32 Y ∧ eVariationOn Y univ≤(32:ℝ≥0∞):=by
  intro Y
  let V:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
  let P:=concentrationPlaneProjection un
  let G:=P ∘ V
  let β:=fun t:unitInterval=>complexCircleTraversal (t:ℝ)
  let γ:=g ∘ β
  have cont:Continuous γ:=cg.comp (complexCircleTraversal_continuous.comp continuous_subtype_val)
  have cG:Continuous G:=P.continuous.comp ((continuous_const_smul a).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))
  have speed(u t:unitInterval):dist (G (γ u)) (G (γ t))≤8*dist u t:=by
    rw [show G (γ u)=(β u:ℂ) from proj _,show G (γ t)=(β t:ℂ) from proj _]
    have h:=(lipschitzWith_circleMap (0:ℂ) 1).dist_le_mul (2*Real.pi*(u:ℝ)) (2*Real.pi*(t:ℝ))
    change dist (circleMap 0 1 _) (circleMap 0 1 _)≤_
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos Real.two_pi_pos] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have near(t:unitInterval):∀ᶠ u in 𝓝 t,dist (Y u) (Y t)≤32*dist u t:=by
    let q:=γ t
    have charts:=scaled_original_surface_smooth_normal_chart s orth ap q
    obtain ⟨r,rp,D,agree⟩:=(transverse_physical_chart_has_bounded_inverse V P (chartAt ℂ q) (mem_chart_source ℂ q) isOpen_univ
      (mem_univ q) (C:=1+1/(1/2:ℝ)) (by norm_num) (charts.1.of_le (by simp)) charts.2.1
      (fun v=>uniform_transverse_tangent_projection_bound un (unit q) (δ:=1/2) (by norm_num) (dot (β t)) _ (charts.2.2 v))).2
    have nb:∀ᶠ u in 𝓝 t,G (γ u)∈ball (G q) r:=((cG.comp cont).tendsto t).eventually (ball_mem_nhds _ rp)
    filter_upwards [cont.continuousAt.eventually agree,nb] with u eq hu
    have bound:=D.speed (G (γ u)) hu (G q) (mem_ball_self rp)
    change D.sectionMap (G (γ u))=γ u at eq
    rw [eq,D.center] at bound
    change dist (Y u) (Y t)≤(1+1/(1/2:ℝ)+1)*dist (G (γ u)) (G (γ t)) at bound
    norm_num at bound
    linarith only [bound,speed u t]
  have lip:LipschitzWith 32 Y:=LipschitzWith.of_dist_le_mul (unit_interval_centered_speed_bounds_control_every_pair Y near)
  refine ⟨lip,?_⟩
  let j:unitInterval→ℝ:=Subtype.val
  have mono:Monotone j:=fun _ _ h=>h
  have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun t=>⟨t.2.1,t.2.2⟩
  have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
    change eVariationOn j univ=1
    have e:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
    simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using e
  have result:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
  simpa only [comp_id,variation,mul_one,ENNReal.coe_ofNat] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_transverse_lift_of_the_unit_projection_circle_has_physical_speed_at_most_thirty_two
