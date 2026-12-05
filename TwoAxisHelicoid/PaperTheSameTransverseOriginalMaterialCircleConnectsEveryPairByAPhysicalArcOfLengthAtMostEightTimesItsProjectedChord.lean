import TwoAxisHelicoid.PaperTheShortAngularArcOnTheExactUnitProjectionCircleHasSpeedAtMostTwiceItsChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval
/-- Between any two prescribed parameters of this same lifted circle lies
an arc of normalized material speed at most eight times the projected
chord. All arc samples stay on the originally chosen material circle. -/
theorem each_pair_on_one_transverse_material_circle_is_joined_on_that_circle_with_physical_speed_at_most_eight_times_its_chord
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){n:E3}(un:‖n‖=1)(g:sphere (0:ℂ) 1→s.carrier)(cg:Continuous g)
    (proj:∀z:sphere (0:ℂ) 1,concentrationPlaneProjection un (a • coordinateToEuclidean (s.position (g z)))=z)
    (dot:∀z:sphere (0:ℂ) 1,1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position (g z))))|):
    ∀z w:sphere (0:ℂ) 1,∃β:C(unitInterval,sphere (0:ℂ) 1),β 0=z ∧ β 1=w ∧
      let Y:=fun t:unitInterval=>a • coordinateToEuclidean (s.position (g (β t)))
      LipschitzWith (8*nndist z w) Y ∧ eVariationOn Y univ≤((8*nndist z w:ℝ≥0):ℝ≥0∞):=by
  intro z w
  obtain ⟨β,bz,bw,speed⟩:=the_shorter_planar_arc_between_two_unit_circle_points_has_speed_bounded_by_twice_the_chord z w
  refine ⟨β,bz,bw,?_⟩
  intro Y
  let V:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
  let P:=concentrationPlaneProjection un
  let G:=P ∘ V
  let γ:=g ∘ β
  have cont:Continuous γ:=cg.comp β.continuous
  have cG:Continuous G:=P.continuous.comp ((continuous_const_smul a).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have near(t:unitInterval):∀ᶠ u in 𝓝 t,dist (Y u) (Y t)≤(8*dist z w)*dist u t:=by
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
    rw [show G (γ u)=(β u:ℂ) from proj _,show G (γ t)=(β t:ℂ) from proj _] at bound
    change dist (Y u) (Y t)≤(1+1/(1/2:ℝ)+1)*dist (β u) (β t) at bound
    norm_num at bound
    linarith only [bound,speed u t]
  have lip:LipschitzWith (8*nndist z w) Y:=LipschitzWith.of_dist_le_mul (by
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat,coe_nndist] using unit_interval_centered_speed_bounds_control_every_pair Y near)
  refine ⟨lip,?_⟩
  let j:unitInterval→ℝ:=Subtype.val
  have mono:Monotone j:=fun _ _ h=>h
  have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun t=>⟨t.2.1,t.2.2⟩
  have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
    change eVariationOn j univ=1
    have e:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
    simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using e
  have result:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
  simpa only [comp_id,variation,mul_one] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_pair_on_one_transverse_material_circle_is_joined_on_that_circle_with_physical_speed_at_most_eight_times_its_chord
