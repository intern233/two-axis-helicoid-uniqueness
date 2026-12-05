import TwoAxisHelicoid.PaperAnyOriginalProjectedOneTurnWithinOneEighthOfARoundCircleClosesByItsEndpointChordAndHasAnExplicitHomotopyOfClosedLoopsThroughTheSamePuncturedAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem each_whole_material_turn_of_an_aligned_original_captured_spiral_projects_to_a_trace_whose_short_closing_chord_gives_an_explicit_annular_homotopy_to_one_round_turn
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    (aligned:‖graphFrameHorizontal w.band.frame m‖≤1/32){r:ℝ}(rp:0<r)(lr:ℓ<r)(width:r<R/(2*D))
    {φ:ℝ}(start:w.graph.α<φ)(finish:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ))
    (height:∀u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,u.re=Real.log r → |w.band.u u|≤r):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let H:=graphFrameHorizontal w.band.frame
    let ξ:=fun t:unitInterval=>(Real.log r:ℂ)+((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I
    let β:=fun t:unitInterval=>Complex.exp (ξ t)
    ∃γ:C(unitInterval,s.carrier),(∀t,γ t=w.graph.Ψ (ξ t)) ∧
      ∃F G:C(unitInterval×unitInterval,ℂ),
        (∀t:unitInterval,F (0,t)=H (π (X (γ t)-X q)) ∧ F (1,t)=β t ∧
          G (0,t)=F (0,1)+t.val • (F (0,0)-F (0,1)) ∧ G (1,t)=β 0) ∧
        (∀s:unitInterval,G (s,0)=F (s,1) ∧ G (s,1)=F (s,0)) ∧
        ∀s t:unitInterval,dist (F (s,t)) (β t)≤r/8 ∧ dist (G (s,t)) (β 0)≤r/8 ∧
          3*r/4<‖F (s,t)‖ ∧ ‖F (s,t)‖<5*r/4 ∧ 3*r/4<‖G (s,t)‖ ∧ ‖G (s,t)‖<5*r/4:=by
  intro X π H ξ β
  have xc:Continuous X:=(continuous_const_smul a).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have pc:Continuous π:=by dsimp [π];fun_prop
  have hc:Continuous H:=by
    have eq:H=fun z:E3=>(w.band.frame (surfaceCartesianEquiv z) 0:ℂ)+(w.band.frame (surfaceCartesianEquiv z) 1:ℂ)*Complex.I:=by
      funext z;apply Complex.ext <;> simp [H,graphFrameHorizontal]
    rw [eq];fun_prop
  have cc:Continuous ξ:=by dsimp [ξ];fun_prop
  have re(t:unitInterval):(ξ t).re=Real.log r:=by simp [ξ]
  have im(t:unitInterval):(ξ t).im=φ+2*Real.pi*t.val:=by simp [ξ]
  have lp:=w.pointPair.s_pos
  have region(t:unitInterval):ξ t∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n:=by
    have j:φ≤φ+2*Real.pi*t.val:=by nlinarith only [mul_nonneg Real.pi_pos.le t.property.1]
    have k:φ+2*Real.pi*t.val≤φ+2*Real.pi:=by nlinarith only [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le]
    exact ⟨(re t).symm ▸ Real.log_lt_log (by positivity:0<ℓ/4) (by linarith only [lp,lr]),(re t).symm ▸ Real.log_lt_log rp width,(im t).symm ▸ start.trans_le j,(im t).symm ▸ k.trans_lt finish⟩
  let γ:C(unitInterval,s.carrier):=⟨fun t=>w.graph.Ψ (ξ t),continuousOn_univ.mp (w.band.primary.continuous.comp cc.continuousOn (fun t _=>region t))⟩
  let tr:C(unitInterval,ℂ):=⟨fun t=>H (π (X (γ t)-X q)),hc.comp (pc.comp ((xc.comp γ.continuous).sub continuous_const))⟩
  let cir:C(unitInterval,ℂ):=⟨β,Complex.continuous_exp.comp cc⟩
  have step:ξ 1=ξ 0+logarithmicGraphStep:=by apply Complex.ext <;> simp [ξ,logarithmicGraphStep]
  have loop:cir 1=cir 0:=by change Complex.exp (ξ 1)=Complex.exp (ξ 0);rw [step,logarithmicGraph_horizontal_period]
  have size(t:unitInterval):‖cir t‖=r:=by change ‖Complex.exp (ξ t)‖=r;rw [Complex.norm_exp,re,Real.exp_log rp]
  have near(t:unitInterval):dist (tr t) (cir t)≤r/8:=along_an_entire_turn_of_an_aligned_original_spiral_the_actual_true_planar_projection_in_the_ordered_frame_is_uniformly_within_one_eighth_of_the_fixed_round_circle w unit aligned rp (region t) (re t) (height _ (region t) (re t))
  obtain ⟨F,G,hw,ends,ann⟩:=any_continuous_trace_uniformly_within_one_eighth_of_a_closed_round_turn_with_its_straight_return_has_an_explicit_free_homotopy_to_the_round_turn_with_all_points_in_the_same_punctured_annulus tr cir rp loop size near
  refine ⟨γ,fun _=>rfl,F,G,?_,ends,ann⟩
  intro t
  exact ⟨(hw t).1,(hw t).2.1,by rw [(hw t).2.2.1,(hw 1).1,(hw 0).1],(hw t).2.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_whole_material_turn_of_an_aligned_original_captured_spiral_projects_to_a_trace_whose_short_closing_chord_gives_an_explicit_annular_homotopy_to_one_round_turn
