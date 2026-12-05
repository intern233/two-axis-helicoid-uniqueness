import TwoAxisHelicoid.PaperTheActualPhysicalDistanceAndTheTrueProjectedSeparationOfTwoConsecutiveAnchoredCMSpiralTurnsEqualTheirRealHeightGapAndItsExactInclinationMultiple
import TwoAxisHelicoid.PaperEveryAlignedBufferedMacroscopicMaterialTurnOfAnOriginalCapturedSpiralClosesToALoopFreelyHomotopicInsideAPuncturedTrueProjectedAnnulusToAnActualRoundOneTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem each_actual_buffered_original_spiral_turn_stays_in_the_thin_true_round_annulus_about_every_nearby_prescribed_center_and_its_true_endpoint_projection_chord_is_quantitatively_shorter_than_its_material_chord
    {s:PaperSurface}{N:E3→E3}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    {r η:ℝ}(rp:0<r)(ep:0<η)(es:η≤1/64)(aligned:‖graphFrameHorizontal w.band.frame m‖≤η/32)
    (lr:ℓ<r)(width:r<R/(2*D)){φ:ℝ}(start:w.graph.α<φ)(finish:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ))(c:ℂ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let P:=concentrationPlaneProjection unit
    let ξ:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*Complex.I
    dist (P (X q)) c≤η*r/32 →
    (∀u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,u.re=Real.log r →
      |w.band.u u|≤η*r/8 ∧ ∀v:s.carrier,dist (X v) (X (w.graph.Ψ u))≤8*η*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃γ:C(unitInterval,s.carrier),(∀t:unitInterval,γ t=w.graph.Ψ (ξ (φ+2*Real.pi*t.val))) ∧
      dist (X (γ 1)) (X (γ 0))≤η*r/4 ∧ dist (P (X (γ 1))) (P (X (γ 0)))≤η*r/64 ∧
      ∀t:unitInterval,|dist (P (X (γ t))) c-r|≤η*r/4 ∧
        ∀v:s.carrier,dist (X v) (X (γ t))≤8*η*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
  intro X P ξ center raw
  let phase:=fun t:unitInterval=>φ+2*Real.pi*t.val
  have re(θ:ℝ):(ξ θ).re=Real.log r:=by simp [ξ]
  have im(θ:ℝ):(ξ θ).im=θ:=by simp [ξ]
  have lp:=w.pointPair.s_pos
  have region(t:unitInterval):ξ (phase t)∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n:=by
    have j:φ≤phase t:=by dsimp [phase];nlinarith only [mul_nonneg Real.pi_pos.le t.property.1]
    have k:phase t≤φ+2*Real.pi:=by dsimp [phase];nlinarith only [mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le]
    exact ⟨(re _).symm ▸ Real.log_lt_log (by positivity:0<ℓ/4) (by linarith only [lp,lr]),(re _).symm ▸ Real.log_lt_log rp width,(im _).symm ▸ start.trans_le j,(im _).symm ▸ k.trans_lt finish⟩
  have cont:Continuous (fun t=>ξ (phase t)):=by dsimp [ξ,phase];fun_prop
  let γ:C(unitInterval,s.carrier):=⟨fun t=>w.graph.Ψ (ξ (phase t)),continuousOn_univ.mp (w.band.primary.continuous.comp cont.continuousOn (fun t _=>region t))⟩
  have params(t:unitInterval):γ t=w.graph.Ψ (ξ (phase t)):=rfl
  have step:ξ (phase 1)=ξ (phase 0)+logarithmicGraphStep:=by apply Complex.ext <;> simp [ξ,phase,logarithmicGraphStep]
  have before:=region 0
  have after:ξ (phase 0)+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n:=step ▸ region 1
  have sc:‖graphFrameHorizontal w.band.frame m‖≤1/32:=by linarith only [aligned,es]
  obtain ⟨distX,distP⟩:=two_consecutive_points_of_an_actual_captured_spiral_have_physical_distance_equal_to_the_height_gap_and_true_projected_distance_equal_to_the_gap_times_the_frame_tilt w unit before after
  rw [←step,←params,←params] at distX distP
  have gap:|w.band.u (ξ (phase 1))-w.band.u (ξ (phase 0))|≤η*r/4:=by
    have h:|w.band.u (ξ (phase 1))|≤η*r/8:=(raw _ (region 1) (re _)).1
    have k:|w.band.u (ξ (phase 0))|≤η*r/8:=(raw _ before (re _)).1
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp k).2],by linarith only [(abs_le.mp h).2,(abs_le.mp k).1]⟩
  have px:dist (P (X (γ 1))) (P (X (γ 0)))≤η*r/64:=by
    rw [distP]
    exact (mul_le_mul sc gap (abs_nonneg _) (by norm_num)).trans (by nlinarith only [mul_pos ep rp])
  refine ⟨γ,params,distX.le.trans gap,px,?_⟩
  intro t
  have inside:=raw _ (region t) (re _)
  refine ⟨?_,inside.2⟩
  have rad:=the_true_projected_radius_of_a_point_on_an_actual_captured_spiral_differs_from_its_ordered_frame_radius_by_at_most_the_graph_height_plus_the_radius_times_the_frame_tilt w unit rp (region t) (re _)
  change |‖P (X (γ t)-X q)‖-r|≤|w.band.u (ξ (phase t))|+r*‖graphFrameHorizontal w.band.frame m‖ at rad
  rw [P.map_sub,←dist_eq_norm] at rad
  have one:=dist_triangle (P (X (γ t))) (P (X q)) c
  have two:=dist_triangle (P (X (γ t))) c (P (X q))
  rw [dist_comm c (P (X q))] at two
  exact abs_le.mpr ⟨by nlinarith only [two,(abs_le.mp rad).1,inside.1,mul_le_mul_of_nonneg_left aligned rp.le,center,mul_pos ep rp],
    by nlinarith only [one,(abs_le.mp rad).2,inside.1,mul_le_mul_of_nonneg_left aligned rp.le,center,mul_pos ep rp]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_buffered_original_spiral_turn_stays_in_the_thin_true_round_annulus_about_every_nearby_prescribed_center_and_its_true_endpoint_projection_chord_is_quantitatively_shorter_than_its_material_chord
