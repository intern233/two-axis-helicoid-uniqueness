import TwoAxisHelicoid.PaperEveryAlignedBufferedMacroscopicMaterialTurnOfAnOriginalCapturedSpiralClosesToALoopFreelyHomotopicInsideAPuncturedTrueProjectedAnnulusToAnActualRoundOneTurn
import TwoAxisHelicoid.PaperTheContinuouslyLiftedArgumentsOfAnOriginalProjectedTraceAndItsTrueClosingChordGainExactlyTwoPiAcrossTheCompletePhysicalTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem the_actual_true_planar_projection_of_each_central_material_turn_with_its_own_physical_closing_chord_has_continuous_argument_gain_exactly_two_pi_in_the_ordered_frame
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    (aligned:‖graphFrameHorizontal w.band.frame m‖≤1/32){r:ℝ}(rp:0<r)(lr:ℓ<r)(width:r<R/(2*D))
    {φ:ℝ}(start:w.graph.α<φ)(finish:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ))
    (height:∀u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,u.re=Real.log r → |w.band.u u|≤r):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let H:=graphFrameHorizontal w.band.frame
    let ξ:=fun t:unitInterval=>(Real.log r:ℂ)+((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I
    ∃γ:C(unitInterval,s.carrier),(∀t,γ t=w.graph.Ψ (ξ t)) ∧
      let Z:=fun t:unitInterval=>H (π (X (γ t)-X q))
      let B:=fun t:unitInterval=>Z 1+t.val • (Z 0-Z 1)
      ∃u v:C(unitInterval,ℝ),u 1=v 0 ∧ v 1=u 0+2*Real.pi ∧
        ∀t:unitInterval,Z t=(‖Z t‖:ℂ)*Complex.exp ((u t:ℂ)*Complex.I) ∧
          B t=(‖B t‖:ℂ)*Complex.exp ((v t:ℂ)*Complex.I) ∧
          3*r/4<‖Z t‖ ∧ ‖Z t‖<5*r/4 ∧ 3*r/4<‖B t‖ ∧ ‖B t‖<5*r/4:=by
  intro X π H ξ
  obtain ⟨γ,parameter,F,G,raw,endpoints,ann⟩:=each_whole_material_turn_of_an_aligned_original_captured_spiral_projects_to_a_trace_whose_short_closing_chord_gives_an_explicit_annular_homotopy_to_one_round_turn w unit aligned rp lr width start finish height
  refine ⟨γ,parameter,?_⟩
  intro Z B
  let η:C(unitInterval,ℂ):=⟨fun t=>F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let τ:C(unitInterval,ℂ):=⟨fun t=>G (0,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have circle(t:unitInterval):Complex.exp (ξ t)=(r:ℂ)*Complex.exp (((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I):=by
    change Complex.exp ((Real.log r:ℂ)+((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I)=_
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log rp]
  have close:∀t:unitInterval,dist (τ t) ((r:ℂ)*Complex.exp ((φ:ℂ)*Complex.I))≤r/8:=by
    intro t
    have near:dist (G (0,t)) (Complex.exp (ξ 0))≤r/8:=(ann 0 t).2.1
    rw [circle] at near
    change dist (G (0,t)) ((r:ℂ)*Complex.exp (((φ+2*Real.pi*(0:ℝ):ℝ):ℂ)*Complex.I))≤r/8 at near
    change dist (G (0,t)) ((r:ℂ)*Complex.exp ((φ:ℂ)*Complex.I))≤r/8
    rw [mul_zero,add_zero] at near
    exact near
  obtain ⟨u,v,arg,meet,wind⟩:=any_projected_trace_within_one_eighth_of_a_single_round_turn_and_its_true_closing_trace_in_the_endpoint_disk_have_continuous_real_arguments_with_exact_total_increment_two_pi η τ rp φ (endpoints 0).1 (endpoints 0).2 (fun t=>by rw [←circle];exact (ann 0 t).1) close
  refine ⟨u,v,meet,wind,?_⟩
  intro t
  have here:η t=Z t:=(raw t).1
  have back:τ t=B t:=by change G (0,t)=_;rw [(raw t).2.2.1,(raw 0).1,(raw 1).1]
  have hw:=arg t
  rw [here,back] at hw
  have range:= (ann 0 t).2.2
  change 3*r/4<‖η t‖ ∧ ‖η t‖<5*r/4 ∧ 3*r/4<‖τ t‖ ∧ ‖τ t‖<5*r/4 at range
  rw [here,back] at range
  exact ⟨hw.1,hw.2,range⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_true_planar_projection_of_each_central_material_turn_with_its_own_physical_closing_chord_has_continuous_argument_gain_exactly_two_pi_in_the_ordered_frame
