import TwoAxisHelicoid.PaperTheEntireLogarithmicHeightDifferentialOfAnyActualSmoothCartesianMaterialSheetIsExactlyTheMeasuredCartesianGradientAgainstTheTrueExponentialVelocityInEveryDirection
import TwoAxisHelicoid.PaperEveryFarConnectedPieceOfEverySecondarySuperlevelOnAnUnmarkedOriginalSurfaceIsAnActualSingleAnalyticMinimalGraphWhoseTrueContinuouslyZeroExtendedHeightHasUniformFourthRootGrowthOnTheEntireExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem on_all_actual_far_secondary_original_superlevel_pieces_the_single_continuous_true_normalized_height_and_its_complete_logarithmic_differential_satisfy_one_uniform_exponential_quarter_rate_on_the_whole_true_graph
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let F:=P ∘ X
    let H(q:s.carrier):=inner ℝ (X q) m
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖F q‖→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→|H q|<ε*‖F q‖) ∧
    ∃L>0,∀τ>0,∃B>0,∀T≥B,∀p:s.carrier,c<H p→T<‖F p‖→p∉connectedComponentIn {w:s.carrier|c<H w} o→
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖F q‖} p
    let f(q:C):=F q.val
    IsOpen C ∧ IsOpenEmbedding f ∧ (∀r>T,∃θ:OrientationCircle,r • orientationRay θ∉range f) ∧
    ∃u:ℂ→ℝ,ContinuousOn u {z|T<‖z‖} ∧ (∀q:C,u (f q)=H q.val-c) ∧ (∀z∉range f,u z=0) ∧
      (∀z,0≤u z) ∧ (∀z,0<u z↔z∈range f) ∧
      (∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧ ‖utsMgGrad u (f q)‖≤τ) ∧
      (∀w:ℂ,T<‖w‖→u w≤L*‖w‖^(1/4:ℝ)) ∧
      ∀z:ℂ,Complex.exp z∈range f →
        |u (Complex.exp z)|≤L*Real.exp (z.re/4) ∧
        ∀v:ℂ,|fderiv ℝ (u ∘ Complex.exp) z v|≤L*Real.exp (z.re/4)*‖v‖:=by
  intro X P F H
  obtain ⟨d,dp,R₀,_,A,ap,K,kp,speed⟩:=one_pair_of_surface_constants_bounds_the_true_logarithmic_speed_at_every_far_original_material_mark_of_one_fixed_equatorial_cone_by_the_fourth_root_of_its_physical_radius_plus_the_absolute_physical_height_without_any_individual_spiral_cost s normal mu fixed
  obtain ⟨o,ou,thin,M,mp,graphs⟩:=all_far_secondary_original_superlevel_pieces_are_genuine_single_analytic_minimal_graphs_whose_true_unraised_height_above_the_floor_extends_continuously_by_zero_to_the_entire_exterior_with_uniform_fourth_root_growth s normal mu fixed c
  obtain ⟨S,_,low⟩:=thin d dp
  let L:=M+A+K*M+K*|c|
  have lM:M≤L:=by dsimp only [L];linarith only [ap,mul_pos kp mp,mul_nonneg kp.le (abs_nonneg c)]
  have lp:0<L:=mp.trans_le lM
  refine ⟨o,ou,thin,L,lp,?_⟩
  intro τ τp
  obtain ⟨R,Rp,sheets⟩:=graphs τ τp
  refine ⟨max R (max 1 (max R₀ S)),Rp.trans_le (le_max_left ..),?_⟩
  intro T cut p pos far secondary C f
  have tR:R≤T:=(le_max_left ..).trans cut
  have t1:1≤T:=((le_max_left ..).trans (le_max_right ..)).trans cut
  have t0:R₀≤T:=((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans cut
  have tS:S≤T:=((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))).trans cut
  obtain ⟨co,emb,miss,u,cont,read,off,nn,positive,jets,amp⟩:=sheets T tR p pos far secondary
  refine ⟨co,emb,miss,u,cont,read,off,nn,positive,fun q=>⟨(jets q).1,(jets q).2.1,(jets q).2.2.1⟩,?_,?_⟩
  · intro w hw
    exact (amp w hw).trans (mul_le_mul_of_nonneg_right lM (Real.rpow_nonneg (norm_nonneg _) _))
  intro z hit
  obtain ⟨q,foot⟩:=hit
  change f q=Complex.exp z at foot
  let r:=‖F q.val‖
  have rd:r=‖Complex.exp z‖:=congrArg norm foot
  have raw:c<H q.val ∧ T<r:=connectedComponentIn_subset {w:s.carrier|c<H w ∧ T<‖F w‖} p q.property
  have r1:1≤r:=t1.trans raw.2.le
  have rp:0<r:=zero_lt_one.trans_le r1
  let E:=r^(1/4:ℝ)
  have e1:1≤E:=Real.one_le_rpow r1 (by norm_num)
  have eqE:E=Real.exp (z.re/4):=by dsimp only [E];rw [rd,Complex.norm_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp];congr 1;ring
  have above:T<‖Complex.exp z‖:=rd ▸ raw.2
  have amp':u (Complex.exp z)≤M*E:=by change u (Complex.exp z)≤M*r^(1/4:ℝ);rw [rd];exact amp _ above
  have sec:q.val∉connectedComponentIn {w:s.carrier|c<H w} o:=by
    let U:={w:s.carrier|c<H w}
    have related:q.val∈connectedComponentIn U p:=connectedComponentIn_mono p (show {w:s.carrier|c<H w ∧ T<‖F w‖}⊆U from fun _ h=>h.1) q.property
    intro other
    have eq:connectedComponentIn U o=connectedComponentIn U p:=(connectedComponentIn_eq other).trans (connectedComponentIn_eq related).symm
    exact secondary (eq ▸ mem_connectedComponentIn pos)
  have hlow:=low q.val (tS.trans raw.2.le) raw.1 sec
  have rate:=speed q.val (t0.trans_lt raw.2) hlow.le
  have ht:u (Complex.exp z)=H q.val-c:=foot ▸ read q
  have gauss:utsMgGrad u (Complex.exp z)=cartesianSlopeFromPhysicalNormal mu (N (X q.val)):=foot ▸ (jets q).2.2.2
  change r*‖cartesianSlopeFromPhysicalNormal mu (N (X q.val))‖≤A*E+K*|H q.val| at rate
  rw [←gauss] at rate
  have absh:|H q.val|≤u (Complex.exp z)+|c|:=by rw [show H q.val=u (Complex.exp z)+c by linarith only [ht]];simpa only [abs_of_nonneg (nn _)] using abs_add_le (u (Complex.exp z)) c
  have cc:K*|c|≤K*|c| *E:=le_mul_of_one_le_right (mul_nonneg kp.le (abs_nonneg c)) e1
  have sp:r*‖utsMgGrad u (Complex.exp z)‖≤L*E:=by
    dsimp only [L];nlinarith only [rate,mul_le_mul_of_nonneg_left absh kp.le,mul_le_mul_of_nonneg_left amp' kp.le,cc,mul_nonneg mp.le (zero_le_one.trans e1)]
  rw [←eqE,abs_of_nonneg (nn _)]
  refine ⟨amp'.trans (mul_le_mul_of_nonneg_right lM (zero_le_one.trans e1)),?_⟩
  intro v
  have du:DifferentiableAt ℝ u (Complex.exp z):=foot ▸ (jets q).1.differentiableAt
  have der:=(in_the_true_logarithmic_projection_coordinates_the_full_height_differential_of_a_cartesian_material_graph_is_its_true_cartesian_gradient_paired_with_the_actual_exponential_velocity u z du v).2
  rw [←rd] at der
  exact der.trans (mul_le_mul_of_nonneg_right sp (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_all_actual_far_secondary_original_superlevel_pieces_the_single_continuous_true_normalized_height_and_its_complete_logarithmic_differential_satisfy_one_uniform_exponential_quarter_rate_on_the_whole_true_graph
