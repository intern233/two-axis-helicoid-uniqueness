import TwoAxisHelicoid.PaperAnyGenuineSufficientlyFlatAnchoredOriginalCMGraphForcesArbitrarilyLargeLogarithmicAreaInATrueIntrinsicBallWithoutAnyGlobalCurvatureAssumption
import TwoAxisHelicoid.PaperTheTrueIntrinsicCostFromThePhysicalCoreToAnyIntermediatePointOfItsAnchoredMultigraphIsLinearInProjectedRadiusPlusInnerTurns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- At a physically remote center with a doubled-curvature intrinsic window, every
sufficiently large logarithmic scale that fits before the compact core costs an
arbitrarily large multiple of quadratic times logarithmic area in the very same
center's true intrinsic ball. No graph or curvature assumption away from the
small controlled window is supplied. -/
theorem a_remote_original_curvature_core_forces_arbitrarily_large_logarithmic_area_in_its_own_true_intrinsic_ball_at_every_intermediate_scale
    (s:PaperSurface){K:ℝ}(kp:0<K) :
    ∃ M>0,∃ B>0,∃ D>0,∀ᶠ t:ℝ in atTop,∀q:s.carrier,
      let X:=coordinateToEuclidean ∘ s.position
      let κ:=surfaceCurvatureScale s.position
      let r:=M/κ q
      let R:=Real.exp (Real.log r+t)
      0<κ q → B+D*R≤‖X q‖ →
      (∀v:s.carrier,HasShortPhysicalPath X q v r→κ v≤2*κ q) →
        ENNReal.ofReal (K*R^2*t) ≤ s.physicalRiemannianArea
          {v|riemannianEDistOf s.physicalInducedMetric q v<ENNReal.ofReal ((7*Real.exp 1+7)*R)} := by
  obtain ⟨σ₀,sp,Q,qp,all⟩:=every_sufficiently_flat_true_original_anchored_cm_graph_forces_arbitrarily_large_intrinsic_area_without_any_global_curvature_decay s kp
  obtain ⟨n,hn⟩:=exists_nat_gt (2*utsGrowthSheets+24)
  have n3 : 3≤n := by
    have h : (3:ℝ)≤n := by linarith only [hn,utsGrowthSheets_gt_ten]
    exact_mod_cast h
  let σ:=min σ₀ (1/1000)
  have ss:0<σ:=lt_min sp (by norm_num)
  obtain ⟨C₁,C₂,C₃,c1,c2,_,produce⟩:=original_centered_surface_disks_have_anchored_graphs_of_their_intrinsic_centers n3 ss (min_le_right _ _)
  obtain ⟨b₀,b₀p,graph⟩:=produce s
  obtain ⟨J,jp,b₁,b₁p,long⟩:=all n
  let H:=J+10+4*Real.pi*(n:ℝ)
  let M:=H*C₁
  have npc : 0≤4*Real.pi*(n:ℝ):=by positivity
  have c1p:=zero_lt_one.trans_le c1
  have c2p:0<C₂:=by linarith only [c2]
  have hp:0<H:=by dsimp only [H];linarith only [jp,npc]
  have mp:0<M:=mul_pos hp c1p
  let D:=Q+5*(8192*C₂)
  have dp:0<D:=by dsimp only [D];positivity
  refine ⟨M,mp,b₀+b₁,add_pos b₀p b₁p,D,dp,?_⟩
  filter_upwards [long,eventually_gt_atTop (0:ℝ)] with t area tp
  intro q X κ r R pos room good
  let ℓ:=C₁/κ q
  let S:=8192*C₂*R
  have lp:0<ℓ:=div_pos c1p pos
  have rp:0<r:=div_pos mp pos
  have Rp:0<R:=Real.exp_pos _
  have rR:r≤R:=(Real.exp_log rp).symm.trans_le (Real.exp_le_exp.mpr (by linarith only [tp]))
  have rid:r=H*ℓ := by dsimp only [r,M,ℓ];ring
  have dl:J*ℓ≤r := by rw [rid];apply mul_le_mul_of_nonneg_right _ lp.le;dsimp only [H];linarith only [npc]
  have series:(3+4*Real.pi*(n:ℝ))*ℓ≤r := by rw [rid];apply mul_le_mul_of_nonneg_right _ lp.le;dsimp only [H];linarith only [jp]
  have minr:9*ℓ≤r:=by rw [rid];apply mul_le_mul_of_nonneg_right _ lp.le;dsimp only [H];linarith only [npc,jp]
  have far:b₀+5*S≤‖X q‖:=by
    change b₀+b₁+(Q+5*(8192*C₂))*R≤‖X q‖ at room
    dsimp only [S];nlinarith only [room,b₁p,mul_pos qp Rp]
  have far':b₁+Q*R≤‖X q‖:=by
    change b₀+b₁+(Q+5*(8192*C₂))*R≤‖X q‖ at room
    nlinarith only [room,b₀p,mul_pos c2p Rp]
  have Sp:0<S:=by dsimp only [S];positivity
  have fits:4*C₂*ℓ<S:=by
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_left minr c2p.le,mul_le_mul_of_nonneg_left rR c2p.le,mul_pos c2p Rp]
  have ctl:=graph 1 zero_lt_one S Sp q
  have xeq:(fun p:s.carrier=>(1:ℝ) • coordinateToEuclidean (s.position p))=X:=funext fun _=>one_smul _ _
  have yeq:(fun p:s.carrier=>(1:ℝ) • s.position p)=s.position:=funext fun _=>one_smul _ _
  dsimp only at ctl
  rw [xeq,yeq] at ctl
  simp only [one_mul,one_smul] at ctl
  have good' (v:s.carrier)(h:HasShortPhysicalPath X q v (9*ℓ)):κ v≤2*κ q:=by
    obtain ⟨γ,k,hk,lip⟩:=h
    exact good v ⟨γ,k,hk.trans minr,lip⟩
  obtain ⟨G⟩:=ctl far pos fits good'
  have clear:2048*R≤S/(2*C₂):=(le_div_iff₀ (by positivity)).mpr (by dsimp only [S];nlinarith only [mul_pos c2p Rp])
  have use:=area (Real.log r) G hn.le lp ss.le (min_le_left _ _) (by simpa only [Real.exp_log rp] using dl) clear far'
  let w:ℂ:=(⟨Real.log r,-Real.pi⟩:ℂ)+((G.α+2*Real.pi*(n:ℝ):ℝ):ℂ)*I
  let v:=G.Ψ w
  have re:w.re=Real.log r:=by simp [w]
  have im:w.im= -Real.pi+(G.α+2*Real.pi*(n:ℝ)):=by simp [w]
  have ell:ℓ≤r:=by linarith only [minr,lp]
  have louter:ℓ<S/(2*C₂):=by linarith only [ell,rR,clear,Rp]
  have hturn:(3:ℝ)≤n:=by exact_mod_cast n3
  have wmem:w∈almostFlatLogRegion (ℓ/4) (S/(2*C₂)) G.α n:=by
    refine ⟨?_,?_,?_,?_⟩
    · rw [re];exact Real.log_lt_log (by positivity) (by linarith only [ell,lp])
    · rw [re];exact Real.log_lt_log rp (by linarith only [rR,clear,Rp])
    · rw [im];nlinarith only [mul_le_mul_of_nonneg_right hturn Real.pi_pos.le,Real.pi_pos]
    · rw [im];linarith only [Real.pi_pos]
  have cost:=the_true_intrinsic_distance_from_the_original_center_to_every_point_of_its_anchored_multigraph_is_linear_in_radius_plus_the_cost_of_the_inner_turns s G lp louter ss.le (by exact (min_le_right _ _).trans (by norm_num : (1/1000:ℝ)≤1/2)) wmem (re ▸ Real.log_le_log lp ell)
  rw [re,Real.exp_log rp] at cost
  have ec:0<Real.exp 1:=Real.exp_pos _
  have cost':riemannianEDistOf s.physicalInducedMetric q v≤ENNReal.ofReal ((1+2*Real.exp 1)*R):=by
    apply cost.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith only [series,rR,mul_le_mul_of_nonneg_left rR ec.le,mul_pos ec lp]
  have mass:ENNReal.ofReal (K*R^2*t) ≤ s.physicalRiemannianArea {u|riemannianEDistOf s.physicalInducedMetric v u<ENNReal.ofReal ((4*Real.exp 1+2)*R)}:=use.2
  apply mass.trans (measure_mono ?_)
  intro p h
  change riemannianEDistOf _ v p < _ at h
  refine (riemannianEDistOf_triangle s.physicalInducedMetric q v p).trans_lt ((ENNReal.add_lt_add_of_le_of_lt (cost'.trans_lt ENNReal.ofReal_lt_top).ne cost' h).trans_le ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_pos ec Rp,Rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_remote_original_curvature_core_forces_arbitrarily_large_logarithmic_area_in_its_own_true_intrinsic_ball_at_every_intermediate_scale
