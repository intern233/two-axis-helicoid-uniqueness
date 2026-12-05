import TwoAxisHelicoid.PaperAOneSidedCompactMaterialWindowHasAnInteriorHeightMinusReciprocalCurvatureMaximizerWithExplicitLocalizationAndComparisonAgainstEveryPositiveCurvatureCompetitor
import TwoAxisHelicoid.PaperAnyOriginalMaterialMarkAtVanishingScaledIntrinsicDistanceFromTheSeedOfAnExpandingOneSidedPhysicalBallHasTheSameVanishingCeilingOnItsEntireExpandingPhysicalShortPathBall
set_option maxHeartbeats 750000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The original unit intrinsic ball is compact by proper immersion.
The positive curvature cutoff used for maximization disappears from the
final inequality, which holds for every positive-curvature competitor
in every fixed intrinsic window of the new mark. -/
theorem every_remote_curvature_core_asymptotically_touching_an_upper_ceiling_on_its_intrinsic_unit_ball_has_nearby_high_curvature_maximizers_with_vanishing_slope_error_in_all_fixed_true_path_windows
    (s:PaperSurface){l:Filter ℕ}{a B:ℕ→ℝ}(ap:∀i,0<a i)(p:ℕ→s.carrier){n w:E3}(wh:inner ℝ w n=0)
    (ceiling:Tendsto B l (𝓝 0)){A:ℝ}(Ap:0<A):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (x y:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x y).toReal
    Tendsto (fun i=>X i (p i)) l (𝓝 w)→Tendsto (fun i=>κ i (p i)) l atTop→
    (∀ᶠ i in l,∀q:s.carrier,d i (p i) q≤1→h i q≤B i)→
    ∃(z:ℕ→s.carrier)(ε:ℕ→ℝ),Tendsto ε l (𝓝 0) ∧ Tendsto (fun i=>d i (p i) (z i)) l (𝓝 0) ∧
      Tendsto (fun i=>X i (z i)) l (𝓝 w) ∧ Tendsto (fun i=>κ i (z i)) l atTop ∧
      (∀ᶠ i in l,0<ε i ∧ 0<κ i (z i)) ∧
      ∀K>0,∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (z i) q (K/κ i (z i))→0<κ i q→
        h i q-h i (z i)≤A/κ i q-A/κ i (z i)+ε i*d i (z i) q := by
  classical
  intro X h κ d pw pg roof
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have posD(i:ℕ)(x y:s.carrier):0≤d i x y:=by rw [scaled];exact mul_nonneg (ap i).le dist_nonneg
  have tri(i:ℕ)(x y z:s.carrier):d i x z≤d i x y+d i y z:=by simpa only [scaled,mul_add] using mul_le_mul_of_nonneg_left (dist_triangle x y z) (ap i).le
  have diag(i:ℕ)(x:s.carrier):d i x x=0:=by rw [scaled,dist_self,mul_zero]
  let F:=coordinateToEuclidean ∘ s.position
  have iso(q:s.carrier)(v u:TangentSpace 𝓘(ℝ,ℂ) q):inner ℝ (mvfderiv 𝓘(ℝ,ℂ) F q v) (mvfderiv 𝓘(ℝ,ℂ) F q u)=g.inner q v u:=rfl
  have chord(i:ℕ)(x y:s.carrier):dist (X i x) (X i y)≤d i x y:=by
    have one:=isometric_immersion_edist_le_pullback g s.physical_position_smooth_immersion.1 (fun z v=>iso z v v) x y
    rw [edist_dist,ed,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at one
    simp only [X,dist_smul₀,Real.norm_of_nonneg (ap i).le,scaled]
    exact mul_le_mul_of_nonneg_left one (ap i).le
  let Δ:=fun i=>B i-h i (p i)+A/κ i (p i)
  let ε:=fun i=>Real.sqrt (Δ i)
  have dz:Tendsto Δ l (𝓝 0):=by
    have hv:Tendsto (fun i=>h i (p i)) l (𝓝 0):=by simpa only [wh] using pw.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
    simpa only [sub_zero,add_zero] using (ceiling.sub hv).add (tendsto_const_nhds.div_atTop pg : Tendsto (fun i=>A/κ i (p i)) l (𝓝 0))
  have es:Tendsto ε l (𝓝 0):=by simpa only [ε,Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp dz)
  let V:=fun i=>{q:s.carrier|d i (p i) q≤1}
  let good:=fun i (z:s.carrier)=>0<ε i ∧ 0<κ i z ∧ A/κ i z≤Δ i ∧ d i (p i) z≤ε i ∧
    ∀u∈V i,0<κ i u→h i u-h i z≤A/κ i u-A/κ i z+ε i*d i z u
  have chooseMark:∀ᶠ i in l,∃z,good i z:=by
    filter_upwards [pg.eventually_gt_atTop 0,roof] with i pc bound
    have dc(x:s.carrier):Continuous (d i x):=by simp only [funext (scaled i x)];exact continuous_const.mul (continuous_const.dist continuous_id)
    have pr:IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
    have co:IsCompact (V i):=by
      apply (pr.isCompact_preimage (isCompact_closedBall (X i (p i)) 1)).of_isClosed_subset (isClosed_le (dc _) continuous_const)
      intro q inV
      exact mem_closedBall.mpr ((dist_comm _ _).trans_le ((chord i (p i) q).trans inV))
    have pin:p i∈V i:=by change d i (p i) (p i)≤1;rw [diag];norm_num
    have bp:h i (p i)≤B i:=bound _ pin
    have δp:0<Δ i:=by dsimp only [Δ];linarith only [bp,div_pos Ap pc]
    have ep:0<ε i:=Real.sqrt_pos.mpr δp
    have hc:Continuous (h i):=pr.continuous.inner continuous_const
    have cur(v:s.carrier):κ i v=surfaceCurvatureScale s.position v/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
    have ct:Continuous (κ i):=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
    obtain ⟨z,_,zp,toll,near,best⟩:=a_compact_one_sided_material_window_has_a_penalized_height_minus_reciprocal_curvature_maximizer_with_explicit_localization_and_all_competitor_comparison (d i) dc (diag i) (posD i) (tri i) (h i) (κ i) hc ct co (p i) pin Ap ep pc bound
    refine ⟨z,ep,zp,toll,near.trans ?_,best⟩
    exact (div_le_iff₀ ep).mpr (by rw [←sq];exact (Real.sq_sqrt δp.le).ge)
  let z:=fun i=>if yes:∃u,good i u then yes.choose else p i
  have ok:∀ᶠ i in l,good i (z i):=chooseMark.mono (fun i yes=>by dsimp only [z];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq yes))
  have near:Tendsto (fun i=>d i (p i) (z i)) l (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds es (Eventually.of_forall (fun i=>posD _ _ _)) (ok.mono (fun _ f=>f.2.2.2.1))
  have atw:Tendsto (fun i=>X i (z i)) l (𝓝 w):=by
    apply Metric.tendsto_nhds.mpr
    intro r rp
    filter_upwards [near.eventually_lt_const (half_pos rp),Metric.tendsto_nhds.mp pw (r/2) (half_pos rp)] with i nd here
    have mv:dist (X i (z i)) (X i (p i))≤d i (p i) (z i):=(dist_comm _ _).trans_le (chord i _ _)
    linarith only [dist_triangle (X i (z i)) (X i (p i)) w,mv,nd,here]
  have large:Tendsto (fun i=>κ i (z i)) l atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro L
    let K:=max L 1
    have kp:0<K:=zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [ok,dz.eventually_lt_const (div_pos Ap kp)] with i f small
    have paid:=f.2.2.1.trans_lt small
    have gt:K<κ i (z i):=lt_of_not_ge (fun no=>paid.not_ge (div_le_div_of_nonneg_left Ap.le f.2.1 no))
    exact (le_max_left _ _).trans gt.le
  refine ⟨z,ε,es,near,atw,large,ok.mono (fun _ f=>⟨f.1,f.2.1⟩),?_⟩
  intro K kp
  have short:Tendsto (fun i=>K/κ i (z i)) l (𝓝 0):=tendsto_const_nhds.div_atTop large
  filter_upwards [ok,near.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),short.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with i f close room u path up
  have bd:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (ap i) path
  change riemannianEDistOf g (z i) u≤ENNReal.ofReal ((K/κ i (z i))/a i) at bd
  rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (div_pos kp f.2.1).le (ap i).le),le_div_iff₀ (ap i)] at bd
  apply f.2.2.2.2 u _ up
  change d i (p i) u≤1
  have mv:d i (z i) u≤K/κ i (z i):=by rw [scaled,mul_comm];exact bd
  linarith only [tri i (p i) (z i) u,close,room,mv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_remote_curvature_core_asymptotically_touching_an_upper_ceiling_on_its_intrinsic_unit_ball_has_nearby_high_curvature_maximizers_with_vanishing_slope_error_in_all_fixed_true_path_windows
