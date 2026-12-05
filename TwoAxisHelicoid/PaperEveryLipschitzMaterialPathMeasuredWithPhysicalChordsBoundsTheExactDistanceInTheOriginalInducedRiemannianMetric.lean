import TwoAxisHelicoid.PaperAConformalParameterTransfersSharpLocalIntrinsicLipschitzBoundsAndSmoothGradientBoundsInBothDirections
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperLocalCenteredSpeedBoundsOnContinuousPathsControlTheirEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle Complex Laplacian InnerProductSpace Matrix
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private theorem original_centered_intrinsic_chords
    (s:PaperSurface)[PreconnectedSpace s.carrier](p:s.carrier){C:ℝ}(large:1<C):
    letI:=intrinsicSurfaceMetric s.physicalInducedMetric
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ w in 𝓝 p,dist w p≤C*dist (X w) (X p):=by
  let _:=intrinsicSurfaceMetric s.physicalInducedMetric
  intro X
  obtain ⟨_,_,_,_,charts⟩:=s.raw_normal_with_physical_harmonic_parameters
  obtain ⟨Φ,z,src,center,geo,_⟩:=charts p
  let Y:=s.position ∘ Φ
  let a:=fun w=>planePartial 1 Y w ⬝ᵥ planePartial 1 Y w
  let scale:=fun w=>Real.sqrt (a w)
  have met(w:ℂ)(hw:w∈Φ.source):=s.harmonic_parameter_bilinear_metric Φ hw (geo w hw).1 (geo w hw).2.1 (geo w hw).2.2
  have pa(w:ℂ)(hw:w∈Φ.source):0<a w:=(met w hw).1
  have pl(w:ℂ)(hw:w∈Φ.source):0<scale w:=Real.sqrt_pos.mpr (pa w hw)
  have continuousScale:ContinuousOn scale Φ.source:=by
    apply Real.continuous_sqrt.comp_continuousOn
    intro w hw
    have an:AnalyticAt ℝ Y w:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geo w hw).1 k)
    exact ((spatialDotBilinear.analyticAt_bilinear (_, _)).comp₂ (planePartial_analyticAt an 1) (planePartial_analyticAt an 1)).continuousAt.continuousWithinAt
  have law(w:ℂ)(hw:w∈Φ.source)(v:ℂ):s.physicalInducedMetric.inner (Φ w) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w v)=scale w^2*‖v‖^2:=by
    have sq:scale w^2=a w:=Real.sq_sqrt (pa w hw).le
    rw [sq];simpa only [real_inner_self_eq_norm_sq] using (met w hw).2 v v
  let F:=X ∘ Φ
  let D:=fderiv ℝ F z
  have zmd:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z:=(Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds src)).mdifferentiableAt (by simp)
  have derivF:HasFDerivAt F D z:=by
    have an:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geo z src).1 k)
    exact (coordinateToEuclidean.differentiableAt.comp z an.differentiableAt).hasFDerivAt
  have speed(v:ℂ):‖D v‖=scale z*‖v‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (pl z src).le (norm_nonneg _))).mp
    have eq:=s.physical_induced_metric_on_any_parameter Φ z zmd v v
    dsimp only at eq
    rw [real_inner_self_eq_norm_sq,law z src v] at eq
    simpa only [mul_pow] using eq.symm
  let η:=(C-1)/(C+1)
  have ep:0<η:=div_pos (sub_pos.mpr large) (by linarith)
  have ηeq:1+η=C*(1-η):=by dsimp [η];field_simp;ring
  have err:0<η*scale z:=mul_pos ep (pl z src)
  obtain ⟨r,rp,_,lip⟩:=conformal_parameter_has_local_intrinsic_lipschitz_constant_arbitrarily_close_to_its_metric_factor s.physicalInducedMetric Φ continuousScale pl law src err
  have within:∀ᶠ w in 𝓝 z,dist (Φ w) (Φ z)≤C*dist (F w) (F z):=by
    filter_upwards [ball_mem_nhds z rp,derivF.isLittleO.bound err] with w wr small
    have linear:=lip.dist_le_mul w wr z (mem_ball_self rp)
    rw [Real.coe_toNNReal _ (add_nonneg (pl z src).le err.le)] at linear
    have lo:(1-η)*(scale z*‖w-z‖)≤‖F w-F z‖:=by
      have rev:=norm_sub_norm_le (D (w-z)) (F w-F z)
      rw [norm_sub_rev (D (w-z)) (F w-F z),speed] at rev
      change ‖F w-F z-D (w-z)‖≤η*scale z*‖w-z‖ at small
      nlinarith only [rev,small]
    rw [dist_eq_norm w z] at linear
    have ub:(scale z+η*scale z)*‖w-z‖=(C*((1-η)*(scale z*‖w-z‖))):=by
      calc _=(1+η)*(scale z*‖w-z‖):=by ring
           _=_:=by rw [ηeq];ring
    rw [ub] at linear
    exact linear.trans (mul_le_mul_of_nonneg_left lo (zero_le_one.trans large.le))
  have tgt:p∈Φ.target:=center ▸ Φ.map_source' src
  have atp:Tendsto Φ.symm (𝓝 p) (𝓝 z):=by
    have ct:=Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_target.mem_nhds tgt)
    have eq:Φ.symm p=z:=by rw [←center];exact Φ.left_inv' src
    rwa [←eq]
  filter_upwards [atp.eventually within,Φ.open_target.mem_nhds tgt] with w est wt
  change dist (Φ (Φ.symm w)) (Φ z)≤C*dist (X (Φ (Φ.symm w))) (X (Φ z)) at est
  have inv:Φ (Φ.symm w)=w:=Φ.right_inv' wt
  rwa [inv,center] at est

/-- A uniform speed bound of the ambient image of any continuous material path gives the same bound in the genuine induced Riemannian distance. -/
theorem the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path
    (s:PaperSurface){p q:s.carrier}{R:ℝ}
    (path:HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) p q R):
    riemannianEDistOf s.physicalInducedMetric p q≤ENNReal.ofReal R:=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=intrinsicSurfaceMetric s.physicalInducedMetric
  obtain ⟨γ,K,cap,lip⟩:=path
  have rn:0≤R:=K.coe_nonneg.trans cap
  let X:=coordinateToEuclidean ∘ s.position
  have globalBound(C:ℝ)(large:1<C):dist q p≤C*R:=by
    have est:=unit_interval_centered_speed_bounds_control_endpoints γ (k:=C*(K:ℝ)) (fun t=>by
      filter_upwards [(γ.continuous.tendsto t).eventually (original_centered_intrinsic_chords s (γ t) large)] with u hu
      have h:=lip.dist_le_mul u t
      exact hu.trans ((mul_le_mul_of_nonneg_left h (zero_le_one.trans large.le)).trans_eq (mul_assoc _ _ _).symm))
    rw [γ.target,γ.source] at est
    exact est.trans (mul_le_mul_of_nonneg_left cap (zero_le_one.trans large.le))
  have close:dist q p≤R:=by
    by_contra! gap
    by_cases zero:R=0
    · have b:=globalBound 2 (by norm_num);linarith
    · have rp:0<R:=lt_of_le_of_ne rn (Ne.symm zero)
      let C:=(dist q p+R)/(2*R)
      have cp:1<C:=(lt_div_iff₀ (by positivity : 0<2*R)).mpr (by linarith)
      have eq:C*R=(dist q p+R)/2:=by dsimp [C];field_simp
      have b:=globalBound C cp;linarith
  rw [←intrinsicSurfaceMetric_edist,edist_dist,dist_comm]
  exact ENNReal.ofReal_le_ofReal close
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path
