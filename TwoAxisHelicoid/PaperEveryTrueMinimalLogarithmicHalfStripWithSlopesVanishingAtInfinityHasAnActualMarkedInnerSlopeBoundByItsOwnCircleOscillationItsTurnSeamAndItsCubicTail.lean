import TwoAxisHelicoid.PaperTheActualCartesianGaussSlopeOnAUnitLogDiskSatisfiesLinearGradientAndCubicCauchyRiemannBoundsDirectlyFromItsMinimalLogHeightAndAUniformPhysicalSlopeBound
import TwoAxisHelicoid.PaperTheCartesianSlopeOfAnActualShallowGraphIsLipschitzInItsStereographicNormalAndItsAngularMomentDriftHasAnAbsoluteCubicSlopeBound
import TwoAxisHelicoid.PaperEveryConvexLogarithmicWindowOfOverlappingTrueSmallSlopeCartesianMinimalGraphsHasOneDominantHorizontalCoordinateAndOneConsistentlyOrientedHolomorphicGaussMap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ComplexConjugate ContDiff

theorem a_true_convex_logarithmic_minimal_window_has_a_normalized_global_dominant_coordinate_for_its_translated_actual_cartesian_slope
    {Ω:Set ℂ}(op:IsOpen Ω)(cv:Convex ℝ Ω)(h:ℂ→ℝ)(a:ℂ)
    (data:∀z∈Ω,∀w∈ball (z+a) 1,ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ ‖materialCartesianSlopeOfLogHeight h 1 w‖≤1/3):
    let p:=fun z=>materialCartesianSlopeOfLogHeight h 1 (z+a)
    let Q:=fun z=>Complex.exp (z+a)
    let G:=fun z=>conj (utsMgGauss (p z))
    ∃W:ℂ→ℂ,W 0=Q 0 ∧ ∀z∈Ω, ContDiffAt ℝ 2 W z ∧
      (∀v,fderiv ℝ W z v=v*Q z-horizontalGraphConjugateError (p z) (v*Q z)) ∧
      ∃A:ℂ→ℂ,AnalyticAt ℂ A (W z) ∧ G=ᶠ[𝓝 z] A ∘ W:=by
  intro p Q G
  have dQ (z:ℂ): HasDerivAt Q (Q z) z:=by
    simpa only [Function.comp_def,id_eq,mul_one] using (Complex.hasDerivAt_exp (z+a)).comp z ((hasDerivAt_id' z).add_const a)
  have cQ:ContDiff ℝ ∞ Q:=Complex.contDiff_exp.comp (contDiff_id.add contDiff_const)
  have charts (z:ℂ)(hz:z∈Ω) : ∃u:ℂ→ℝ,(p=ᶠ[𝓝 z] utsMgGrad u ∘ Q) ∧
      ∀ᶠ y in 𝓝 (Q z),ContDiffAt ℝ ∞ u y ∧ MinimalGraphEquation u y ∧ ‖utsMgGrad u y‖≤1/3:=by
    obtain ⟨u,eq,all⟩:=each_true_unit_logarithmic_minimal_graph_disk_has_an_actual_cartesian_minimal_chart_on_one_eighth_of_the_projection_radius_with_exact_slope_germ h (z+a) (data z hz)
    have cp:Tendsto (fun w:ℂ=>w+a) (𝓝 z) (𝓝 (z+a)):=continuousAt_id.add continuousAt_const
    refine ⟨u,eq.comp_tendsto cp,?_⟩
    have qp:0<‖Q z‖:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
    filter_upwards [ball_mem_nhds (Q z) (show 0<‖Q z‖/8 by positivity)] with w hw
    exact all w hw
  obtain ⟨V,gl⟩:=a_convex_window_of_actual_small_slope_cartesian_minimal_graphs_has_a_global_dominant_coordinate_with_the_true_finite_gauss_holomorphic_in_that_same_coordinate op cv (fun _ _=>cQ.contDiffAt) charts
  let c:=Q 0-V 0
  let W:=fun z=>V z+c
  refine ⟨W,by dsimp [W,c];abel,?_⟩
  intro z hz
  obtain ⟨sw,dw,A,ag,germ⟩:=gl z hz
  refine ⟨(sw.of_le (by simp)).add contDiffAt_const,?_,fun w=>A (w-c),?_,?_⟩
  · intro v
    rw [show fderiv ℝ W z=_ from (dw.add_const c).fderiv]
    rw [ContinuousLinearMap.comp_apply,((dQ z).hasFDerivAt.restrictScalars ℝ).fderiv,dominantHorizontalGraphForm_apply]
    rfl
  · have az:AnalyticAt ℂ A (W z-c):=by simpa [W] using ag
    exact AnalyticAt.comp (f:=fun w:ℂ=>w-c) (x:=W z) az (analyticAt_id.sub analyticAt_const)
  · filter_upwards [germ] with w hw
    change upwardDominantGauss (p w)=A ((V w+c)-c)
    rw [add_sub_cancel_right];exact hw

theorem on_a_genuine_infinite_minimal_logarithmic_strip_with_vanishing_outer_slope_the_inner_mark_is_bounded_by_the_actual_inner_circle_oscillation_the_seam_and_the_cube_of_the_actual_tail_slope
    {Ω:Set ℂ}(op:IsOpen Ω)(cv:Convex ℝ Ω)(h:ℂ→ℝ)(a:ℂ){ρ e S δ:ℝ}(rp:0<ρ)(scale:Complex.exp a=(ρ:ℂ))
    (ep:0≤e)(small:e≤1/16)(sp:0≤S)(dp:0≤δ)
    (data:∀z∈Ω,∀w∈ball (z+a) 1,ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ ‖materialCartesianSlopeOfLogHeight h 1 w‖≤1/3):
    let k:=2*Real.pi
    let K:=Icc (0:ℝ) k
    let Z:=physicalSpiralLogPoint
    let p:=fun z=>materialCartesianSlopeOfLogHeight h 1 (z+a)
    (∀x≥0,∀t∈K,Z x t∈Ω ∧ ‖p (Z x t)‖≤e) →
    (∀x≥0,‖p (Z x k)-p (Z x 0)‖≤S*Real.exp (-(3/4)*x)) →
    (∀t∈K,‖p (Z 0 t)-p (Z 0 0)‖≤δ) →
    (∀v>0,∃T≥0,∀t∈K,‖p (Z T t)‖≤v) →
    ‖p (Z 0 0)‖≤6000*(S+δ+e^3):=by
  intro k K Z p onband seam inner outer
  have kp:0<k:=by dsimp [k];positivity
  have kl:1≤k:=by dsimp [k];linarith only [Real.pi_gt_three]
  have kh:k≤8:=by dsimp [k];linarith only [Real.pi_lt_four]
  have tk:(0:ℝ)∈K:=⟨le_rfl,kp.le⟩
  have eta:(1+k)*(2*e^2)≤1/2:=by
    have er:=(sq_le_sq₀ ep (by norm_num : 0≤(1/16:ℝ))).mpr small
    nlinarith only [mul_le_mul_of_nonneg_right kh (show 0≤2*e^2 by positivity),er]
  obtain ⟨W,base,stage⟩:=a_true_convex_logarithmic_minimal_window_has_a_normalized_global_dominant_coordinate_for_its_translated_actual_cartesian_slope op cv h a data
  let Q:=materialHorizontalLogProjection ρ
  have q (z:ℂ):exp (z+a)=Q z:=by rw [exp_add,scale];rfl
  have at0:Z 0 0=0:=rfl
  have zs (x:ℝ):Z x k=Z x 0+(2*Real.pi:ℝ) • I:=by apply Complex.ext <;> simp [Z,physicalSpiralLogPoint,k,Complex.real_smul]
  have same (x:ℝ):Q (Z x k)=Q (Z x 0):=by
    change exp (Z x k)*(ρ:ℂ)=exp (Z x 0)*(ρ:ℂ)
    rw [zs,exp_add,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one]
  by_contra! large
  let v:=(‖p (Z 0 0)‖-6000*(S+δ+e^3))/24002
  have vp:0<v:=by dsimp [v];linarith only [large]
  obtain ⟨T,tp,far⟩:=outer v vp
  have base₀:‖p (Z 0 0)‖≤e:=(onband 0 le_rfl 0 tk).2
  have base₁:‖p (Z T 0)‖≤e:=(onband T tp 0 tk).2
  have diff:‖p (Z T 0)-p (Z 0 0)‖≤6000*(S+(δ+2*v)+e^3):=by
    apply the_proven_one_turn_moment_drift_implies_an_absolute_cartesian_slope_bound_by_the_two_circle_errors_and_the_cube_of_the_uniform_slope ep (by linarith) (by positivity) sp kl kh base₁ base₀
    apply for_a_true_graph_with_its_dominant_horizontal_primitive_the_stereographic_gauss_drift_between_marks_is_uniformly_controlled_by_end_circle_oscillations_exponentially_decaying_slope_separation_and_the_cube_of_the_slope_bound W p tp kp rp ep (by linarith) sp (p (Z 0 0)) (p (Z T 0)) base₀ base₁ eta _ _ (fun x _=>same x)
    · intro t ht
      exact ⟨(inner t ht).trans (by linarith only [vp]), (norm_sub_le _ _).trans (by linarith only [far t ht,far 0 tk,dp])⟩
    · intro x hx
      exact seam x hx.1
    · change W (Z 0 0)=Q (Z 0 0)
      rw [at0];exact base.trans (q 0)
    · intro x hx t ht
      obtain ⟨w,f,A,ag,gg⟩:=stage _ (onband x hx.1 t ht).1
      exact ⟨w,(onband x hx.1 t ht).2,fun v=>by simpa only [q] using f v,A,ag,gg⟩
  have tri:=norm_sub_norm_le (p (Z 0 0)) (p (Z T 0))
  rw [norm_sub_rev] at tri
  dsimp [v] at diff
  have f:=far 0 tk
  dsimp [v] at f
  linarith only [large,diff,tri,f]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_genuine_infinite_minimal_logarithmic_strip_with_vanishing_outer_slope_the_inner_mark_is_bounded_by_the_actual_inner_circle_oscillation_the_seam_and_the_cube_of_the_actual_tail_slope
