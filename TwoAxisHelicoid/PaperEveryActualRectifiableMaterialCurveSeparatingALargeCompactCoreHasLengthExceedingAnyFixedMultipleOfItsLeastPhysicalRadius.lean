import TwoAxisHelicoid.PaperTheIntegratedPhysicalGradientOfEverySmoothCutoffEnclosingALargeEnoughOriginalCoreExceedsAnyLinearRadiusBound
import TwoAxisHelicoid.PaperEveryCompactOriginalMaterialSetHasOneSmallRadiusAtWhichTheWholeAmbientBallAreaHasAUniversalQuadraticBound
import TwoAxisHelicoid.PaperTheImageOfAnyFiniteVariationMaterialCurveHasFineBallCoversWhoseNumberTimesRadiusIsAtMostItsPhysicalLengthPlusRadius
import TwoAxisHelicoid.PaperSmoothEuclideanCutoffsVanishAlongFiniteBallCoversWithPhysicalDerivativeCostBoundedByTheActiveBalls
set_option maxHeartbeats 650000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology Manifold InnerProductSpace Metric MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal unitInterval
open DifferentialGeometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The physical length of every sufficiently distant compact-core
separator exceeds any prescribed multiple of its inner physical radius.
The trace may merely be continuous. It need only contain the frontier
of the compact side, and an upper bound on its physical radius is unnecessary. -/
theorem every_material_curve_enclosing_a_large_enough_original_core_has_length_greater_than_any_linear_multiple_of_its_inner_physical_radius
    (s:PaperSurface)(A:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃b>0,∃R₀>0,∀R≥R₀,∀Ω:Set s.carrier,IsOpen Ω→IsCompact (closure Ω)→
      (∀p,‖X p‖≤b→p∈Ω)→∀γ:C(unitInterval,s.carrier),frontier Ω⊆range γ→
      (∀t,R≤‖X (γ t)‖)→ENNReal.ofReal (A*R)<eVariationOn (X ∘ γ) univ:=by
  classical
  intro X
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let μ:=s.physicalRiemannianArea
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨C,cp,balls⟩:=s.small_whole_physical_balls_have_a_universal_quadratic_area_bound_uniformly_on_each_compact_set
  obtain ⟨D,dp,masks⟩:=there_are_smooth_euclidean_cutoffs_around_arbitrary_finite_ball_covers_with_uniform_first_derivative_cost
  let J:=9*D*C
  have jp:0<J:=by dsimp [J];positivity
  obtain ⟨b,bp,obstacle⟩:=each_smooth_original_cutoff_enclosing_a_large_enough_fixed_core_has_arbitrarily_large_physical_total_gradient_per_transition_radius s (2*J*(|A|+1))
  refine ⟨b,bp,4*b+1,by positivity,?_⟩
  intro R rb Ω op compact core γ edge far
  have rp:0<R:=by linarith
  by_contra! short
  let y:=X ∘ γ
  let L:=(eVariationOn y univ).toReal
  have finite:(eVariationOn y univ)≠⊤:=(short.trans_lt ENNReal.ofReal_lt_top).ne
  have length:L≤|A| * R:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top (short.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self A) rp.le)))).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg A) rp.le))
  obtain ⟨h,hp,area⟩:=balls (range γ) (isCompact_range γ.continuous)
  let d:=min (R/16) (h/8)
  have small:0<d:=lt_min (by positivity) (by positivity)
  have dR:d≤R/16:=min_le_left _ _
  have dh:d≤h/8:=min_le_right _ _
  obtain ⟨n,t,count,cover⟩:=each_finite_variation_path_has_fine_ball_covers_with_number_times_radius_at_most_length_plus_radius y finite small
  let c:=fun i:Fin n=>y (t i)
  obtain ⟨F,sF,fpos,zero,unit,df⟩:=masks n c small
  let f:=Ω.indicator (F ∘ X)
  have germ(p:s.carrier):(f=ᶠ[𝓝 p] (fun _=>0)) ∨ (f=ᶠ[𝓝 p] (F ∘ X)):=by
    by_cases inside:p∈Ω
    · right
      filter_upwards [op.mem_nhds inside] with q hq
      exact indicator_of_mem hq _
    left
    by_cases cl:p∈closure Ω
    · have edgep:p∈frontier Ω:=by rw [frontier,op.interior_eq];exact ⟨cl,inside⟩
      obtain ⟨u,eu⟩:=edge edgep
      have covered:∃i:Fin n,dist (X p) (c i)<d:=eu ▸ cover u
      filter_upwards [emb.continuous.continuousAt.eventually (zero (X p) covered)] with q hq
      by_cases v:q∈Ω
      · exact (indicator_of_mem v _).trans hq
      · exact indicator_of_notMem v _
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds cl] with q hq
      exact indicator_of_notMem (fun v=>hq (subset_closure v)) _
  have smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (F ∘ X):=sF.contMDiff.comp s.physical_position_smooth_immersion.1
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f:=by
    intro p
    rcases germ p with h|h
    · exact contMDiffAt_const.congr_of_eventuallyEq h
    · exact (smooth p).congr_of_eventuallyEq h
  have fc:HasCompactSupport f:=compact.of_isClosed_subset (isClosed_tsupport _) (closure_mono (support_indicator_subset ..))
  have fpositive(p:s.carrier):0≤f p:=indicator_nonneg (fun q _=>fpos (X q)) _
  have fr(i:Fin n):R≤‖c i‖:=far (t i)
  have base(p:s.carrier)(near:‖X p‖≤b):f p=1:=by
    rw [show f p=F (X p) from indicator_of_mem (core p near) _]
    apply unit
    intro i
    have tri:=dist_triangle (c i) (X p) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (c i) (X p)] at tri
    linarith only [tri,near,rb,dR,fr i,bp]
  let V:=fun i:Fin n=>X ⁻¹' ball (c i) (3*d)
  let weight:=fun (i:Fin n)=>(V i).indicator (fun _:s.carrier=>(1:ℝ))
  let G:=fun p:s.carrier=>(D/d)*∑i:Fin n,weight i p
  have meas(i:Fin n):MeasurableSet (V i):=emb.continuous.measurable isOpen_ball.measurableSet
  have cap(i:Fin n):μ (V i)≤ENNReal.ofReal (C*(3*d)^2):=area (γ (t i)) (mem_range_self _) _ (by positivity) (by linarith)
  have integ(i:Fin n):Integrable (weight i) μ:=((integrable_indicator_iff (meas i)).mpr (integrableOn_const (cap i |>.trans_lt ENNReal.ofReal_lt_top |>.ne)))
  have gi:Integrable G μ:=(integrable_finsetSum _ (fun i _=>integ i)).const_mul _
  have gp(p:s.carrier):0≤G p:=mul_nonneg (div_nonneg dp.le small.le) (Finset.sum_nonneg (fun i _=>indicator_nonneg (fun _ _=>zero_le_one) p))
  have vanish(p:s.carrier)(lo:‖X p‖<R/2):G p=0:=by
    have none(i:Fin n):p∉V i:=by
      intro closer
      have tri:=dist_triangle (c i) (X p) 0
      rw [dist_zero_right,dist_zero_right,dist_comm (c i) (X p)] at tri
      change dist (X p) (c i)<3*d at closer
      linarith only [fr i,tri,closer,lo,dR,rp]
    change (D/d)*(∑i:Fin n,weight i p)=0
    rw [Finset.sum_eq_zero (fun i _=>indicator_of_notMem (none i) _),mul_zero]
  have derivative(p:s.carrier)(v:TangentSpace 𝓘(ℝ,ℂ) p):
      let u:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v
      let z:ℝ:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p v
      |z|≤G p*‖u‖:=by
    intro u z
    rcases germ p with h|h
    · have vz:z=0:=by dsimp [z];rw [h.mfderiv_eq];simp;rfl
      rw [vz,abs_zero];exact mul_nonneg (gp p) (norm_nonneg _)
    · have chain:=((sF.differentiable (by simp) (X p)).hasFDerivAt.hasMFDerivAt.comp p (s.physical_position_smooth_immersion.1.mdifferentiable (by simp) p).hasMFDerivAt)
      have vz:z=fderiv ℝ F (X p) u:=by dsimp [z,u];rw [h.mfderiv_eq,chain.mfderiv];rfl
      rw [vz]
      exact df (X p) u
  have lower:=obstacle (half_pos rp) f sf fc fpositive base G gi gp vanish derivative
  have upper:(∫p,G p ∂μ)≤J*((n:ℝ)*d):=by
    change (∫p,(D/d)*∑i:Fin n,weight i p ∂μ)≤_
    rw [integral_const_mul,integral_finsetSum _ (fun i _=>integ i)]
    have single(i:Fin n):(∫p,weight i p ∂μ)≤C*(3*d)^2:=by
      rw [show (∫p,weight i p ∂μ)=μ.real (V i) by dsimp [weight];rw [integral_indicator (meas i),setIntegral_const];simp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cap i)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    calc
      _≤(D/d)*(∑_i:Fin n,C*(3*d)^2):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>single i)) (div_nonneg dp.le small.le)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp [J];field_simp;ring
  have cnt:(n:ℝ)*d≤(|A|+1)*R:=by linarith only [count,length,dR,rp]
  have fin:=upper.trans (mul_le_mul_of_nonneg_left cnt jp.le)
  change 2*J*(|A|+1)*(R/2)<∫p,G p ∂μ at lower
  linarith only [lower,fin]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_material_curve_enclosing_a_large_enough_original_core_has_length_greater_than_any_linear_multiple_of_its_inner_physical_radius
