import TwoAxisHelicoid.PaperQuadraticCurvatureDecayOnAnActualOriginalEndForcesAUniformHalfStableCutoffWithQuadraticBadAreaAndLogarithmicEnergyOnEveryTruncatedExterior
import TwoAxisHelicoid.LocalIsometryFiberKato
import TwoAxisHelicoid.IntrinsicGaussianContinuity
set_option maxHeartbeats 1500000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On every original surface with quadratic curvature decay, all bounded
smooth tests in a fixed truncated exterior satisfy the half-stability
inequality up to one logarithmic error. The coefficient of the test
Dirichlet energy can be taken arbitrarily close to one. -/
theorem all_true_original_exterior_tests_have_a_uniform_logarithmic_defect_in_the_half_stability_inequality
    (s:PaperSurface)(o:s.carrier){C R:ℝ}
    (decay:∀q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    let X:=coordinateToEuclidean ∘ s.position
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃B>0,∀ε:ℝ,0<ε→∃J>0,∀t:ℝ,16≤t→∀f:s.carrier→ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→(∀q,|f q|≤1)→
      tsupport f⊆{q|B<dist (X q) (X o) ∧ dist (X q) (X o)<t}→
      (∫q,(-surfaceGaussianCurvature g q)*(f q)^2 ∂μ)≤
        (1+ε)*(∫q,normGradSqFun (I:=𝓘(ℝ,ℂ)) g f q ∂μ)+J*(1+Real.log t):=by
  classical
  intro X g μ
  let _:=s.physical_sigmaCompactSpace
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  obtain ⟨H,_,B,bp,cut⟩:=quadratic_curvature_decay_on_the_original_surface_gives_half_stable_cutoffs_on_all_truncated_exteriors_with_uniform_area_curvature_and_dirichlet_bounds s o decay
  refine ⟨B,bp,?_⟩
  intro ε ep
  let a:=pstarLemmaDEnergySlope H 0
  let b:=pstarLemmaDEnergyConst H 0
  let c:=pstarLemmaDCurvSlope H 0
  let d:=pstarLemmaDCurvConst H 0
  let u:=1+1/ε
  have up:0<u:=by dsimp [u];positivity
  let J:=u*(|a|+|b|)+|c|+|d|+1
  have jp:0<J:=by dsimp [J];positivity
  refine ⟨J,jp,?_⟩
  intro t large f sf cf unit supp
  obtain ⟨ψ,Ω,sp,rng,_,_,inc,_,bad,ie,err,stable⟩:=cut t large
  let T:Set s.carrier:={q|B<dist (X q) (X o) ∧ dist (X q) (X o)<t}
  let V:=fun q=> -surfaceGaussianCurvature g q
  let E:=normGradSqFun (I:=𝓘(ℝ,ℂ)) g
  let A:=T∩{q|ψ q<1}
  let h:=fun q=>f q*ψ q
  have sh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h:=sf.mul sp
  have ch:HasCompactSupport h:=cf.mul_right
  have hh:tsupport h⊆Ω:=fun q hq=>inc ⟨supp (tsupport_mul_subset_left hq),tsupport_mul_subset_right hq⟩
  have cv:Continuous V:=(surfaceGaussianCurvature_continuous g).neg
  have vp(q:s.carrier):0≤V q:=by
    change 0≤ -surfaceGaussianCurvature g q
    rw [← minimal_nonpos_curv_scale_sq g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q];exact sq_nonneg _
  have mass(k:s.carrier→ℝ)(sk:Continuous k)(ck:HasCompactSupport k):Integrable (fun q=>V q*(k q)^2) μ:=by
    have kcont:Continuous (fun q=>V q*(k q)^2):=cv.mul (sk.pow 2)
    have ksup:HasCompactSupport (fun q=>V q*(k q)^2):=by
      simp only [pow_two]
      exact ck.mul_right.mul_left
    exact kcont.integrable_of_hasCompactSupport ksup
  have grad(k:s.carrier→ℝ)(sk:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ k)(ck:HasCompactSupport k):Integrable (E k) μ:=
    (normGradSqFun_continuous g sk).integrable_of_hasCompactSupport (normGradSqFun_compact g ck)
  have vfh:=mass h sh.continuous ch
  have ef:=grad f sf cf
  have eh:=grad h sh ch
  have tested:=stable h sh ch hh
  change 0≤∫q,(E h q-V q*(h q)^2) ∂μ at tested
  rw [integral_sub eh vfh] at tested
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have co:Continuous (fun q=>dist (X q) (X o)):=emb.continuous.dist continuous_const
  have ma:MeasurableSet A:=(((isOpen_lt continuous_const co).inter (isOpen_lt co continuous_const)).inter
    (isOpen_lt sp.continuous continuous_const)).measurableSet
  have ai:IntegrableOn V A μ:=(cv.continuousOn.integrableOn_compact (μ:=μ) (emb.isProperMap.isCompact_preimage (isCompact_closedBall (X o) t))).mono_set
    (fun q hq=>mem_closedBall.mpr hq.1.2.le)
  have nonneg:0≤Real.log t:=Real.log_nonneg (by linarith)
  have av:(∫q,A.indicator V q ∂μ)≤|c| *Real.log t+|d|:=by
    rw [integral_indicator ma]
    change (∫⁻q in A,ENNReal.ofReal (V q) ∂μ)≤ENNReal.ofReal (c*Real.log t+d) at bad
    rw [←ofReal_integral_eq_lintegral_ofReal ai (Eventually.of_forall vp)] at bad
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤ |c| *Real.log t+|d|)).mp
    exact bad.trans (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) nonneg) (le_abs_self _)))
  have haveF(q:s.carrier):(f q)^2≤1:=by
    rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) (unit q) 2).trans_eq (one_pow _)
  have larger:(∫q,V q*(f q)^2 ∂μ)≤(∫q,V q*(h q)^2 ∂μ)+(∫q,A.indicator V q ∂μ):=by
    rw [←integral_add vfh (ai.integrable_indicator ma)]
    apply integral_mono (mass f sf.continuous cf) (vfh.add (ai.integrable_indicator ma))
    intro q
    change V q*(f q)^2≤V q*(h q)^2+A.indicator V q
    by_cases hit:q∈A
    · rw [indicator_of_mem hit]
      exact (mul_le_mul_of_nonneg_left (haveF q) (vp q) |>.trans_eq (mul_one _)).trans (le_add_of_nonneg_left (mul_nonneg (vp q) (sq_nonneg _)))
    · rw [indicator_of_notMem hit,add_zero]
      by_cases near:q∈T
      · have eqn:ψ q=1:=le_antisymm (rng q).2 (le_of_not_gt (fun hq=>hit ⟨near,hq⟩))
        simp only [h,eqn,mul_one,le_rfl]
      · have zero:f q=0:=image_eq_zero_of_notMem_tsupport (fun hq=>near (supp hq))
        simp [h,zero]
  have scale(q:s.carrier):E h q≤(1+ε)*E f q+u*E ψ q:=by
    have le:=pstar_normGradSqFun_mul_le_weighted g (sf.mdifferentiableAt (by simp)) (sp.mdifferentiableAt (by simp)) (x:=q) ep
    have one:(ψ q)^2≤1:=(pow_le_pow_left₀ (rng q).1 (rng q).2 2).trans_eq (one_pow _)
    apply le.trans
    exact add_le_add (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left one (by linarith : 0≤1+ε)).trans_eq (mul_one _)) (normGradSqFun_nonneg _ _ _))
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (haveF q) up.le).trans_eq (mul_one _)) (normGradSqFun_nonneg _ _ _))
  have power:=integral_mono eh ((ef.const_mul (1+ε)).add (ie.const_mul u)) scale
  change (∫q,E h q ∂μ)≤∫q,((1+ε)*E f q+u*E ψ q) ∂μ at power
  rw [integral_add (ef.const_mul _) (ie.const_mul _),integral_const_mul,integral_const_mul] at power
  have extra:u*(∫q,E ψ q ∂μ)≤u*(|a| *Real.log t+|b|):=mul_le_mul_of_nonneg_left
    (err.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a) nonneg) (le_abs_self b))) up.le
  have excess:u*(|a| *Real.log t+|b|)+(|c| *Real.log t+|d|)≤J*(1+Real.log t):=by
    dsimp [J]
    nlinarith only [mul_nonneg (mul_nonneg up.le (abs_nonneg b)) nonneg,mul_nonneg (abs_nonneg d) nonneg,
      mul_nonneg up.le (abs_nonneg a),abs_nonneg c,nonneg]
  change (∫q,V q*(f q)^2 ∂μ)≤(1+ε)*(∫q,E f q ∂μ)+J*(1+Real.log t)
  linarith only [larger,tested,power,av,extra,excess]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_true_original_exterior_tests_have_a_uniform_logarithmic_defect_in_the_half_stability_inequality


