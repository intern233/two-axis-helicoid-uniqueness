import TwoAxisHelicoid.PaperAHarmonicCoordinateOnTheUpperHalfOfAClosedDiskWithConstantDiameterTraceHasAGenuineHarmonicOddContinuationAcrossThatEntireDiameter
import TwoAxisHelicoid.ConformalDomainStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate RealInnerProductSpace

theorem a_physically_harmonic_conformal_immersed_upper_half_disk_cannot_have_one_constant_continuous_spatial_diameter
    {R:ℝ}(rp:0<R){X:ℂ→SurfaceEuclideanSpace}{w:SurfaceEuclideanSpace}
    (ct:ContinuousOn X (closedBall 0 R∩{z:ℂ|0≤z.im}))
    (interior_data:∀z∈ball 0 R∩{q:ℂ|0<q.im},HarmonicAt X z ∧
      (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧
      Injective (fderiv ℝ X z)):
    ¬∀z∈closedBall (0:ℂ) R,z.im=0 → X z=w:=by
  intro collapsed
  let U:=ball (0:ℂ) R∩{q:ℂ|0<q.im}
  let Y:=surfaceCartesianEquiv ∘ X
  let c:=surfaceCartesianEquiv w
  let V:=fun j:Fin 3=>fun z:ℂ=>Y z j-c j
  have uo:IsOpen U:=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have data(z:ℂ)(hz:z∈U):=euclidean_coordinate_data_of_harmonic_conformal (interior_data z hz).1 (interior_data z hz).2.1
  have ext(j:Fin 3):∃F:ℂ→ℝ,HarmonicOnNhd F (ball 0 R) ∧ ContinuousOn F (closedBall 0 R) ∧
      EqOn F (V j) U ∧ (∀z:ℂ,F (conj z)= -F z):=by
    apply a_continuous_upper_half_disk_harmonic_coordinate_with_zero_diameter_trace_has_an_odd_harmonic_continuation rp
    · exact ((continuous_apply j).comp_continuousOn (surfaceCartesianEquiv.continuous.comp_continuousOn ct)).sub continuousOn_const
    · exact fun z hz=>((data z hz).1 j).sub (harmonicAt_const (c:=c j))
    · intro z hz zi
      change (surfaceCartesianEquiv (X z)) j-(surfaceCartesianEquiv w) j=0
      rw [collapsed z hz zi,sub_self]
  choose F fh fc fe odd using ext
  let A:=fun j:Fin 3=>scalarComplexCoefficient (F j)
  have an(j:Fin 3):AnalyticOnNhd ℂ (A j) (ball 0 R):=fun z hz=>scalarComplexCoefficient_analyticAt (fh j z hz)
  have eq(z:ℂ)(hz:z∈U)(j:Fin 3):A j z=immersionComplexCoefficient Y z j:=by
    have near:F j=ᶠ[𝓝 z] V j:=by filter_upwards [uo.mem_nhds hz] with b hb using fe j hb
    have der:=near.fderiv_eq (𝕜:=ℝ)
    have ha:=((data z hz).1 j).1.differentiableAt (by norm_num)
    have vd:fderiv ℝ (V j) z=fderiv ℝ (fun b=>Y b j) z:=(ha.hasFDerivAt.sub_const _).fderiv
    simp only [A,immersionComplexCoefficient,scalarComplexCoefficient,der,vd]
  let N:=fun z=>(A 0 z)^2+(A 1 z)^2+(A 2 z)^2
  have n_an:AnalyticOnNhd ℂ N (ball 0 R):=fun z hz=>(((an 0 z hz).pow 2).add ((an 1 z hz).pow 2)).add ((an 2 z hz).pow 2)
  let z₀:ℂ:=(R/2:ℝ)*I
  have zu:z₀∈U:=by
    constructor
    · simp only [z₀,mem_ball,dist_zero_right,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_pos (half_pos rp)]
      linarith
    · change 0<z₀.im
      simpa [z₀] using half_pos rp
  have n_zero:EqOn N 0 (ball (0:ℂ) R):=by
    apply n_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0:ℂ) R).isPreconnected zu.1
    apply Filter.Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (uo.mem_nhds zu)] with t ht
    change (A 0 t)^2+(A 1 t)^2+(A 2 t)^2=0
    simp only [eq t ht]
    exact immersionComplexCoefficient_null (data t ht).2
  have real_zero(j:Fin 3)(x:ℝ):F j (x:ℂ)=0:=by
    have h:=odd j (x:ℂ)
    rw [conj_ofReal] at h
    linarith
  have dx (j:Fin 3)(x:ℝ)(hx:(x:ℂ)∈ball 0 R):fderiv ℝ (F j) (x:ℂ) 1=0:=by
    have der:=((fh j _ hx).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x ofRealCLM.hasDerivAt
    have e:(F j ∘ fun b:ℝ=>(b:ℂ))=fun _=>0:=funext (real_zero j)
    have d:=der.deriv
    change deriv (F j ∘ fun b:ℝ=>(b:ℂ)) x=_ at d
    simpa only [e,deriv_const',ofRealCLM_apply,ofReal_one] using d.symm
  have a_zero_real(x:ℝ)(hx:(x:ℂ)∈ball 0 R)(j:Fin 3):A j x=0:=by
    have p:=congrArg Complex.re (n_zero hx)
    change ((A 0 x)^2+(A 1 x)^2+(A 2 x)^2).re=0 at p
    let b:=fun k:Fin 3=>fderiv ℝ (F k) (x:ℂ) I
    have av(k:Fin 3):A k x= -I*(b k:ℂ):=by simp only [A,scalarComplexCoefficient,dx k x hx,ofReal_zero,zero_sub,neg_mul,b]
    simp only [av,Complex.add_re,pow_two,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,ofReal_im,ofReal_re] at p
    have q0:(b 0)^2=0:=by nlinarith only [p,sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]
    have q1:(b 1)^2=0:=by nlinarith only [p,sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]
    have q2:(b 2)^2=0:=by nlinarith only [p,sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]
    have q(k:Fin 3):b k=0:=by fin_cases k;exact (sq_eq_zero_iff).mp q0;exact (sq_eq_zero_iff).mp q1;exact (sq_eq_zero_iff).mp q2
    rw [av,q];simp
  have bottom (j:Fin 3):EqOn (A j) 0 (ball 0 R):=by
    apply (an j).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self rp)
    have conv:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[≠] 0) (𝓝[≠] (0:ℂ)):=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.mpr ht
    intro nonzero
    obtain ⟨t,ht,hne⟩:=((conv.eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ rp))).and (conv.eventually nonzero)).exists
    exact hne (a_zero_real t ht j)
  have xdiff: DifferentiableAt ℝ X z₀:=(interior_data z₀ zu).1.1.differentiableAt (by norm_num)
  have yd:=surfaceCartesianEquiv.hasFDerivAt.comp z₀ xdiff.hasFDerivAt
  have inj:Injective (fderiv ℝ Y z₀):=by
    rw [show fderiv ℝ Y z₀=_ from yd.fderiv]
    exact surfaceCartesianEquiv.injective.comp (interior_data z₀ zu).2.2
  apply immersionComplexCoefficient_regular yd.differentiableAt inj
  funext j
  exact (eq z₀ zu j).symm.trans (bottom j zu.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physically_harmonic_conformal_immersed_upper_half_disk_cannot_have_one_constant_continuous_spatial_diameter
