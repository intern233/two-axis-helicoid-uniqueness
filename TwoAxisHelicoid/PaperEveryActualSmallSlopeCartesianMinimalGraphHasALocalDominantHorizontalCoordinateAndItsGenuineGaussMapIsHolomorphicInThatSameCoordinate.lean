import TwoAxisHelicoid.PaperTheDominantHorizontalDifferentialOnAnActualFiniteGaussMinimalGraphParameterIsTheConjugateParameterDifferentialDividedByTwo
import TwoAxisHelicoid.PaperAContinuousTrueMaterialInverseOfANoncriticalHorizontalHolomorphicCoordinateIsAutomaticallyHolomorphicAndItsConjugatedVersionWorksForTheOppositeOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff

/-- The dominant coordinate and its Gauss germ are developed on one and the
same true minimal graph.  The upward orientation refers to the Cartesian
projection, including when the conformal parameter of the graph is reversed. -/
theorem every_actual_small_slope_minimal_graph_has_a_dominant_horizontal_coordinate_and_a_holomorphic_gauss_germ_in_that_same_coordinate
    {u:ℂ→ℝ}{a:ℂ}{R:ℝ}(rp:0<R)(smooth:∀z∈ball a R,ContDiffAt ℝ ∞ u z)
    (minimal:∀z∈ball a R,MinimalGraphEquation u z)
    (small:∀z∈ball a R,‖utsMgGrad u z‖≤1/3):
    ∃W A:ℂ→ℂ,W a=0 ∧ AnalyticAt ℂ A 0 ∧
      ∀ᶠ z in 𝓝 a,ContDiffAt ℝ ∞ W z ∧
        HasFDerivAt W (dominantHorizontalGraphForm (utsMgGrad u z)) z ∧
        conj (utsMgGauss (utsMgGrad u z))=A (W z):=by
  obtain ⟨φ,G,base,analytic,data⟩:=minimal_graph_actual_conformal_disk rp smooth minimal
  have openBall:ball (0:ℂ) (R/64)∈𝓝 0:=ball_mem_nhds _ (by positivity)
  have facets (w:ℂ)(hw:w∈ball 0 (R/64)):
      G w=utsMgGauss (utsMgGrad u (φ w)) ∧
      ∀v:ℂ,dominantHorizontalGraphForm (utsMgGrad u (φ w)) (fderiv ℝ φ w v)=conj v/2:=by
    obtain ⟨into,bound,sm,d⟩:=data w hw
    have inFull:=ball_subset_ball (show R/2≤R by linarith) into
    exact the_actual_dominant_horizontal_form_on_a_developed_graph_of_small_slope_is_conjugation_over_two
      ((smooth _ inFull).differentiableAt (by simp)) (sm.differentiableAt (by simp)) d bound (small _ inFull)
  have invert (w:ℂ)(hw:w∈ball 0 (R/64)):Bijective (fderiv ℝ φ w):=by
    have inj:Injective (fderiv ℝ φ w):=by
      intro v k equal
      have both:=congrArg (dominantHorizontalGraphForm (utsMgGrad u (φ w))) equal
      rw [(facets w hw).2 v,(facets w hw).2 k] at both
      exact conjCLE.injective ((div_left_inj' (by norm_num : (2:ℂ)≠0)).mp both)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(fderiv ℝ φ w).toLinearMap) rfl).mp inj⟩
  have zero:=mem_of_mem_nhds openBall
  let L(w:ℂ)(hw:w∈ball 0 (R/64)):ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective (fderiv ℝ φ w).toLinearMap (invert w hw)).toContinuousLinearEquiv
  have der (w:ℂ)(hw:w∈ball 0 (R/64)):HasFDerivAt φ (L w hw:ℂ→L[ℝ]ℂ) w:=((data w hw).2.2.1.differentiableAt (by simp)).hasFDerivAt
  have sm:=(data 0 zero).2.2.1
  have sd:=sm.hasStrictFDerivAt' (der 0 zero) (by simp)
  let e:=sm.toOpenPartialHomeomorph φ (der 0 zero) (by simp)
  have es:(0:ℂ)∈e.source:=sm.mem_toOpenPartialHomeomorph_source (der 0 zero) (by simp)
  let T:ℂ→L[ℝ]ℂ:=(2:ℝ)⁻¹ • conjCLE.toContinuousLinearMap
  have tv (w:ℂ):T w=conj w/2:=by change (2:ℝ)⁻¹ • conj w=_;rw [Complex.real_smul];push_cast;ring
  let W:ℂ→ℂ:=fun z=>T (e.symm z)
  have left:W ∘ φ =ᶠ[𝓝 0] T:=by
    filter_upwards [e.open_source.mem_nhds es] with w hw
    exact congrArg T (e.left_inv hw)
  let A:ℂ→ℂ:=fun z=>conj (G (conj (2*z)))
  have an:AnalyticAt ℂ (fun z=>conj (G (conj z))) 0:=
    conjugation_of_the_argument_and_of_the_value_of_one_holomorphic_germ_is_analytic G (by simp [analytic 0 zero])
  have a0:AnalyticAt ℂ A 0:=by
    have an':AnalyticAt ℂ (fun z=>conj (G (conj z))) (2*(0:ℂ)):=by simpa using an
    exact an'.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨W,A,?_,a0,?_⟩
  · rw [←base];simpa [Function.comp_def,tv] using left.self_of_nhds
  rw [←base,←sd.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [openBall,left.eventually_nhds] with w hw law
  have sw:=(data w hw).2.2.1
  have strictly:=sw.hasStrictFDerivAt' (der w hw) (by simp)
  let k:=sw.localInverse (der w hw) (by simp)
  have sk:ContDiffAt ℝ ∞ k (φ w):=sw.to_localInverse (der w hw) (by simp)
  have kw:k (φ w)=w:=sw.localInverse_apply_image (der w hw) (by simp)
  have back:∀ᶠ z in 𝓝 (φ w),φ (k z)=z:=strictly.eventually_right_inverse
  change W ∘ φ =ᶠ[𝓝 w] T at law
  have kt:Tendsto k (𝓝 (φ w)) (𝓝 w):=by simpa only [kw] using sk.continuousAt.tendsto
  have lc:=law.comp_tendsto kt
  have wk:W=ᶠ[𝓝 (φ w)] T ∘ k:=by
    filter_upwards [back,lc] with z hz lz
    change W (φ (k z))=T (k z) at lz
    rwa [hz] at lz
  have ww:ContDiffAt ℝ ∞ W (φ w):=(T.contDiff.contDiffAt.comp _ sk).congr_of_eventuallyEq wk
  have comp:=((ww.differentiableAt (by simp)).hasFDerivAt.comp w (der w hw)).unique (T.hasFDerivAt.congr_of_eventuallyEq law)
  have ed:fderiv ℝ W (φ w)=dominantHorizontalGraphForm (utsMgGrad u (φ w)):=by
    ext1 v
    obtain ⟨q,rfl⟩:=(invert w hw).2 v
    exact (congrArg (fun f:ℂ→L[ℝ]ℂ=>f q) comp).trans ((tv q).trans ((facets w hw).2 q).symm)
  refine ⟨ww,ed ▸ (ww.differentiableAt (by simp)).hasFDerivAt,?_⟩
  have atw:W (φ w)=T w:=law.self_of_nhds
  change conj (utsMgGauss (utsMgGrad u (φ w)))=conj (G (conj (2*W (φ w))))
  rw [←(facets w hw).1,atw,tv,show 2*(conj w/2)=conj w by ring,Complex.conj_conj]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_small_slope_minimal_graph_has_a_dominant_horizontal_coordinate_and_a_holomorphic_gauss_germ_in_that_same_coordinate
