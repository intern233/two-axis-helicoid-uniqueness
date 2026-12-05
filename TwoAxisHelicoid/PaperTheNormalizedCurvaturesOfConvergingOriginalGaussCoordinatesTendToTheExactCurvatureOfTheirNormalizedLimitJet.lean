import TwoAxisHelicoid.PaperNormalizedGaussCurvatureRatio
import TwoAxisHelicoid.PaperDilationMinimalLimitAlong
import TwoAxisHelicoid.BoundedHolomorphicFamilyLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology ContDiff Manifold

theorem the_normalized_principal_curvatures_converge_to_the_exact_intrinsic_gauss_ratio_of_the_limiting_jet
    (s:PaperSurface)(l:Ultrafilter ℕ)(b:ℕ→ℝ)(bp:∀i,0<b i)(p:ℕ→s.carrier)
    (F:ℕ→ℂ→s.carrier)(G:ℕ→ℂ→ℂ)(g:ℂ→ℂ)
    (at0:∀i,F i 0=p i)(an:∀i,AnalyticOnNhd ℂ (G i) (ball 0 (1/4096)))
    (data:∀i z,z∈ball (0:ℂ) (1/4096) → ‖G i z‖≤6 ∧ HasFDerivAt
      (centeredCurvatureDilation s.position (p i) (b i) ∘ F i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z)
    (lim:TendstoLocallyUniformlyOn (fun i z=>nullRealDerivative (finiteGaussTriple (G i z) 1))
      (fun z=>nullRealDerivative (finiteGaussTriple (g z) 1)) (l:Filter ℕ) (ball 0 (1/4096)))
    : Tendsto (fun i=>surfaceCurvatureScale s.position (p i)/b i) (l:Filter ℕ) (𝓝 (4*‖deriv g 0‖/(1+normSq (g 0))^2)):=by
  let U:=ball (0:ℂ) (1/4096)
  have z0:(0:ℂ)∈U:=mem_ball_self (by norm_num)
  obtain ⟨h,_,_,valL,derL⟩:=bounded_holomorphic_family_derivative_limit l G (U:=U) isOpen_ball (by norm_num:0<(6:ℝ))
    (fun i=>(an i).differentiableOn) (fun i z hz=>(data i z hz).1)
  let T:=fun u:ℂ=>nullRealDerivative (finiteGaussTriple u 1)
  have eq:EqOn h g U:=by
    intro z hz
    have cv:=valL.tendsto_at hz
    have ev(v:ℂ):Continuous (fun t:ℂ→L[ℝ](Fin 3→ℝ)=>(t v) 2):=(continuous_apply 2).comp (by
      exact (show Continuous (fun t:ℂ→L[ℝ](Fin 3→ℝ)=>t v) from continuous_id.clm_apply continuous_const))
    have lim1: Tendsto (fun i=>((T (G i z)) 1) 2) (l:Filter ℕ) (𝓝 (((T (g z)) 1) 2)) :=
      (ev 1).continuousAt.tendsto.comp (lim.tendsto_at hz)
    have limI: Tendsto (fun i=>((T (G i z)) I) 2) (l:Filter ℕ) (𝓝 (((T (g z)) I) 2)) :=
      (ev I).continuousAt.tendsto.comp (lim.tendsto_at hz)
    change Tendsto (fun i=>(1*(G i z*1)).re) _ (𝓝 ((1*(g z*1)).re)) at lim1
    change Tendsto (fun i=>(I*(G i z*1)).re) _ (𝓝 ((I*(g z*1)).re)) at limI
    simp only [one_mul,mul_one,mul_re,I_re,I_im,zero_mul,zero_sub] at lim1 limI
    exact Complex.ext (tendsto_nhds_unique (continuous_re.continuousAt.tendsto.comp cv) lim1)
      (neg_injective (tendsto_nhds_unique ((continuous_im.continuousAt.tendsto.comp cv).neg) limI))
  have germ:h=ᶠ[𝓝 (0:ℂ)] g:=by
    filter_upwards [isOpen_ball.mem_nhds z0] with z hz
    exact eq hz
  have dl:deriv h 0=deriv g 0:=germ.deriv_eq
  rw [←eq z0,←dl]
  have radius:Tendsto (fun i=>(1+normSq (G i 0))^2) (l:Filter ℕ) (𝓝 ((1+normSq (h 0))^2)):=((tendsto_const_nhds.add (continuous_normSq.continuousAt.tendsto.comp (valL.tendsto_at z0))).pow 2)
  have positive:0<1+normSq (h 0):=by linarith only [normSq_nonneg (h 0)]
  apply (((derL.tendsto_at z0).norm.const_mul 4).div radius (pow_ne_zero 2 positive.ne')).congr'
  filter_upwards with i
  have cf:ContinuousOn (F i) U:=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)).isEmbedding.continuousOn_iff.mpr
    exact fun z hz=>(data i z hz).2.continuousAt.continuousWithinAt
  have c:=normalized_gauss_chart_physical_curvature s.regular_charts s.minimal (bp i) (s.position (p i))
    isOpen_ball cf (an i) (fun z hz=>(data i z hz).2) z0
  rw [at0] at c
  have pos:0<1+normSq (G i 0):=by linarith only [normSq_nonneg (G i 0)]
  exact ((eq_div_iff (pow_ne_zero 2 pos.ne')).mpr c).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_normalized_principal_curvatures_converge_to_the_exact_intrinsic_gauss_ratio_of_the_limiting_jet
