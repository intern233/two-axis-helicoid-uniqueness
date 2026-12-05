import TwoAxisHelicoid.PaperEveryNonzeroOriginalSingularityHasAPointedBlowupWhoseEntireSpatialSupportIsProperlyParametrizedByOneWholeGeodesicPlane
import TwoAxisHelicoid.PaperNonzeroMaterialCurvaturePersistsInGaussLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Unit curvature survives on the actual finite Gauss chart inside the spatial trace of the
same centered sequence and the same ultrafilter. -/
theorem every_locally_curvature_bounded_pointed_unit_curvature_original_sequence_has_a_genuine_harmonic_disk_of_unit_center_curvature_in_its_whole_trace
    (s:PaperSurface)(l:Ultrafilter ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)
    (unit:∀i,surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) (q i)=1)
    (bounded:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean
      (centeredCurvatureDilation s.position (q i) (b i) w)‖≤1 →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) w≤2):
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let D:=ball (0:ℂ) (1/4096)
    ∃(X:ℂ→Fin 3→ℝ)(g:ℂ→ℂ), X 0=0 ∧ AnalyticOnNhd ℂ g D ∧ AnalyticOnNhd ℝ X D ∧ HarmonicOnNhd X D ∧
      4*‖deriv g 0‖=(1+normSq (g 0))^2 ∧
      ∀z∈D,coordinateToEuclidean (X z)∈materialSetTrace l (fun i=>range (Z i)) ∧
        HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧
        Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0:=by
  classical
  intro Z D
  let good:=fun i=>∀w:s.carrier,‖Z i w‖≤1→surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) w≤2
  have tail:∀ᶠ i in (l:Filter ℕ),good i:=bounded
  obtain ⟨k,hk⟩:=tail.exists
  let τ:=fun i=>if good i then i else k
  have all(i:ℕ):good (τ i):=by dsimp [τ];split <;> assumption
  obtain ⟨φ,G,g,X,jets,zero,ag,ax,hx,dx,lim,dlim⟩:=paper_normalized_bounded_dilations_minimal_limit_along
    s l (b ∘ τ) (fun i=>bp _) (q ∘ τ) all
  obtain ⟨h,_,_,valL,derL⟩:=bounded_holomorphic_family_derivative_limit l G (U:=D) isOpen_ball (by norm_num:0<(6:ℝ))
    (fun i=>(jets i).2.2.1.differentiableOn) (fun i z hz=>((jets i).2.2.2 z hz).1)
  have base:(0:ℂ)∈D:=mem_ball_self (by norm_num)
  have eq:EqOn h g D:=by
    intro z hz
    let T:=fun u:ℂ=>nullRealDerivative (finiteGaussTriple u 1)
    have ev(v:ℂ):Continuous (fun t:ℂ→L[ℝ](Fin 3→ℝ)=>(t v) 2):=(continuous_apply 2).comp (by
      exact (show Continuous (fun t:ℂ→L[ℝ](Fin 3→ℝ)=>t v) from continuous_id.clm_apply continuous_const))
    have c1:Tendsto (fun i=>((T (G i z)) 1) 2) (l:Filter ℕ) (𝓝 (((T (g z)) 1) 2)):=(ev 1).continuousAt.tendsto.comp (dlim.tendsto_at hz)
    have cI:Tendsto (fun i=>((T (G i z)) I) 2) (l:Filter ℕ) (𝓝 (((T (g z)) I) 2)):=(ev I).continuousAt.tendsto.comp (dlim.tendsto_at hz)
    change Tendsto (fun i=>(1*(G i z*1)).re) _ (𝓝 ((1*(g z*1)).re)) at c1
    change Tendsto (fun i=>(I*(G i z*1)).re) _ (𝓝 ((I*(g z*1)).re)) at cI
    simp only [one_mul,mul_one,mul_re,I_re,I_im,zero_mul,zero_sub] at c1 cI
    exact Complex.ext (tendsto_nhds_unique (continuous_re.continuousAt.tendsto.comp (valL.tendsto_at hz)) c1)
      (neg_injective (tendsto_nhds_unique ((continuous_im.continuousAt.tendsto.comp (valL.tendsto_at hz)).neg) cI))
  have germ:h=ᶠ[𝓝 (0:ℂ)] g:=by
    filter_upwards [isOpen_ball.mem_nhds base] with z hz
    exact eq hz
  have normed(i:ℕ):4*‖deriv (G i) 0‖=(1+normSq (G i 0))^2:=by
    have cf:ContinuousOn (φ i) D:=by
      apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q (τ i)) (bp _)).isEmbedding.continuousOn_iff.mpr
      exact fun w hw=>((jets i).2.2.2 w hw).2.continuousAt.continuousWithinAt
    have c:=normalized_gauss_chart_physical_curvature s.regular_charts s.minimal (bp (τ i)) (s.position (q (τ i)))
      isOpen_ball cf (jets i).2.2.1 (fun z hz=>((jets i).2.2.2 z hz).2) base
    have one:=unit (τ i)
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal _ _ (bp _)] at one
    rw [(jets i).1] at c
    change surfaceCurvatureScale s.position (q (τ i))/b (τ i)*(1+normSq (G i 0))^2=4*‖deriv (G i) 0‖ at c
    simpa only [one,one_mul] using c.symm
  have left:=((derL.tendsto_at base).norm.const_mul 4)
  have right:=((Complex.continuous_normSq.continuousAt.tendsto.comp (valL.tendsto_at base)).const_add 1).pow 2
  have exactcur:4*‖deriv h 0‖=(1+normSq (h 0))^2:=tendsto_nhds_unique (left.congr normed) right
  refine ⟨X,g,zero,ag,ax,hx,?_,fun z hz=>⟨?_,dx z hz⟩⟩
  · rwa [←germ.deriv_eq,←eq base]
  · apply materialSetTrace_contains_marked_limit (z:=fun i=>Z (τ i) (φ i z))
    · filter_upwards [tail] with i hi
      exact ⟨φ i z,by simp only [τ,ite_eq_left hi]⟩
    · exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (lim.tendsto_at hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_locally_curvature_bounded_pointed_unit_curvature_original_sequence_has_a_genuine_harmonic_disk_of_unit_center_curvature_in_its_whole_trace
