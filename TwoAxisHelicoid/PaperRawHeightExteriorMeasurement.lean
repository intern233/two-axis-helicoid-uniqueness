import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TwoAxisHelicoid.PaperMeasuredHeightCoordinateLog
import TwoAxisHelicoid.PaperSimplePoleProperInverse
import TwoAxisHelicoid.PaperHarmonicRegionGrowth
import TwoAxisHelicoid.PaperRawAnnularHorizontalData
import TwoAxisHelicoid.HeightCoordinateChange

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric Bornology
open scoped Topology ContDiff Manifold

/-- Measurements in the inverse of actual complex height, including proper
escape and injectivity of the full Euclidean immersion. -/
theorem raw_simple_height_exterior_geometry {M : Set E3}
    (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3→E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
      ∀ (H K : ℂ→ℂ), MeromorphicAt H 0 →
      (∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=Y z 2) →
      Tendsto K (cobounded ℂ) (𝓝[≠] (0:ℂ)) →
      (∀ᶠ w : ℂ in cobounded ℂ, AnalyticAt ℂ K w ∧ H (K w)=w) →
      ∃ U ∈ cobounded ℂ, InjOn (Y ∘ K) U ∧
        Tendsto (fun w : ℂ => ‖Y (K w)‖) (cobounded ℂ) atTop ∧
        ∀ w ∈ U, Y (K w) 2=w.re ∧ HasFDerivAt (Y ∘ K)
          (nullRealDerivative (weierstrassTriple (immersionGaussMap Y (K w)) 1)) w := by
  let _ := S
  let _ := hS.1
  intro E he Y H K mer measured klim dK
  let g := immersionGaussMap Y
  let p := immersionComplexCoefficient Y
  obtain ⟨target,_,_,_,_,_⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let j := E.coord.symm ∘ K
  have space : Tendsto j (cobounded ℂ) (cocompact M) := E.from_zero.comp klim
  have chart : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x : M => WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  let U := {w : ℂ | K w∈E.coord.target ∧ H (K w)=w}
  have cofinal : U∈cobounded ℂ := (klim.eventually target).and (dK.mono fun _ h=>h.2)
  have inj : InjOn j U := by
    intro a ha b hb e
    exact ha.2.symm.trans ((congrArg H (E.coord.symm.injOn ha.1 hb.1 e)).trans hb.2)
  have eqRight : ∀ᶠ w : ℂ in cobounded ℂ,
      (fun v => H (K v)) =ᶠ[𝓝 w] (fun v=>v) := by
    obtain ⟨b,_,eq⟩ := hasBasis_cobounded_norm.mem_iff.mp (dK.mono fun _ h=>h.2)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop b] with w h
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with v hv
    exact eq hv.le
  have loc := punctured_germ_eventually_local (show (fun z => (H z).re) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => Y z 2) from measured)
  have ready : ∀ᶠ w : ℂ in cobounded ℂ, Y (K w) 2=w.re ∧ ContDiffAt ℝ 1 (Y ∘ K) w ∧
      AnalyticAt ℂ (g ∘ K) w ∧ g (K w)≠0 ∧
      HasFDerivAt (Y ∘ K) (nullRealDerivative (weierstrassTriple (g (K w)) 1)) w := by
    filter_upwards [cofinal,dK,klim.eventually mer.eventually_analyticAt,klim.eventually loc,eqRight] with w hu kw hw localH right
    have jet := harmonic_immersion_chart_maximal chart he (K w) hu.1
    have ya : AnalyticAt ℝ Y (K w) := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt (jet.1 i)
    have hc : HasDerivAt H (p (K w) 2) (K w) := by
      have id := holomorphic_derivative_from_real_germ hw.differentiableAt localH
      exact hw.differentiableAt.hasDerivAt.congr_deriv (show deriv H (K w)=p (K w) 2 from id)
    have unit := height_inverse_derivative hc kw.1.differentiableAt.hasDerivAt right
    have n : p (K w) 2≠0 := fun e => by rw [e,zero_mul] at unit; exact zero_ne_one unit
    have nul := immersionComplexCoefficient_null jet.2.1
    have coeff (i : Fin 3) : AnalyticAt ℂ (fun z=>p z i) (K w) := scalarComplexCoefficient_analyticAt (jet.1 i)
    have ug := nullGauss_ne_zero_of_height nul n
    have exactD : p (K w)=weierstrassTriple (g (K w)) (p (K w) 2) := by
      obtain ⟨h₀,h₁⟩ := null_gauss_reconstruct nul n
      funext i
      fin_cases i
      · change p (K w) 0=((g (K w))⁻¹-g (K w))/2*p (K w) 2
        calc
          _ = ((g (K w))⁻¹-g (K w))*p (K w) 2/2 := by simpa only [p,g,immersionGaussMap,Y,one_div] using h₀.symm
          _ = _ := by ring
      · change p (K w) 1=I*((g (K w))⁻¹+g (K w))/2*p (K w) 2
        calc
          _ = I*((g (K w))⁻¹+g (K w))*p (K w) 2/2 := by simpa only [p,g,immersionGaussMap,Y,one_div] using h₁.symm
          _ = _ := by ring
      · rfl
    have dx := immersionComplexCoefficient_hasFDerivAt ya.differentiableAt
    rw [show immersionComplexCoefficient Y (K w)=_ from exactD] at dx
    exact ⟨localH.self_of_nhds.symm.trans (congrArg re hu.2),
      ya.contDiffAt.comp w (kw.1.contDiffAt.restrict_scalars ℝ),
      (nullGauss_analyticAt_of_height coeff nul n).comp kw.1,ug,
      weierstrass_height_coordinate_derivative (X:=Y) (K:=K) (H:=H) dx hc kw.1.differentiableAt.hasDerivAt right⟩
  let V := {w ∈ U | Y (K w) 2=w.re ∧ HasFDerivAt (Y ∘ K)
    (nullRealDerivative (weierstrassTriple (g (K w)) 1)) w}
  have member : V ∈ cobounded ℂ := Filter.Eventually.and (show ∀ᶠ w in cobounded ℂ, w ∈ U from cofinal) (ready.mono fun _ h => ⟨h.1,h.2.2.2.2⟩)
  obtain ⟨s,hs⟩ := raw
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have closedM : IsClosed M := hs ▸ emb.isClosed_range
  let F := fun x : M => WithLp.ofLp (x:E3)
  have closedF : IsClosedEmbedding F := C.toHomeomorph.isClosedEmbedding.comp closedM.isClosedEmbedding_subtypeVal
  have far : Tendsto F (cocompact M) (cobounded (Fin 3 → ℝ)) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp closedF.isProperMap).2
  refine ⟨V,member,?_,tendsto_norm_cobounded_atTop.comp (far.comp space),fun _ h => h.2⟩
  intro x hx y hy eq
  exact inj hx.1 hy.1 (Subtype.ext (congrArg (WithLp.toLp 2) eq))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_simple_height_exterior_geometry
