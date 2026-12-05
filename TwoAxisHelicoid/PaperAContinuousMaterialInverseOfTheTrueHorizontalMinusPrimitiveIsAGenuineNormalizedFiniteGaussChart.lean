import TwoAxisHelicoid.PaperAnyUnmarkedOriginalEndOmittingOneFixedNorthPolarCapHasAProperHorizontalMinusPrimitiveAndConformalFilling
import TwoAxisHelicoid.FiniteGaussDiskPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The continuous inverse of the horizontal-minus primitive normalizes
the actual Weierstrass triple at every point of a north-cap-free patch,
including points with exactly south-pointing normal. -/
theorem any_continuous_material_section_of_the_original_horizontal_minus_primitive_is_a_normalized_holomorphic_gauss_chart
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S):
    letI:=S
    ∀ (K:Set M) (W:Fin 3→M→ℂ), (∀k p,(W k p).re=(p:E3) k) →
    (∀k,∀p∉K,HasDerivAt (W k ∘ (chartAt ℂ p).symm)
       (immersionComplexCoefficient ((fun q:M=>WithLp.ofLp (q:E3)) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) k) (chartAt ℂ p p)) →
    ∀(U:Set ℂ),IsOpen U → ∀ F:ℂ→M,ContinuousOn F U →
    (∀z∈U,F z∉K ∧ W 0 (F z)-I*W 1 (F z)=z ∧ (N (F z:E3)) 2<1) →
    let g:=fun z=>stereoGauss (N (F z:E3))
    AnalyticOnNhd ℂ g U ∧ ∀z∈U,HasFDerivAt (fun w=>WithLp.ofLp (F w:E3))
       (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
  let _:=S
  let _:=hS.1
  intro K W real forms U op F cf pts g
  have all(z:ℂ)(hz:z∈U)(k:Fin 3):HasDerivAt (W k ∘ F) (finiteGaussTriple (g z) 1 k) z:=by
    let p:=F z
    let e:=chartAt ℂ p
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ e.symm
    let P:=immersionComplexCoefficient Y (e p)
    let L:=nullHorizontalMinus P
    have src:p∈e.source:=mem_chart_source ℂ p
    have ev:e p∈e.target:=e.map_source src
    have he:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ p)
    have cap:(N (e.symm (e p):E3)) 2<1:=by rw [e.left_inv src];exact (pts z hz).2.2
    obtain ⟨_,inj,bound⟩:=a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus raw normal hS e he (e p) ev _ cap le_rfl
    have nz:L≠0:=by
      intro zero
      have b:=bound 1
      change ‖fderiv ℝ (fun w=>(e.symm w:E3)) (e p) 1‖≤_ * ‖L*1‖ at b
      rw [zero,zero_mul,norm_zero,mul_zero,norm_le_zero_iff] at b
      exact one_ne_zero (inj (b.trans (map_zero _).symm))
    have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
      intro d hd w hw
      obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
      exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
    have nul:ComplexNull P:=immersionComplexCoefficient_null (harmonic_immersion_chart_maximal charts he (e p) ev).2.1
    have ga:g z=nullGauss P:=by
      change stereoGauss (N (p:E3))=nullGauss P
      have h:=(paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit e he (e p) ev).2
      rwa [e.left_inv src] at h
    have triple:P=finiteGaussTriple (g z) L:=ga ▸ null_in_finite_gauss_chart nul nz
    let H:=fun p=>W 0 p-I*W 1 p
    have dw(k:Fin 3):HasDerivAt (W k ∘ e.symm) (P k) (e p):=forms k p (pts z hz).1
    have dh:HasDerivAt (H ∘ e.symm) L (e p):=(dw 0).sub ((dw 1).const_mul I)
    have cF:ContinuousAt F z:=(cf z hz).continuousAt (op.mem_nhds hz)
    have near:∀ᶠ w in 𝓝 z,F w∈e.source:=cF.eventually (e.open_source.mem_nhds src)
    have inv:HasDerivAt (e ∘ F) L⁻¹ z:=by
      apply HasDerivAt.of_local_left_inverse ((e.continuousAt src).comp cF) dh nz
      filter_upwards [near,op.mem_nhds hz] with u hu uu
      change H (e.symm (e (F u)))=u
      rw [e.left_inv hu];exact (pts u uu).2.1
    have dk:HasDerivAt (W k ∘ F) (P k*L⁻¹) z:=by
      apply ((dw k).comp z inv).congr_of_eventuallyEq
      filter_upwards [near] with u hu
      exact congrArg (W k) (e.left_inv hu).symm
    have val:P k*L⁻¹=finiteGaussTriple (g z) 1 k:=by
      rw [congrFun triple k]
      fin_cases k <;> simp [finiteGaussTriple] <;> field_simp
    exact val ▸ dk
  have height:∀z∈U,HasDerivAt (W 2 ∘ F) (g z) z:=by
    intro z hz
    have h:=all z hz 2
    change HasDerivAt (W 2 ∘ F) (g z*1) z at h
    simpa only [mul_one] using h
  have an:AnalyticOnNhd ℂ (W 2 ∘ F) U:=(show DifferentiableOn ℂ (W 2 ∘ F) U from fun z hz=>(height z hz).differentiableAt.differentiableWithinAt).analyticOnNhd op
  refine ⟨?_,?_⟩
  · intro z hz
    apply (an.deriv z hz).congr
    filter_upwards [op.mem_nhds hz] with w hw
    exact (height w hw).deriv
  · intro z hz
    have vector:HasDerivAt (fun w k=>W k (F w)) (finiteGaussTriple (g z) 1) z:=hasDerivAt_pi.mpr (all z hz)
    apply (realPart_primitive_hasFDerivAt vector).congr_of_eventuallyEq
    exact .of_forall fun w=>funext fun k=>(real k (F w)).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_continuous_material_section_of_the_original_horizontal_minus_primitive_is_a_normalized_holomorphic_gauss_chart
