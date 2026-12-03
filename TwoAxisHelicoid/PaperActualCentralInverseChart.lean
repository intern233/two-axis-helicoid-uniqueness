import TwoAxisHelicoid.PaperPhysicalConeWeakHeightSign
import TwoAxisHelicoid.PaperTranslatedHeightInverse
import TwoAxisHelicoid.PaperExteriorGaussReparametrization
import TwoAxisHelicoid.HarmonicImmersionReparametrization

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Bornology
open scoped Topology ComplexConjugate Manifold
noncomputable section

private theorem eventually_local_exterior_eq {F G : ℂ→ℝ} (h : F=ᶠ[cobounded ℂ]G) :
    ∀ᶠ w in cobounded ℂ, F=ᶠ[𝓝 w]G := by
  obtain ⟨r,_,hr⟩:=hasBasis_cobounded_norm.mem_iff.mp h
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (r+1)] with w hw
  have far : r<‖w‖ := by linarith
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds far] with z hz
  exact hr (show r<‖z‖ from hz).le

/-- A simple-pole complex height gives a true exterior chart, including all
three harmonic coordinates, unbranched conformality and the actual Gauss germ. -/
theorem genuine_exterior_normalized_height_chart {Y : ℂ→Fin 3→ℝ} {W : ℂ→ℂ} {d : ℝ}
    (mer : MeromorphicAt W 0) (order : meromorphicOrderAt W 0=(-1:ℤ))
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ),Y z 2=(W z).re+d)
    (regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), (∀ i,HarmonicAt (fun w=>Y w i) z) ∧
      ConformalCoordinateDerivatives Y z ∧ Function.Injective (fderiv ℝ Y z)) (b : ℝ) :
    let H:=fun z=>W z-I*(b/2:ℝ)
    ∃ K : ℂ→ℂ,Tendsto H (𝓝[≠] (0:ℂ)) (cobounded ℂ) ∧ Tendsto K (cobounded ℂ) (𝓝[≠] 0) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),K (H z)=z) ∧
      ∀ᶠ w in cobounded ℂ,H (K w)=w ∧ AnalyticAt ℂ K w ∧ deriv K w≠0 ∧
        (∀ i,HarmonicAt (fun v=>(Y ∘ K) v i) w) ∧ ConformalCoordinateDerivatives (Y ∘ K) w ∧
        Function.Injective (fderiv ℝ (Y ∘ K) w) ∧
        ((fun v=>(Y ∘ K) v 2)=ᶠ[𝓝 w] fun v=>v.re+d) ∧
        immersionGaussMap (Y ∘ K) w=immersionGaussMap Y (K w) ∧
        AnalyticAt ℂ (immersionGaussMap (Y ∘ K)) w ∧ immersionGaussMap (Y ∘ K) w≠0 := by
  let H:=fun z=>W z-I*(b/2:ℝ)
  obtain ⟨K,kt,ht,left,right⟩:=simple_pole_translated_exterior_inverse mer order (-(I*(b/2:ℝ)))
  have right' : ∀ᶠ w in cobounded ℂ,H (K w)=w ∧ AnalyticAt ℂ K w := by
    simpa only [H,sub_eq_add_neg] using right
  have diffh : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z :=
    mer.eventually_analyticAt.mono fun _ h=>h.differentiableAt.sub_const _
  have diffy : ∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℝ Y z :=
    regular.mono fun _ rz=>differentiableAt_pi.mpr fun i=>(_root_.HarmonicAt.analyticAt (rz.1 i)).differentiableAt
  have gd:=exterior_gauss_of_inverse_height kt diffh diffy right'
  have heights : (fun v=>(Y ∘ K) v 2)=ᶠ[cobounded ℂ] fun v=>v.re+d := by
    filter_upwards [kt.eventually height,right'] with w h wr
    have re:=congrArg Complex.re wr.1
    simp [H,Complex.mul_re] at re
    change Y (K w) 2=w.re+d
    linarith
  refine ⟨K,?_,kt,?_,?_⟩
  · simpa only [H,sub_eq_add_neg] using ht
  · simpa only [H,sub_eq_add_neg] using left
  filter_upwards [right',kt.eventually regular,gd,eventually_local_exterior_eq heights] with w rw' h g hi
  obtain ⟨h0,c0,inc⟩:=harmonic_immersion_reparametrization h.1 h.2.1 h.2.2 rw'.2 g.1
  obtain ⟨an,nz⟩:=normalized_height_gauss_side_analytic_ne_zero true h0 c0 hi
  exact ⟨rw'.1,rw'.2,g.1,h0,c0,inc,hi,g.2,an,nz⟩
end
end TwoAxisHelicoid.Paper
