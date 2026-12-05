import TwoAxisHelicoid.PaperRadialDiskPotentialComparison
import TwoAxisHelicoid.PaperEveryTrueAxialGapIsTheGlobalRealDiskDiameter
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.HarmonicImmersionReparametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric InnerProductSpace Laplacian
open scoped ContDiff Topology RealInnerProductSpace
/-- Change to the reflection parameter on the whole leaf preserves its actual
harmonic, conformal and regular Euclidean immersion. -/
theorem TrueAxisDiameterParameter.forward_physical_geometry
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J) {z:ℂ}(hz:z∈complexUnitDisk):
    let Z:=h.W ∘ h.forward
    HarmonicAt Z z ∧ (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧
      ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z):=by
  let X:=surfaceCartesianEquiv ∘ h.W
  let c:=OpenPartialHomeomorph.ofSet complexUnitDisk isOpen_ball
  have chart:HarmonicImmersionChart (X ∘ h.forward) c:=by
    intro w hw
    change w∈complexUnitDisk at hw
    obtain ⟨harm,iso,inj⟩:=h.geometry _ (h.forward_maps hw)
    obtain ⟨hh,cc⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
    have dg:DifferentiableAt ℝ h.W (h.forward w):=harm.1.differentiableAt (by norm_num)
    have ix:Injective (fderiv ℝ X (h.forward w)):=by
      dsimp only [X];rw [fderiv_comp _ surfaceCartesianEquiv.differentiableAt dg,surfaceCartesianEquiv.fderiv]
      exact surfaceCartesianEquiv.injective.comp inj
    have fa:=(h.forward_analytic w hw).differentiableAt.hasDerivAt
    have idg:h.backward ∘ h.forward=ᶠ[𝓝 w] id:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (fun u hu=>(h.inverse_on u hu).1)
    have eq:=((h.backward_analytic _ (h.forward_maps hw)).differentiableAt.hasDerivAt.comp w fa).unique ((hasDerivAt_id w).congr_of_eventuallyEq idg)
    have ne:deriv h.forward w≠0:=fun zero=>by rw [zero,mul_zero] at eq;norm_num at eq
    exact harmonic_immersion_reparametrization hh cc ix (h.forward_analytic w hw) ne
  have geo:=physical_geometry_of_harmonic_immersion_chart c chart (z:=z) hz
  have back:coordinateToEuclidean ∘ ((X ∘ h.forward) ∘ c.symm)=h.W ∘ h.forward:=funext fun w=>surfaceEuclidean_toCartesian _
  simpa only [back] using geo

/-- At every point of the true disk away from a prescribed spatial pole,
logarithmic distance is twice differentiable and has nonnegative ordinary Laplacian. -/
theorem TrueAxisDiameterParameter.translated_log_dist_is_subharmonic
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)(p:E3){z:ℂ}
    (hz:z∈complexUnitDisk)(away:h.W (h.forward z)≠p):
    let v:=fun w=>Real.log ‖h.W (h.forward w)-p‖
    ContDiffAt ℝ 2 v z ∧ 0≤(Δ v) z:=by
  let Z:=h.W ∘ h.forward
  obtain ⟨hm,iso,_⟩:=h.forward_physical_geometry hz
  have hn:Z z-p≠0:=sub_ne_zero.mpr away
  have ha:HarmonicAt (fun w=>Z w-p) z:=hm.sub (harmonicAt_const p)
  refine ⟨(ha.1.norm ℝ hn).log (norm_ne_zero_iff.mpr hn),?_⟩
  apply harmonic_chart_spatial_log_norm_subharmonic ha _ hn
  simpa only [fderiv_sub_const] using iso
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.forward_physical_geometry
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.translated_log_dist_is_subharmonic
