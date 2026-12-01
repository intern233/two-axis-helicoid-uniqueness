import TwoAxisHelicoid.ExteriorOnePointPoleModel
import TwoAxisHelicoid.ExteriorDifferentialOfMeasuredGauss
import TwoAxisHelicoid.GeometricGraphEndProposition

/-! Exact measured principal parts in the actual reciprocal height chart;
in particular the height residue vanishes, rather than merely its pole
order being known. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Bornology Topology
open scoped Topology Manifold ContDiff

theorem GeometricExteriorCoordinate.exact_pole_expansions {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ} (D : GeometricExteriorCoordinate X) (cx : Continuous X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (tails : HasConnectedCompactTails M) :
    ∃ P : GeometricDoublePoleEnd X,
      (∀ x, P.endChart.coord x=(D.chart x)⁻¹) ∧
      (let _ := compactifiedEndAtlas P.endChart
       IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),
        immersionComplexCoefficient (X ∘ P.endChart.coord.symm) z 2=(-1:ℂ)/z^2 ∧
        immersionGaussLogDerivative (X ∘ P.endChart.coord.symm) z -
        I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ P.endChart.coord.symm) z 2=deriv D.correction z := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  have height : Continuous (fun x => X x 2) := (continuous_apply _).comp cx
  let _ : NoncompactSpace M := noncompact_of_exterior_height D.chart D.target _ height D.heightOffset D.height
  have esc := true_exterior_height_coordinate_escapes tails D.chart D.target D.core _ height D.heightOffset D.height
  let E := exteriorCoordinateComplexEnd D.chart D.positive D.target D.core esc
  let Y := X ∘ D.chart.symm
  let Z := X ∘ E.coord.symm
  let g := fun z : ℂ => immersionGaussMap Y z⁻¹
  have reg := exterior_immersion_eventually_differentiable X charts D.holomorphic D.target
  have hh : ∀ᶠ ζ in cobounded ℂ, Y ζ 2=D.heightOffset+ζ.re := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop D.radius] with ζ hz
    have inside : ζ∈D.chart.target := D.target ▸ hz
    exact (D.height _ (D.chart.map_target inside)).trans (congrArg (fun v : ℂ => D.heightOffset+v.re) (D.chart.right_inv inside))
  obtain ⟨h,ho,l,lo⟩ := actual_exterior_height_gauss_poles Y D.heightOffset D.pitch D.pitch_ne
    D.correction D.analytic reg hh D.gauss
  let P : GeometricDoublePoleEnd X := ⟨E,reciprocalExteriorChart_mem_maximalAtlas D.chart D.positive D.target D.holomorphic,h,ho,l,lo⟩
  refine ⟨P,fun _ => rfl,exteriorCoordinate_fills_complex_manifold D.chart D.positive D.target D.core esc D.holomorphic,?_⟩
  have gEq : immersionGaussMap Z =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually reg,self_mem_nhdsWithin] with z diff nz
    change z≠0 at nz
    exact immersionGaussMap_comp_holomorphic diff (hasDerivAt_inv nz) (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 nz)))
  have hEq : (fun z => Z z 2)=ᶠ[𝓝[≠] (0:ℂ)] fun z : ℂ => D.heightOffset+z⁻¹.re :=
    tendsto_inv₀_nhdsNE_zero.eventually hh
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ g z ∧ g z≠0 ∧
      logDeriv g z-I*(D.pitch:ℂ)*((-1:ℂ)/z^2)=deriv D.correction z :=
    D.toFiniteTopologyDifferential.differential
  filter_upwards [punctured_germ_eventually_local gEq,punctured_germ_eventually_local hEq,data,self_mem_nhdsWithin] with z gg he dz nz
  change z≠0 at nz
  have hi : HasDerivAt (fun w : ℂ => w⁻¹) ((-1:ℂ)/z^2) z := by simpa only [neg_div,one_div] using! hasDerivAt_inv nz
  have hdz : immersionComplexCoefficient Z z 2=(-1:ℂ)/z^2 := by
    change scalarComplexCoefficient (fun w => Z w 2) z=_
    have same : scalarComplexCoefficient (fun w => Z w 2) z=scalarComplexCoefficient (fun w : ℂ => D.heightOffset+w⁻¹.re) z := by
      unfold scalarComplexCoefficient
      rw [he.fderiv_eq]
    exact same.trans (scalarComplexCoefficient_of_real_part hi D.heightOffset)
  refine ⟨hdz,?_⟩
  change deriv (immersionGaussMap Z) z / immersionGaussMap Z z - I*(D.pitch:ℂ)*immersionComplexCoefficient Z z 2=_
  rw [gg.deriv_eq,gg.self_of_nhds,hdz]
  exact dz.2.2

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GeometricExteriorCoordinate.exact_pole_expansions
