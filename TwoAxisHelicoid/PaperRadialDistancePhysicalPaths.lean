import TwoAxisHelicoid.PaperIntrinsicLipschitzShortPaths
import TwoAxisHelicoid.PaperIntrinsicRadialCauchy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Bundle Manifold
open scoped Topology Manifold ContDiff NNReal ENNReal unitInterval
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Every point in a finite radial-metric ball is connected to the
center by an actual physical arc on the immersion. Both log radius and
half unit direction have the same uniform Lipschitz speed. -/
theorem radial_distance_supplies_uniform_physical_path {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (nz:∀ p,X p≠0)
    (speed:∀ (p:M) (v:TangentSpace 𝓘(ℝ,ℂ) p),Real.sqrt (g.inner p v v)=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖/‖X p‖)
    (p q:M) (R:ℝ≥0) (near:riemannianEDistOf g p q≤R) :
    ∃ f:C(unitInterval,E3),f 0=X p ∧ f 1=X q ∧ range f⊆range X ∧
      LipschitzWith (R+1) (fun t=>Real.log ‖f t‖) ∧
      LipschitzWith (R+1) (fun t=>(1/2:ℝ) • (‖f t‖⁻¹ • f t)) := by
  let _:=intrinsicSurfaceMetric g
  have d:dist p q≤R:=by
    have ed:edist p q≤R:=by rwa [intrinsicSurfaceMetric_edist]
    simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg,ENNReal.coe_toReal] using (ENNReal.toReal_mono ENNReal.coe_ne_top ed)
  obtain ⟨γ,b,br,lip⟩:=intrinsicSurfaceMetric_short_lipschitz_paths g p q ((R:ℝ)+1) (by linarith)
  let f:C(unitInterval,E3):=⟨X ∘ γ,sm.continuous.comp γ.continuous⟩
  obtain ⟨lr,ld⟩:=intrinsic_radial_coordinates_lipschitz g sm nz speed
  have inc:b≤R+1:=br.le
  refine ⟨f,congrArg X γ.source,congrArg X γ.target,range_comp_subset_range (γ : unitInterval→M) X,?_,?_⟩
  · exact (lr.comp lip).weaken (by simpa only [one_mul] using inc)
  · exact (ld.comp lip).weaken (by simpa only [one_mul] using inc)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_distance_supplies_uniform_physical_path
