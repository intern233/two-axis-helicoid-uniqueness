import TwoAxisHelicoid.PaperEveryAffineSlabContainingAnExactMaterialSphereContainsTheEntireSmallerOriginalMaterialBall
import TwoAxisHelicoid.PaperFailureOfPrescribedFillingForcesEveryLargeOriginalProportionalRingToHaveUniformWidthAgainstEveryMovingAffinePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- At every sufficiently large exact physical radius the material sphere
has affine width at least a fixed positive fraction of that radius whenever
the prescribed conformal structure does not fill. -/
theorem failure_of_the_prescribed_filling_forces_uniform_width_against_every_affine_plane_on_every_large_exact_original_sphere
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃W:ChartedSpace ℂ (OnePoint M),letI:=W
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
      ‖X p‖=R ∧ δ*R< |inner ℝ (X p) v-c|:=by
  intro X
  obtain ⟨δ,dp,B,bp,width⟩:=failure_of_the_prescribed_filling_forces_uniform_three_dimensional_width_in_every_large_original_proportional_ring s hs normal hT no
  refine ⟨δ/3,by positivity,3*B,by positivity,?_⟩
  intro R rb v unit c
  obtain ⟨q,_,qr,wide⟩:=width (R/3) (by linarith) v unit c
  by_contra! contained
  have bound:=an_affine_slab_containing_an_exact_original_sphere_contains_the_original_closed_ball s v c (δ/3*R) R contained q (by linarith)
  change δ*(R/3)< |inner ℝ (X q) v-c| at wide
  change |inner ℝ (X q) v-c|≤δ/3*R at bound
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_filling_forces_uniform_width_against_every_affine_plane_on_every_large_exact_original_sphere
