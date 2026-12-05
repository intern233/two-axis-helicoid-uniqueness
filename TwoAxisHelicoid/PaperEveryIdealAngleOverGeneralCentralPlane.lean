import TwoAxisHelicoid.PaperOriginalIdealAngularMaximumPrinciple
import TwoAxisHelicoid.PaperIdealAngularConcentrationArbitrarySingularSet
import TwoAxisHelicoid.PaperRawPlanarConcentrationWithoutSingularResidual
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- For arbitrary singular set, every ideal angle is represented over every
point of one common central plane. More generally, each full angular
concentration set consists exactly of a closed union of parallel planes. -/
theorem raw_no_fill_all_ideal_angles_share_a_complete_central_concentration_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    letI:=S
    ∃j:s.carrier≃ₜM,(∀q,(j q).val=coordinateToEuclidean (s.position q)) ∧
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∃n:E3,‖n‖=1 ∧ ∀u:ℂ,‖u‖=r→
        let C:Set E3:={x|∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)}
        IsClosed C ∧ (∀ρ:ℝ,0<ρ→∃x∈C,‖x‖=ρ) ∧
        ∃J:Set ℝ,IsClosed J ∧ (∀t:ℝ,t∈J ↔ ∀y:E3,inner ℝ n y=t→y∈C) ∧
          C={y:E3|inner ℝ n y∈J} ∧ 0∈J ∧ ∀w:E3,inner ℝ n w=0→w∈C :=by
  let _:=S
  obtain ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,n,unit,each⟩:=
    raw_no_fill_ideal_angular_concentration_in_arbitrary_singular_blowdown s hs normal hS no finer shr A blowup regular hits outside
  refine ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,n,unit,?_⟩
  intro u hu
  obtain ⟨cl,spheres,J,jc,all,decomp⟩:=each u hu
  refine ⟨cl,spheres,J,jc,all,?_⟩
  apply raw_planar_concentration_has_no_singular_residual s a shr finer A blowup regular hits outside cl jc decomp spheres
  intro p
  exact original_ideal_angular_concentration_two_plane_maximum_principle s hs j jp normal hS d atlas core target atR A.positive (shr.mono_left finer) u p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_all_ideal_angles_share_a_complete_central_concentration_plane
