import TwoAxisHelicoid.RegularBallComponentBoundary
import TwoAxisHelicoid.RegularOneSidedCuttingBalls
import TwoAxisHelicoid.PaperExteriorBallDomains

namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At a regular sphere every boundary point of a connected component
of its open ball has a coordinate taking the component, its closure,
and its frontier to an open half-plane, a closed half-plane and a line. -/
theorem paper_regular_sphere_component_charts (s : PaperSurface)
    (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (c : SurfaceEuclideanSpace) {r : ℝ} (rp : 0<r) :
    let Y := R ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    (∀ q : s.carrier, dist (X q) c=r → ∃ p : s.carrier, q∈(chartAt ℂ p).source ∧
      ∃ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),c-X q⟫≠0) →
    ∀ p q : s.carrier, let V := connectedComponentIn (X ⁻¹' ball c r) p
      q∈frontier V → ∃ e : OpenPartialHomeomorph s.carrier (ℝ × ℝ), q∈e.source ∧ (e q).1=0 ∧
        e.IsImage V (Iio 0 ×ˢ univ) ∧ e.IsImage (closure V) (Iic 0 ×ˢ univ) ∧
          e.IsImage (frontier V) ({0} ×ˢ univ) := by
  intro Y X transverse p q V boundary
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  have cx : Continuous X := coordinateToEuclidean.continuous.comp (R.continuous.comp s.closedEmbedding.continuous)
  have level := component_frontier_lies_on_level (cx.dist continuous_const) boundary
  obtain ⟨a,qa,v,hit⟩ := transverse q level
  let e := chartAt ℂ a
  let z := e q
  let Z := s.position ∘ e.symm
  let F := coordinateToEuclidean ∘ R ∘ Z
  have st := (smooth_surface_regular_manifold_chart s.smooth s.immersion a z (e.map_source qa)).1
  have sy : ContDiffAt ℝ ∞ (R ∘ Z) z := R.contDiff.contDiffAt.comp z st
  have sf : ContDiffAt ℝ ∞ F z := coordinateToEuclidean.contDiff.contDiffAt.comp z sy
  have df := (coordinateToEuclidean.hasFDerivAt.comp z (sy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have fy : F z=X q := congrArg X (e.left_inv qa)
  have angle : ⟪fderiv ℝ F z v,c-F z⟫≠0 := by
    rw [fy,show fderiv ℝ F z=_ from df]
    exact hit
  obtain ⟨b,zb,center,_,_,side⟩ := transverse_sphere_has_half_plane_chart rp sf (fy.symm ▸ level) ⟨v,angle⟩
  let h := e.trans b
  have hq : q∈h.source := ⟨qa,zb⟩
  have sub (y : s.carrier) (hy : y∈h.source) : y∈X ⁻¹' ball c r ↔ (h y).1<0 := by
    change X y∈ball c r ↔ (b (e y)).1<0
    have eq : F (e y)=X y := congrArg X (e.left_inv hy.1)
    simpa only [eq] using (side (e y)).1
  obtain ⟨d,dq,eq,openCut,closedCut,line⟩ := component_regular_half_plane (frontier_subset_closure boundary) h hq sub
  exact ⟨d,dq,by rw [eq]; exact center,openCut,closedCut,line⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_sphere_component_charts
