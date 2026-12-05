import TwoAxisHelicoid.PaperRegularOffsetPlaneImpossibleWithTwoAxes
import TwoAxisHelicoid.PaperCoreBallConnectivityPassesToEveryRawLimit
import TwoAxisHelicoid.PaperRawImageUnitNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- In a sufficiently large ball the entire surface inside a fixed
fractional radius belongs to the component of any fixed original core point. -/
theorem two_axis_uniform_core_ball_connectivity (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    ∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  rcases original_core_connectivity_or_actual_full_regular_offset_leaf s core normal with done|⟨a,n,_,sh,_,⟨plane⟩⟩
  · exact done
  · exact (two_axes_exclude_actual_regular_offset_plane s horizontal vertical sh plane).elim

/-- The constant controlling connected subsets in every raw blowdown
is independent of the blowdown sequence and of the point and radius. -/
theorem two_axis_all_raw_blowdowns_uniformly_connected_to_origin (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃C:ℝ,1<C ∧ ∀(a:ℕ→ℝ),(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
      ∀L:Set E3,IsClosed L→(∀x∈L,∀V∈𝓝 x,∀ᶠ i:ℕ in atTop,∃q:s.carrier,a i • X q∈V)→
        (∀x∉L,∃V∈𝓝 x,∀ᶠ i:ℕ in atTop,∀q:s.carrier,a i • X q∉V)→
        ∀x∈L,∀r:ℝ,‖x‖<r→x∈connectedComponentIn (closedBall 0 (C*r)∩L) 0:=by
  obtain ⟨core,_⟩:=horizontal 0
  exact core_connectivity_gives_quantitatively_connected_blowdown_support s core
    (two_axis_uniform_core_ball_connectivity s horizontal vertical core)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_uniform_core_ball_connectivity
#print axioms TwoAxisHelicoid.Paper.two_axis_all_raw_blowdowns_uniformly_connected_to_origin
