import TwoAxisHelicoid.PaperEveryArbitraryOriginalEmbeddedMinimalPuncturedTorusHasUnboundedWholePhysicalBallAreaRatios
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal
/-- For each fixed outer-to-inner radius ratio, the whole original shell
area divided by the square of its inner radius tends to infinity. -/
theorem every_original_surface_has_diverging_quadratically_normalized_area_on_every_distant_proportional_shell
    (s:PaperSurface):
    let X:=coordinateToEuclidean ∘ s.position
    ∀t:ℝ,1<t→∀C:ℝ,∀ᶠ R:ℝ in atTop,ENNReal.ofReal (C*R^2)<
      s.physicalRiemannianArea {p|R≤‖X p‖ ∧ ‖X p‖≤t*R}:=
  s.unbounded_ball_area_ratios_force_divergence_on_every_distant_shell
    (every_original_embedded_minimal_punctured_torus_has_unbounded_whole_physical_ball_area_ratios s)

/-- Every sphere has a true physical area concentration point for every
positive rescaling escaping to infinity on the specified ultrafilter. -/
theorem every_positive_sphere_has_whole_physical_area_concentration_on_every_rescaling_of_any_original_surface
    (s:PaperSurface){a:ℕ→ℝ}(pos:∀i,0<a i)(l:Ultrafilter ℕ)(shr:Tendsto a (l:Filter ℕ) (𝓝 0)):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
  have raw:=every_original_surface_has_diverging_quadratically_normalized_area_on_every_distant_proportional_shell s
  have mass:=s.marked_sphere_contains_concentration univ (by simpa only [univ_inter,mem_Icc,Function.comp_apply] using raw) pos l shr
  have eq:s.rescaledAreaFrom univ a=s.rescaledPhysicalArea a:=by
    funext i V;simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
  rwa [eq] at mass

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_surface_has_diverging_quadratically_normalized_area_on_every_distant_proportional_shell
#print axioms TwoAxisHelicoid.Paper.every_positive_sphere_has_whole_physical_area_concentration_on_every_rescaling_of_any_original_surface
