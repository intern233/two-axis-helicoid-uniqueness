import TwoAxisHelicoid.PaperOriginalTransverseProjectionProper
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace unitInterval ContDiff Manifold
/-- Transversality at the marked point alone suffices for a local coordinate
of the actual embedded surface, independently of the rest of the end. -/
theorem the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let U:Set s.carrier:={q|inner ℝ m (N q)≠0}
    IsOpen U ∧ IsLocalHomeomorphOn (concentrationPlaneProjection mu ∘ X) U:=by
  intro X U
  have op:IsOpen U:=isOpen_ne_fun (continuous_const.inner nc) continuous_const
  refine ⟨op,IsLocalHomeomorphOn.mk _ _ ?_⟩
  intro p hp
  let δ:=|inner ℝ m (N p)|
  have dp:0<δ:=abs_pos.mpr hp
  let C:=1+1/δ
  have cp:0≤C:=by dsimp [C];positivity
  have charts:=scaled_original_surface_smooth_normal_chart s orth zero_lt_one p
  simp only [one_smul] at charts
  have speed(v:ℂ):‖fderiv ℝ (X ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v‖≤C*
      ‖concentrationPlaneProjection mu (fderiv ℝ (X ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)‖:=
    uniform_transverse_tangent_projection_bound mu (unit p) dp le_rfl _ (charts.2.2 v)
  exact (transverse_physical_chart_has_bounded_inverse X (concentrationPlaneProjection mu) (chartAt ℂ p) (mem_chart_source ℂ p) op hp cp
    (charts.1.of_le (by simp)) charts.2.1 speed).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse
