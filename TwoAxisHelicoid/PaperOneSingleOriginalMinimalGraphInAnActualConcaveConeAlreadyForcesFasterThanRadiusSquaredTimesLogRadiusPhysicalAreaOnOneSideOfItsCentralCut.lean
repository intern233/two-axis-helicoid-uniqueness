import TwoAxisHelicoid.PaperOneConnectedOffSlitMaterialComponentOfAnyActualTruncatedConicalMinimalMultigraphHasAreaExceedingEveryFixedMultipleOfRadiusSquaredTimesLogRadius
import TwoAxisHelicoid.PaperARealSingleMinimalGraphWhoseOnlyInteriorRadialBoundaryIsThePhysicalConeSideSuppliesTheEntireTwoSidedFirstContactAndHarnackWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
/-- A single geometric height function, with zero mean curvature of its actual spatial map, forces a lower area in a prescribed material component beyond its central cut. Neither an angular domain estimate nor Harnack data on extra pairs of charts are assumed. -/
theorem one_spatially_minimal_chart_on_the_original_surface_with_only_true_cone_side_boundary_forces_super_quadratic_logarithmic_material_area_on_a_fixed_off_slit_component
    {P Q K : ℝ} (pp : 0 < P) (qp : 0 < Q) (kp : 0 < K) :
    ∀ᶠ T : ℝ in atTop, ∀ {U : Set ℂ} {h : ℂ→ℝ} (_cone : CMOneActualConicalGraph T P Q U h)
    {s : PaperSurface} {a : ℝ} (_ap : 0 < a) {p : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {φ : ℂ → s.carrier} (_inj : InjOn φ U) (_orthogonal : ∀ v w, E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀ z ∈ U, E (a • s.position (φ z)-a • s.position p)=logarithmicGraph h z),
    let R := Real.exp (T/2)
    let center : ℂ := ⟨T/2 - Real.log 2/2, P+1⟩
    let arm := {z ∈ U | T/4 < z.re ∧ z.re < 3*T/4 ∧ P < z.im}
    ENNReal.ofReal (K*R^2*Real.log R) ≤ (ENNReal.ofReal a)^2 *
      s.physicalRiemannianArea (connectedComponentIn (φ '' arm) (φ center)) := by
  have prior := the_true_rescaled_area_of_one_connected_off_slit_material_component_of_an_ordered_minimal_cone_arm_exceeds_every_fixed_multiple_of_radius_squared_times_log_radius pp qp (show 0 ≤ 2*Q by positivity) kp
  filter_upwards [prior,eventually_gt_atTop (0:ℝ)] with T area tp
  intro U h orig s a ap p E φ inj orth graph
  obtain ⟨g,gh,inside⟩ := one_minimal_graph_with_only_true_conical_side_boundary_supplies_the_entire_harnack_window_including_both_first_walls tp.le pp orig
  let V := {z ∈ U | T/4 < z.re ∧ z.re < 3*T/4 ∧ P < z.im}
  have sub : actualOffSlitConeArm g ⊆ V := by
    intro z hz
    obtain ⟨lo,hi,ang,bd⟩ := hz
    have ap' := pp.trans ang
    refine ⟨inside z.re ⟨by linarith,by linarith⟩ z.im ?_,lo,hi,ang⟩
    rw [abs_of_pos ap'];linarith
  have raw : actualOffSlitConeArm g ⊆ U := fun _ hz=>(sub hz).1
  have got := area g ap (inj.mono raw) (fun z hz=>gh ▸ orig.minimal.smooth z (raw hz)) orth (fun z hz=>gh ▸ graph z (raw hz))
  exact got.trans (mul_le_mul_of_nonneg_left (measure_mono (connectedComponentIn_mono _ (image_mono (f:=φ) sub))) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_spatially_minimal_chart_on_the_original_surface_with_only_true_cone_side_boundary_forces_super_quadratic_logarithmic_material_area_on_a_fixed_off_slit_component
