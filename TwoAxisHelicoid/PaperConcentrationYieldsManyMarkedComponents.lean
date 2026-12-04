import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperActualAreaConcentrationComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- All marks use the same geometric radius. The components counted are
components of the full original surface in the physical ball and meet the
specified mark in the concentric half ball. -/
theorem regular_area_concentration_gives_many_marked_components
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {a:ℕ→ℝ} (pos:∀i,0<a i) {l:Filter ℕ} {x:E3}
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B):
    ∃t:ℝ,0<t ∧ ∀ρ:ℝ,0<ρ→ρ≤t→∀T:Set s.carrier,x∈areaConcentrationSet (s.rescaledAreaFrom T a) l→
      ∀k:ℕ,∀ᶠ i in l,let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
        ∃F:Finset (Set s.carrier),F.card=k ∧ ∀D∈F,∃p∈T∩(Z ⁻¹' ball x ρ),
          D=connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p:=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨t,tp,bd⟩:=local_curvature_gives_uniform_physical_component_area s pos reg _ nc un orth
  refine ⟨t,tp,?_⟩
  intro ρ ep small T conc k
  obtain ⟨b,bt,each⟩:=bd ρ ep small
  have big:=conc (ball x ρ) (ball_mem_nhds x ep)
  have fin:(k:ℝ≥0∞)*b<⊤:=ENNReal.mul_lt_top (by simp) bt
  filter_upwards [each,big.eventually (Ioi_mem_nhds fin)] with i mass high
  let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
  exact many_real_components_of_large_weighted_area s.physicalRiemannianArea
    (U:=T∩(Z ⁻¹' ball x ρ)) (V:=Z ⁻¹' ball x (2*ρ)) (inter_subset_right.trans (preimage_mono (ball_subset_ball (by linarith))))
    (fun p hp=>mass p hp.2) k high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_area_concentration_gives_many_marked_components
