import TwoAxisHelicoid.PaperRegularBallComponentsRetainAngle
import TwoAxisHelicoid.PaperMarkedConcentrationForcesNormalFiber
import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold
/-- A physical regularity radius common to all ideal neighborhoods. -/
def PhysicalIdealAngleControl {s:PaperSurface} (a:ℕ→ℝ) (l:Filter ℕ) (x:E3) (u:ℂ)
    (T:Set ℂ→Set s.carrier):Prop:=
  ∃t:ℝ,0<t ∧ ∀V∈𝓝 u,∃U∈𝓝 u,∀ρ:ℝ,0<ρ→ρ≤t→∀ᶠ i in l,
    let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
    ∀p∈T U,dist (Z p) x<ρ→connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p⊆T V

theorem actual_collar_has_ideal_component_control
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    {x:E3} (nz:x≠0)
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) (u:ℂ):
    PhysicalIdealAngleControl (s:=s) a l x u (fun V=>{p|j p∈d.source ∧ d (j p)∈V}):=by
  obtain ⟨t,tp,hold⟩:=regular_blowdown_ball_components_retain_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr nz reg
  refine ⟨t,tp,?_⟩
  intro V near
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨ball u (δ/2),ball_mem_nhds u (half_pos dp),?_⟩
  intro ρ hp fit
  filter_upwards [hold ρ hp fit (δ/2) (half_pos dp)] with i control
  intro Z p hp pc q qc
  have h:=control p pc q qc
  have distp:dist (d (j p)) u<δ/2:=hp.2
  exact ⟨h.1,sub (mem_ball.mpr (by linarith [dist_triangle (d (j q)) (d (j p)) u,h.2]))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_collar_has_ideal_component_control
