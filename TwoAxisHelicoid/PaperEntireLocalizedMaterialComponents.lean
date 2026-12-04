import TwoAxisHelicoid.PaperRegularBallComponentsRetainAngle
import TwoAxisHelicoid.PaperConcentrationYieldsManyMarkedComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold
/-- At a joint angular/physical concentration point, every angular
neighborhood contains arbitrarily many whole distinct physical components
crossing each smaller concentric ball. No component is cut by the angular restriction. -/
theorem joint_concentration_gives_entire_angular_components
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    {x:E3} (nz:x≠0)
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    {u:ℂ} (conc:∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom {p|j p∈d.source ∧ d (j p)∈V} a) l):
    ∃t:ℝ,0<t ∧ ∀ρ:ℝ,0<ρ→ρ≤t→∀V∈𝓝 u,∀k:ℕ,∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∃F:Finset (Set s.carrier),F.card=k ∧ ∀D∈F,
        (∃p∈Z ⁻¹' ball x ρ,D=connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p) ∧
          D⊆{q|j q∈d.source ∧ d (j q)∈V}:=by
  obtain ⟨s₁,p₁,osc⟩:=regular_blowdown_ball_components_retain_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr nz reg
  obtain ⟨s₂,p₂,many⟩:=regular_area_concentration_gives_many_marked_components s hs normal pos reg
  refine ⟨min s₁ s₂,lt_min p₁ p₂,?_⟩
  intro ρ hp fit V nv k
  obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp nv
  let T:Set s.carrier:={p|j p∈d.source ∧ d (j p)∈ball u (δ/2)}
  have mass:=many ρ hp (fit.trans (min_le_right _ _)) T (conc _ (ball_mem_nhds u (half_pos dp))) k
  filter_upwards [mass,osc ρ hp (fit.trans (min_le_left _ _)) (δ/2) (half_pos dp)] with i live uniform
  intro Z
  obtain ⟨F,card,real⟩:=live
  refine ⟨F,card,?_⟩
  intro D hD
  obtain ⟨p,hp,eq⟩:=real D hD
  refine ⟨⟨p,hp.2,eq⟩,?_⟩
  intro q hq
  have hit:=uniform p hp.2 q (eq ▸ hq)
  refine ⟨hit.1,near (mem_ball.mpr ?_)⟩
  have distp:dist (d (j p)) u<δ/2:=hp.1.2
  linarith [dist_triangle (d (j q)) (d (j p)) u,hit.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.joint_concentration_gives_entire_angular_components
