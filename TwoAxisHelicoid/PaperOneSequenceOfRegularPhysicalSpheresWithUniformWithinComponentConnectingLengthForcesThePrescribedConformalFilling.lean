import TwoAxisHelicoid.PaperFailureOfPrescribedConformalFillingForcesUnboundedConnectingLengthInsideOneComponentOfEveryRegularOriginalBlowdownSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff NNReal ENNReal unitInterval

/-- Bounded connecting length within the components on one cofinal family
of genuine regular spheres suffices for analytic filling of the prescribed
atlas. Connecting paths may use the full compact regular shell. -/
theorem paper_construction_2_9_part_2_from_frequently_bounded_within_component_connecting_length_on_one_regular_family_of_spheres
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    {a:ℕ→ℝ}{l:Filter ℕ}(ap:∀i,0<a i)(shr:Tendsto a l (𝓝 0))
    {K:Set E3}(ck:IsCompact K)(off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) {B:ℝ≥0}
    (connects:∃ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀p q:s.carrier,‖Z p‖=1 → ‖Z q‖=1 → q∈connectedComponentIn {w|‖Z w‖=1} p →
        ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ γ 1=q ∧ (∀u,Z (γ u)∈K) ∧
          eVariationOn (Z ∘ γ) univ≤(B:ℝ≥0∞)) :
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M) := by
  let _:=S
  by_contra no
  have obstruction := failure_of_the_prescribed_conformal_filling_forces_unbounded_material_path_diameter_on_one_component_of_each_late_true_sphere
    s hs normal hS no ap shr ck off regular B
  obtain ⟨i,short,p,q,p1,q1,comp,long⟩ := (connects.and_eventually obstruction).exists
  obtain ⟨γ,gp,gq,gk,len⟩:=short p q p1 q1 comp
  exact (long γ gp gq gk).not_ge len

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_from_frequently_bounded_within_component_connecting_length_on_one_regular_family_of_spheres
