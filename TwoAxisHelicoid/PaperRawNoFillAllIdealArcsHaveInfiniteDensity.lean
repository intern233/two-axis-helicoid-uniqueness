import TwoAxisHelicoid.PaperRawLocalCollarShellArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- On every genuine ideal arc, the physical area grows faster than
any quadratic bound in EVERY sufficiently large shell of every fixed
ratio, if the prescribed complex structure fails to extend. -/
theorem raw_no_conformal_fill_forces_infinite_density_on_every_ideal_arc
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃j:s.carrier≃ₜM,(∀q,(j q).val=coordinateToEuclidean (s.position q)) ∧
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∀ u : ℂ, ‖u‖=r → ∀ V ∈ 𝓝 u, ∀ t : ℝ, 1 < t → ∀ C : ℝ, ∀ᶠ H : ℝ in atTop, ENNReal.ofReal (C*H^2) <
        s.physicalRiemannianArea {q|j q∈d.source ∧ d (j q)∈V ∧ ‖coordinateToEuclidean (s.position q)‖∈Icc H (t*H)} := by
  let _:=S
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  exact ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,
    actual_fixed_collar_has_divergent_area_in_every_angular_patch s hs j jp normal hS d r R rp rr atlas target cofinal⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_forces_infinite_density_on_every_ideal_arc

