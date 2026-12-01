import TwoAxisHelicoid.TorusHolomorphicAtlasEquivalence
import TwoAxisHelicoid.PeriodTorusScaling

noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

theorem periodTorusScalingHomeomorph_biholomorphic (L M : PeriodPair) (c : ℂ) (hc : c≠0)
    (hp : ∀ z,z∈L.lattice ↔ c*z∈M.lattice) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (periodTorusScalingHomeomorph L M c hc hp) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (periodTorusScalingHomeomorph L M c hc hp).symm := by
  constructor
  · apply TorusHolomorphic.contMDiff (L:=L) (M:=M)
    intro z
    exact ⟨fun w=>c*w,analyticAt_const.mul analyticAt_id,Eventually.of_forall (fun _=>rfl)⟩
  · apply TorusHolomorphic.contMDiff (L:=M) (M:=L)
    intro z
    exact ⟨fun w=>c⁻¹*w,analyticAt_const.mul analyticAt_id,Eventually.of_forall (fun _=>rfl)⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.periodTorusScalingHomeomorph_biholomorphic
