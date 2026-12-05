import TwoAxisHelicoid.HolomorphicCoverPullback
import Mathlib.Topology.Compactification.OnePoint.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology Manifold ContDiff
private theorem inverse_holomorphic_of_bijective_homeomorphism {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace ℂ A] [ChartedSpace ℂ B] (e:A≃ₜB)(hd:IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e):
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm:=by
  let D:=hd.diffeomorphOfBijective e.bijective
  have eq:(⇑e.symm:B→A)=D.symm:=by
    funext x
    apply e.injective
    exact (e.apply_symm_apply _).trans (D.apply_symm_apply _).symm
  rw [eq]
  exact D.symm.contMDiff
/-- The genuine one-point filling transfers with the specified finite
Riemann surface structure along a biholomorphic homeomorphism. -/
theorem a_homeomorphic_holomorphic_local_diffeomorphism_preserves_one_point_fillability
    {A B:Type*} [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace ℂ A] [ChartedSpace ℂ B]
    (e:A≃ₜB)(hd:IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm)
    (fill:∃T:ChartedSpace ℂ (OnePoint B),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint B) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:B→OnePoint B)):
    ∃T:ChartedSpace ℂ (OnePoint A),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint A) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:A→OnePoint A):=by
  obtain ⟨T,man,inc⟩:=fill
  let _:=T
  let _:=man
  let k:=e.onePointCongr
  let U:=holomorphicCoverAtlas k.isOpenEmbedding.isLocalHomeomorph
  let _:=U
  have cm:ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e:=inverse_holomorphic_of_bijective_homeomorphism e.symm hd
  have cm':ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω k.symm:=inverse_holomorphic_of_bijective_homeomorphism k (holomorphicCoverAtlas_localDiffeomorph _)
  have eq:(⇑k.symm ∘ OnePoint.some ∘ ⇑e)=(OnePoint.some:A→OnePoint A):=by
    funext x
    change OnePoint.some (e.symm (e x))=OnePoint.some x
    rw [e.symm_apply_apply]
  exact ⟨U,holomorphicCoverAtlas_isManifold _,eq ▸ cm'.comp (inc.comp cm)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_homeomorphic_holomorphic_local_diffeomorphism_preserves_one_point_fillability
