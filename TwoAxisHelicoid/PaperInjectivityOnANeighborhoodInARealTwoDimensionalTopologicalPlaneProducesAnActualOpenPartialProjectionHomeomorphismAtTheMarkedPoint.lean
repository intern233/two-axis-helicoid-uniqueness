import TwoAxisHelicoid.PaperAnArbitraryContinuousInjectiveMaterialPlaneCoordinateIsAnOpenEmbedding
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Invariance of domain converts the given neighborhood injectivity of the projection into the actual partial homeomorphism used at the rim. -/
theorem neighborhood_injectivity_of_a_continuous_projection_on_a_topological_plane_supplies_its_genuine_local_inverse
    {M:Type*}[TopologicalSpace M](G:ℂ≃ₜM)(P:M→ℂ)(pc:Continuous P)(y:M)
    (localInj:∃U∈𝓝 y,InjOn P U):∃e:OpenPartialHomeomorph M ℂ,y∈e.source ∧ EqOn P e e.source:=by
  classical
  obtain ⟨U,Uy,inj⟩:=localInj
  let z:=G.symm y
  have nb:G ⁻¹' U∈𝓝 z:=G.continuous.continuousAt.preimage_mem_nhds (by simpa only [z,G.apply_symm_apply] using Uy)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp nb
  let B:=OpenPartialHomeomorph.univBall (E:=ℂ) z r
  have bsrc:B.source=univ:=OpenPartialHomeomorph.univBall_source z r
  let f:=G ∘ B
  have fe:IsOpenEmbedding f:=G.isOpenEmbedding.comp (B.isOpenEmbedding bsrc)
  have inU(w:ℂ):f w∈U:=by
    apply sub
    rw [←OpenPartialHomeomorph.univBall_target (E:=ℂ) z rp]
    exact B.map_source (bsrc ▸ mem_univ w)
  let g:=P ∘ f
  have ge:IsOpenEmbedding g:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding g (pc.comp fe.continuous) (fun i j eq=>fe.injective (inj (inU i) (inU j) eq))
  let e₁:=fe.toOpenPartialHomeomorph f
  let e₂:=ge.toOpenPartialHomeomorph g
  let e:=e₁.symm.trans e₂
  have fy:f 0=y:=by
    change G (OpenPartialHomeomorph.univBall (E:=ℂ) z r 0)=y
    rw [OpenPartialHomeomorph.univBall_apply_zero,G.apply_symm_apply]
  have eh:y∈e₁.target:=⟨0,mem_univ _,fy⟩
  refine ⟨e,⟨eh,mem_univ _⟩,?_⟩
  intro p hp
  have zsrc:p∈e₁.target:=hp.1
  change P p=P (f (e₁.symm p))
  exact congrArg P (e₁.right_inv zsrc).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.neighborhood_injectivity_of_a_continuous_projection_on_a_topological_plane_supplies_its_genuine_local_inverse
