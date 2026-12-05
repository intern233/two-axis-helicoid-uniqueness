import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- Any actual antiholomorphic reflection on a positive-radius
round surface end acts by a homeomorphic involution on its ideal circle.
Its value controls every manner of approach from the whole annulus. -/
theorem round_end_reflection_ideal_homeomorph
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)(inv:Involutive f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r,Involutive B ∧
      ∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ)):=by
  let F:=d ∘ f ∘ d.symm
  let U:Set ℂ:={z|r<‖z‖}
  have ends(p:RoundEndIdealCircle r):∃b:RoundEndIdealCircle r,Tendsto F (𝓝[U] (p:ℂ)) (𝓝 (b:ℂ)):=by
    obtain ⟨v,e,h⟩:=antiholomorphic_round_end_boundary_limits d f anti rp rr atlas core target atR escape p.property
    exact ⟨⟨v,e⟩,h⟩
  choose B limit using ends
  have bc:=round_ideal_boundary_values_continuous rp F B limit
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  obtain ⟨t,rt,stay⟩:=round_collar_homeomorph_enters_cocompact d f escape src
  have invol(p:RoundEndIdealCircle r):B (B p)=p:=by
    let :=round_ideal_outer_neBot rp p
    have small:∀ᶠ z in 𝓝[U] (p:ℂ),r<‖z‖ ∧ ‖z‖<min t R:=by
      have h:‖(p:ℂ)‖<min t R:=by rw [p.property];exact lt_min rt rr
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds h))] with z s k
      exact ⟨s,k⟩
    have properties:∀ᶠ z in 𝓝[U] (p:ℂ),F z∈U ∧ F (F z)=z:=by
      filter_upwards [small] with z h
      have orig:z∈d.target:=by rw [target];exact ⟨h.1,h.2.trans_le (min_le_right _ _)⟩
      have first:f (d.symm z)∈d.source:=stay _ h.1 (h.2.trans_le (min_le_left _ _))
      have dom:=d.map_source first
      rw [target] at dom
      exact ⟨dom.1,by dsimp [F];rw [d.left_inv first,inv,d.right_inv orig]⟩
    have image:Tendsto F (𝓝[U] (p:ℂ)) (𝓝[U] (B p:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨limit p,properties.mono fun _ h=>h.1⟩
    have twice: Tendsto (fun z:ℂ=>F (F z)) (𝓝[U] (p:ℂ)) (𝓝 (B (B p):ℂ)):=(limit (B p)).comp image
    have same:Tendsto (fun z:ℂ=>F (F z)) (𝓝[U] (p:ℂ)) (𝓝 (p:ℂ)):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.congr' (properties.mono fun _ h=>h.2.symm)
    exact Subtype.ext (tendsto_nhds_unique twice same)
  let e:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r:=
    { toEquiv:={toFun:=B,invFun:=B,left_inv:=invol,right_inv:=invol}
      continuous_toFun:=bc
      continuous_invFun:=bc }
  exact ⟨e,invol,limit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_end_reflection_ideal_homeomorph

