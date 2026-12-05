import TwoAxisHelicoid.PaperContinuousTailFiniteIdealCluster
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate
/-- Every proper material ray pointwise fixed by an actual reflection
has a single limiting collar coordinate, and this endpoint is a fixed
point of its induced ideal-circle involution. -/
theorem reflected_proper_material_ray_has_one_ideal_endpoint
    {M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)
    {r R:ℝ}(core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
    (fixedFinite:{p:RoundEndIdealCircle r|B p=p}.Finite)
    (limit:∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ)))
    (γ:ℝ→M)(ct:Continuous γ)(far:Tendsto γ atTop (cocompact M))(fixed:∀t:ℝ,f (γ t)=γ t):
    ∃p:RoundEndIdealCircle r,B p=p ∧ Tendsto (d ∘ γ) atTop (𝓝 (p:ℂ)):=by
  let K:Set ℂ:=Subtype.val '' {p:RoundEndIdealCircle r|B p=p}
  have finite:K.Finite:=fixedFinite.image _
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  have inEnd:∀ᶠ t in atTop,γ t∈d.source:=far src
  obtain ⟨T,st⟩:=eventually_atTop.mp inEnd
  have smooth:ContinuousOn (d ∘ γ) (Ici T):=d.continuousOn.comp ct.continuousOn (fun t h=>st t h)
  have find(q:ℕ→ℝ)(inf:Tendsto q atTop atTop):∃p∈K,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun n=>d (γ (q (j n)))) atTop (𝓝 p):=by
    let Z(n:ℕ):ℂ:=d (γ (q n))
    have norm:Tendsto (fun n=>‖Z n‖) atTop (𝓝 r):=(atR.comp far).comp inf
    have inside:∀ᶠ n in atTop, Z n∈closedBall (0:ℂ) (r+1):=by
      filter_upwards [norm.eventually (gt_mem_nhds (by linarith:r<r+1))] with n main
      exact mem_closedBall_zero_iff.mpr main.le
    obtain ⟨u,_,j,mono,conv⟩:=(isCompact_closedBall (0:ℂ) (r+1)).tendsto_subseq' inside.frequently
    have ur:‖u‖=r:=tendsto_nhds_unique conv.norm (norm.comp mono.tendsto_atTop)
    let p:RoundEndIdealCircle r:=⟨u,ur⟩
    have near:∀ᶠ n in atTop,γ (q (j n))∈d.source:=((inf.comp mono.tendsto_atTop).eventually inEnd)
    have ext:Tendsto (Z ∘ j) atTop (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)):=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨conv,near.mono fun n h=>?_⟩
      have t:=d.map_source h
      rw [target] at t
      exact t.1
    have val:Tendsto (Z ∘ j) atTop (𝓝 (B p:ℂ)):=((limit p).comp ext).congr' (by
      filter_upwards [near] with n h
      change d (f (d.symm (d (γ (q (j n))))))=d (γ (q (j n)))
      rw [d.left_inv h,fixed])
    have fix:B p=p:=Subtype.ext (tendsto_nhds_unique val conv)
    exact ⟨u,⟨p,fix,rfl⟩,j,mono,conv⟩
  obtain ⟨_,⟨p,fix,rfl⟩,endp⟩:=continuous_tail_single_finite_cluster (d ∘ γ) K finite ⟨T,smooth⟩ find
  exact ⟨p,fix,endp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reflected_proper_material_ray_has_one_ideal_endpoint

