import TwoAxisHelicoid.PaperAnalyticRoundCollarIdealLimits
import TwoAxisHelicoid.OriginalSurfaceSchwarz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- An actual homeomorphism of a surface with a genuine round end
carries every sufficiently far collar uniformly into a prescribed
neighborhood of the end. -/
theorem round_collar_homeomorph_enters_cocompact {M:Type*}[TopologicalSpace M]
    (d:OpenPartialHomeomorph M ℂ) (f:M≃ₜM){r:ℝ}
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {P:Set M}(far:P∈cocompact M):∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→f (d.symm z)∈P:=by
  obtain ⟨K,kc,good⟩:=mem_cocompact.mp far
  obtain ⟨t,rt,off⟩:=escape (f.symm '' K) (kc.image f.symm.continuous)
  refine ⟨t,rt,fun z rz zt=>good ?_⟩
  intro k
  exact off z rz zt ⟨f (d.symm z),k,f.symm_apply_apply _⟩

/-- Schwarz reflections of the ORIGINAL conformal surface induce
genuine two-dimensional angular limits on its positive-radius ideal
circle. No a priori extension of an end automorphism is assumed. -/
theorem antiholomorphic_round_end_boundary_limits
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {p:ℂ}(ep:‖p‖=r):∃v:ℂ,‖v‖=r ∧
      Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 v):=by
  let Q:=d ∘ f ∘ d.symm ∘ conj
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  obtain ⟨t,rt,stay⟩:=round_collar_homeomorph_enters_cocompact d f escape src
  let b:ℝ:=(r+min R t)/2
  have rb:r<b:=by dsimp [b];linarith [lt_min rr rt]
  have bR:b<R:=by dsimp [b];linarith [min_le_left R t]
  have bt:b<t:=by dsimp [b];linarith [min_le_right R t]
  have original(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):conj z∈d.target:=by
    rw [target];exact ⟨by simpa only [norm_conj] using lo,by simpa only [norm_conj] using hi.trans_lt bR⟩
  have mapped(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):f (d.symm (conj z))∈d.source:=stay _ (by simpa only [norm_conj] using lo) (by simpa only [norm_conj] using hi.trans_lt bt)
  have out(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):r<‖Q z‖ ∧ ‖Q z‖<R:=by
    have h:=d.map_source (mapped z lo hi)
    rwa [target] at h
  have an(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):AnalyticAt ℂ Q z:=by
    have a:=original z lo hi
    have h:=anti d d atlas atlas _ (d.map_target a) (mapped z lo hi)
    simpa only [d.right_inv a,starRingEnd_self_apply] using h
  have limit(ε:ℝ)(e:0<ε):∃a:ℝ,r<a ∧ ∀z:ℂ,r<‖z‖→‖z‖<a→ ‖Q z‖≤r+ε:=by
    obtain ⟨a,ra,inRange⟩:=round_collar_homeomorph_enters_cocompact d f escape
      (atR.eventually (gt_mem_nhds (by linarith:r<r+ε)))
    exact ⟨a,ra,fun z lo hi=>(inRange (conj z) (by simpa only [norm_conj] using lo)
      (by simpa only [norm_conj] using hi)).le⟩
  obtain ⟨v,vn,vl⟩:=analytic_round_collar_has_ideal_limit rp rb an (fun z lo hi=>(out z lo hi).1)
    (fun z e=> (out z (e ▸ rb) e.le).2.le) limit (p:=conj p) (by simpa only [norm_conj] using ep)
  refine ⟨v,vn,?_⟩
  have reverse:Tendsto conj (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝[{z:ℂ|r<‖z‖}] (conj p)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto,
      by filter_upwards [self_mem_nhdsWithin] with z hz;simpa only [norm_conj] using hz⟩
  simpa only [Q,Function.comp_def,starRingEnd_self_apply] using vl.comp reverse
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.antiholomorphic_round_end_boundary_limits
