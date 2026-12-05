import TwoAxisHelicoid.PaperActualUnivalentBoundaryLogChartHasAnalyticPositiveDerivative
import TwoAxisHelicoid.PaperRoundEndReflectionIdealHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff

/-- Genuine antiholomorphic collar germs, at a prescribed fixed
material boundary value, in its genuine unscaled log coordinates. -/
theorem original_antiholomorphic_end_at_a_fixed_mark_has_a_positive_reflected_log_germ
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (p:RoundEndIdealCircle r)(trace:Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (p:ℂ))):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F 0 ∧ F 0=0 ∧ (∃a:ℝ,0≤a ∧ HasDerivAt F (a:ℂ) 0) ∧
      ∀ᶠ z in 𝓝[{z:ℂ|0<z.re}] 0,F z=Complex.log (d (f (d.symm ((p:ℂ)*Complex.exp (conj z))))/(p:ℂ)):=by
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
  let q:=conj (p:ℂ)
  have qn:‖q‖=r:=by simp [q,p.property]
  have reverse:Tendsto conj (𝓝[{z:ℂ|r<‖z‖}] q) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [q,starRingEnd_self_apply] using (Complex.continuous_conj.tendsto q).mono_left (nhdsWithin_le_nhds (s:={z:ℂ|r<‖z‖})),?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz;simpa only [norm_conj] using hz
  have tr:Tendsto Q (𝓝[{z:ℂ|r<‖z‖}] q) (𝓝 (p:ℂ)):=trace.comp reverse
  obtain ⟨F,fa,fz,der,law⟩:=analytic_round_collar_positive_logarithmic_extension_at_each_true_boundary_value rp rb an
    (fun z lo hi=>(out z lo hi).1) (fun z e=>(out z (e ▸ rb) e.le).2.le) limit qn p.property tr
  refine ⟨F,fa,fz,der,?_⟩
  filter_upwards [law] with z hz
  simpa only [Q,q,Function.comp_apply,map_mul,starRingEnd_self_apply,Complex.exp_conj] using hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_antiholomorphic_end_at_a_fixed_mark_has_a_positive_reflected_log_germ
