import TwoAxisHelicoid.PaperAnnularInnerBoundaryDetermination
import TwoAxisHelicoid.PaperRoundEndReflectionIdealHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- An exterior holomorphic collar map cannot agree with complex
conjugation everywhere on its inner circle. Otherwise multiplying
by the argument coordinate would force an inversion into the hole. -/
theorem analytic_exterior_collar_not_conjugation {f:ℂ→ℂ}{r b M:ℝ}(rp:0<r)(rb:r<b)
    (an:∀z:ℂ,r<‖z‖→‖z‖≤b→DifferentiableAt ℂ f z)
    (outer:∀z:ℂ,‖z‖=b→‖f z‖≤M)
    (target:∀z:ℂ,r<‖z‖→‖z‖<b→ r < ‖f z‖):
    ¬∀p:RoundEndIdealCircle r,Tendsto f (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (conj (p:ℂ))):=by
  intro limit
  let H(w:ℂ):=w*f w-(r:ℂ)^2
  have lh(p:RoundEndIdealCircle r):Tendsto H (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 0):=by
    have ident:(p:ℂ)*conj (p:ℂ)=(r:ℂ)^2:=by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p.property];norm_cast
    have cv:=((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x:=𝓝 (p:ℂ)))).mul (limit p)).sub (tendsto_const_nhds (x:=(r:ℂ)^2))
    rw [ident,sub_self] at cv
    exact cv
  let s:ℝ:=(r+b)/2
  have rs:r<s:=by dsimp [s];linarith
  have sb:s<b:=by dsimp [s];linarith
  have sz:‖(s:ℂ)‖=s:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rp.trans rs)]
  have z:H (s:ℂ)=0:=analytic_annular_inner_boundary_unique rp rb
    (fun w lo hi=>(differentiableAt_id.mul (an w lo hi)).sub_const _) (M:=b*M+r^2)
    (fun w edge=>by
      change ‖w*f w-(r:ℂ)^2‖≤_
      apply (norm_sub_le _ _).trans
      rw [norm_mul,edge,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      linarith [mul_le_mul_of_nonneg_left (outer w edge) (rp.trans rb).le]) lh
    (by simpa only [sz] using rs) (by simpa only [sz] using sb)
  have exactVal:(s:ℂ)*f (s:ℂ)=(r:ℂ)^2:=sub_eq_zero.mp z
  have absVal:=congrArg norm exactVal
  rw [norm_mul,sz,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at absVal
  have high:=target (s:ℂ) (by rwa [sz]) (by rwa [sz])
  nlinarith [mul_lt_mul_of_pos_left high (rp.trans rs),mul_lt_mul_of_pos_right rs rp]

/-- The ideal circle action of a true antiholomorphic end involution
cannot be the identity. -/
theorem antiholomorphic_end_ideal_action_nontrivial
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
    (limit:∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ))):
    (B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id:=by
  intro same
  let Q:=d ∘ f ∘ d.symm ∘ conj
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  obtain ⟨t,rt,stay⟩:=round_collar_homeomorph_enters_cocompact d f escape src
  let b:ℝ:=(r+min R t)/2
  have rb:r<b:=by dsimp [b];linarith [lt_min rr rt]
  have bR:b<R:=by dsimp [b];linarith [min_le_left R t]
  have bt:b<t:=by dsimp [b];linarith [min_le_right R t]
  have mapped(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):f (d.symm (conj z))∈d.source:=
    stay _ (by simpa only [norm_conj] using lo) (by simpa only [norm_conj] using hi.trans_lt bt)
  have out(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):r<‖Q z‖ ∧ ‖Q z‖<R:=by
    have h:=d.map_source (mapped z lo hi)
    rwa [target] at h
  have an(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):AnalyticAt ℂ Q z:=by
    have a:conj z∈d.target:=by rw [target];exact ⟨by simpa only [norm_conj] using lo,by simpa only [norm_conj] using hi.trans_lt bR⟩
    have h:=anti d d atlas atlas _ (d.map_target a) (mapped z lo hi)
    simpa only [d.right_inv a,starRingEnd_self_apply] using h
  apply analytic_exterior_collar_not_conjugation rp rb (fun z lo hi=>(an z lo hi).differentiableAt)
    (fun z e=>(out z (e ▸ rb) e.le).2.le) (fun z lo hi=>(out z lo hi.le).1)
  intro p
  let q:RoundEndIdealCircle r:=⟨conj (p:ℂ),by rw [norm_conj,p.property]⟩
  have eq:B q=q:=congrFun same q
  have rev:Tendsto conj (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝[{z:ℂ|r<‖z‖}] (q:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto,
      by filter_upwards [self_mem_nhdsWithin] with z hz;simpa only [norm_conj] using hz⟩
  simpa only [Q,Function.comp_def,eq] using (limit q).comp rev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.antiholomorphic_end_ideal_action_nontrivial

