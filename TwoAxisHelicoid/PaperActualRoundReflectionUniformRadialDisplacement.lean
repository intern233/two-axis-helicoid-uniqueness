import TwoAxisHelicoid.PaperAntiholomorphicRoundEndBoundaryLimits
import TwoAxisHelicoid.PaperUniformRadialSpeedOfAnalyticRoundCollarMaps
import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff

/-- A genuine antiholomorphic end action differs from its boundary
value at the radial projection by at most a uniform multiple of the
original collar depth. -/
theorem actual_round_antiholomorphic_action_has_uniform_radial_displacement
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (B:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (trace:∀w:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 (B w:ℂ))):
    ∃h>r,∃K>0,∀w:RoundEndIdealCircle r,∀ρ:ℝ,r<ρ → ρ<h →
      dist (d (f (d.symm (roundIdealRadialPoint w ρ)))) (B w:ℂ)≤K*(ρ-r):=by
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
  obtain ⟨a,ap,K,kp,speed⟩:=analytic_round_collar_radial_speed_uniform_up_to_every_boundary_value rp rb an
    (fun z lo hi=>(out z lo hi).1) (fun z e=>(out z (e ▸ rb) e.le).2.le) limit
  refine ⟨r*Real.exp a,lt_mul_of_one_lt_right rp (Real.one_lt_exp_iff.mpr ap),K/r,div_pos kp rp,?_⟩
  intro w ρ low high
  let p:=conj (w:ℂ)
  have pn:‖p‖=r:=by simp [p,w.property]
  have reverse:Tendsto conj (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [p,starRingEnd_self_apply] using (Complex.continuous_conj.tendsto p).mono_left (nhdsWithin_le_nhds (s:={z:ℂ|r<‖z‖})),?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz;simpa only [norm_conj] using hz
  have tr:Tendsto Q (𝓝[{z:ℂ|r<‖z‖}] p) (𝓝 (B w:ℂ)):=(trace w).comp reverse
  let x:=Real.log (ρ/r)
  have pos:0<ρ/r:=div_pos (rp.trans low) rp
  have xp:0<x:=Real.log_pos ((one_lt_div rp).mpr low)
  have xa:x<a:=by apply Real.log_lt_iff_lt_exp pos |>.mpr;exact (div_lt_iff₀ rp).mpr (by linarith only [high,mul_comm r (Real.exp a)])
  have eqp:conj (p*Complex.exp (x:ℂ))=roundIdealRadialPoint w ρ:=by
    rw [←Complex.ofReal_exp,show Real.exp x=ρ/r from Real.exp_log pos,map_mul]
    simp only [p,starRingEnd_self_apply,Complex.conj_ofReal,roundIdealRadialPoint,Complex.real_smul,mul_comm]
  have bound:=speed p (B w:ℂ) pn (B w).property tr x xp xa
  change dist (d (f (d.symm (conj (p*Complex.exp (x:ℂ)))))) (B w:ℂ)≤K*x at bound
  rw [eqp] at bound
  have est:x≤ρ/r-1:=Real.log_le_sub_one_of_pos pos
  calc _ ≤ K*x:=bound
       _ ≤ K*(ρ/r-1):=mul_le_mul_of_nonneg_left est kp.le
       _ = (K/r)*(ρ-r):=by field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_round_antiholomorphic_action_has_uniform_radial_displacement
