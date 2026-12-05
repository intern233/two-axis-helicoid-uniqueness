import TwoAxisHelicoid.PaperRoundEndIdealReflectionNontrivial
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff
/-- Equality of the two boundary actions of antiholomorphic end maps
forces equality on an actual neighborhood of the end itself. -/
theorem equal_ideal_actions_force_equal_antiholomorphic_end_germs
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f g:M≃ₜM)(af:AntiholomorphicInSurfaceCharts f)(ag:AntiholomorphicInSurfaceCharts g)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (B:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (lf:∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ)))
    (lg:∀p:RoundEndIdealCircle r,Tendsto (d ∘ g ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ))):
    ∀ᶠ x in cocompact M,f x=g x:=by
  let Q(h:M≃ₜM):ℂ→ℂ:=d ∘ h ∘ d.symm ∘ conj
  let U:Set ℂ:={z|r<‖z‖}
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  obtain ⟨tf,rf,stayF⟩:=round_collar_homeomorph_enters_cocompact d f escape src
  obtain ⟨tg,rg,stayG⟩:=round_collar_homeomorph_enters_cocompact d g escape src
  let b:ℝ:=(r+min R (min tf tg))/2
  have rb:r<b:=by dsimp [b];linarith [lt_min rr (lt_min rf rg)]
  have bR:b<R:=by dsimp [b];linarith [min_le_left R (min tf tg)]
  have bt:b<min tf tg:=by dsimp [b];linarith [min_le_right R (min tf tg),lt_min rf rg]
  have data(h:M≃ₜM)(ah:AntiholomorphicInSurfaceCharts h)
      (stay:∀w:ℂ,r<‖w‖→‖w‖≤b→h (d.symm w)∈d.source)
      (z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):AnalyticAt ℂ (Q h) z ∧ ‖Q h z‖<R:=by
    have inside:conj z∈d.target:=by rw [target];exact ⟨by simpa only [norm_conj] using lo,by simpa only [norm_conj] using hi.trans_lt bR⟩
    have ok:=stay (conj z) (by simpa only [norm_conj] using lo) (by simpa only [norm_conj] using hi)
    have go:=d.map_source ok
    rw [target] at go
    exact ⟨by simpa only [Q,d.right_inv inside,starRingEnd_self_apply] using ah d d atlas atlas _ (d.map_target inside) ok,go.2⟩
  have fo(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):=data f af (fun w l h=>stayF w l (h.trans_lt (bt.trans_le (min_le_left _ _)))) z lo hi
  have gi(z:ℂ)(lo:r<‖z‖)(hi:‖z‖≤b):=data g ag (fun w l h=>stayG w l (h.trans_lt (bt.trans_le (min_le_right _ _)))) z lo hi
  let H(z:ℂ):=Q f z-Q g z
  have zero(p:RoundEndIdealCircle r):Tendsto H (𝓝[U] (p:ℂ)) (𝓝 0):=by
    let q:RoundEndIdealCircle r:=⟨conj (p:ℂ),by rw [norm_conj,p.property]⟩
    have rev:Tendsto conj (𝓝[U] (p:ℂ)) (𝓝[U] (q:ℂ)):=by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto,
        by filter_upwards [self_mem_nhdsWithin] with z hz;change r<‖conj z‖;rw [norm_conj];exact hz⟩
    have cv:=((lf q).comp rev).sub ((lg q).comp rev)
    rw [sub_self] at cv;exact cv
  have germ(z:ℂ)(lo:r<‖z‖)(hi:‖z‖<b):Q f z=Q g z:=by
    apply sub_eq_zero.mp
    exact analytic_annular_inner_boundary_unique (f:=H) rp rb (fun w l h=>((fo w l h).1.differentiableAt).sub (gi w l h).1.differentiableAt)
      (M:=2*R) (fun w eq=>(norm_sub_le _ _).trans (by linarith [(fo w (eq ▸ rb) eq.le).2,(gi w (eq ▸ rb) eq.le).2])) zero lo hi
  filter_upwards [src,atR.eventually (gt_mem_nhds rb)] with x sx hx
  have tx:=d.map_source sx
  rw [target] at tx
  have cf:=stayF _ tx.1 (hx.trans (bt.trans_le (min_le_left _ _)))
  have cg:=stayG _ tx.1 (hx.trans (bt.trans_le (min_le_right _ _)))
  rw [d.left_inv sx] at cf cg
  apply d.injOn cf cg
  have eq:=germ (conj (d x)) (by simpa only [norm_conj] using tx.1) (by simpa only [norm_conj] using hx)
  simpa only [Q,Function.comp_apply,starRingEnd_self_apply,d.left_inv sx] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.equal_ideal_actions_force_equal_antiholomorphic_end_germs

