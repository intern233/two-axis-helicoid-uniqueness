import TwoAxisHelicoid.PaperSheetInverseGerm
import TwoAxisHelicoid.FirstHitNormalGraph
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace ContDiff Topology

/-- The actual points of an original sheet lying transversely on normal lines of a target, keeping both their height and their original surface point. -/
def NormalSheetIncidence {M:Type*} (U:Set ℂ) (X V:ℂ→E3) (Y N:M→E3) : Set (ℂ×(M×ℝ)) :=
  {q|q.1∈U ∧ X q.1+q.2.2 • V q.1=Y q.2.1 ∧ ⟪V q.1,N q.2.1⟫≠0}

private theorem transverse_normal_linear_equiv (A:ℂ→L[ℝ]E3) (inj:Injective A) {v m:E3}
    (ort:∀ u,⟪A u,m⟫=0) (angle:⟪v,m⟫≠0):
    ∃ T:(ℂ×ℝ)≃L[ℝ]E3,∀ w t,T (w,t)=A w-t • v:=by
  let D:=A.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)-(ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight v
  have di:Function.Injective D:=by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w,t⟩ dz
    change A w-t • v=0 at dz
    have test:=congrArg (fun x=>⟪x,m⟫) dz
    simp only [inner_sub_left,real_inner_smul_left,ort,inner_zero_left,zero_sub,neg_eq_zero] at test
    have ht: t=0:=(mul_eq_zero.mp test).resolve_right angle
    subst t
    rw [zero_smul,sub_zero] at dz
    exact Prod.ext (inj (dz.trans (map_zero _).symm)) rfl
  have dims:Module.finrank ℝ (ℂ×ℝ)=Module.finrank ℝ E3:=by
    simp only [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,finrank_euclideanSpace_fin]
  have bij:Bijective D:=⟨di,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims (f:=D.toLinearMap)).mp di⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,fun _ _=>rfl⟩

/-- The parameter projection on the true transverse incidence space is a local homeomorphism. This permits continuation of each chosen sheet along paths on the limiting disk. -/
theorem normal_sheet_incidence_is_local_homeomorph {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U:Set ℂ} (op:IsOpen U) (X V:ℂ→E3) (Y N:M→E3)
    (sx:ContDiffOn ℝ ∞ X U) (sv:ContDiffOn ℝ ∞ V U) (cn:Continuous N)
    (chart:∀ p:M,
      let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀ w,⟪fderiv ℝ (Y ∘ e.symm) (e p) w,N p⟫=0) :
    IsLocalHomeomorph (fun p:NormalSheetIncidence U X V Y N=>p.1.1) := by
  classical
  let E:=NormalSheetIncidence U X V Y N
  let F:=fun p:E=>p.1.1
  have cf:Continuous F:=continuous_fst.comp continuous_subtype_val
  intro p
  let z:=p.1.1
  let m:=p.1.2.1
  let t:=p.1.2.2
  have inside:z∈U:=p.2.1
  have hit:X z+t • V z=Y m:=p.2.2.1
  have angle:⟪V z,N m⟫≠0:=p.2.2.2
  let e:=chartAt ℂ m
  have em:m∈e.source:=mem_chart_source ℂ m
  have et:e m∈e.target:=e.map_source em
  have hX:=sx.contDiffAt (op.mem_nhds inside)
  have hV:=sv.contDiffAt (op.mem_nhds inside)
  obtain ⟨hY,inj,ort⟩:=chart m
  obtain ⟨T,linear⟩:=transverse_normal_linear_equiv (fderiv ℝ (Y ∘ e.symm) (e m)) inj ort angle
  have hit':X z+t • V z=(Y ∘ e.symm) (e m):=by rw [Function.comp_apply,e.left_inv em];exact hit
  obtain ⟨w,u,w0,u0,sw,su,sol⟩:=local_normal_graph_of_transverse hX hV hY hit' T linear
  obtain ⟨J,Jn,only⟩:=normal_line_solutions_unique (t₀:=t) hX hV hY T linear
  let f:=e.symm ∘ w
  have f0:f z=m:=by change e.symm (w z)=m; rw [w0,e.left_inv em]
  have cf0:ContinuousAt f z:=(e.symm.continuousAt (w0 ▸ et)).comp sw.continuousAt
  have v0:⟪V z,N (f z)⟫≠0:=by rwa [f0]
  have good:∀ᶠ a in 𝓝 z,(a,(f a,u a))∈E:=by
    have cinner:ContinuousAt (fun a=>⟪V a,N (f a)⟫) z:=hV.continuousAt.inner (cn.continuousAt.comp cf0)
    filter_upwards [op.mem_nhds inside,sol,cinner.eventually_ne v0] with a aa sa tilt
    exact ⟨aa,sa,tilt⟩
  let G:=fun a=>if h:(a,(f a,u a))∈E then (⟨(a,(f a,u a)),h⟩:E) else p
  have Gv:∀ᶠ a in 𝓝 z,(G a).1=(a,(f a,u a)):=good.mono (fun a h=>by simp only [G,dite_eq_left h])
  have wp:=sw.of_le (show (1:ℕ∞ω)≤∞ by simp)
  have up:=su.of_le (show (1:ℕ∞ω)≤∞ by simp)
  have wm:∀ᶠ a in 𝓝 z,w a∈e.target:=sw.continuousAt (w0 ▸ e.open_target.mem_nhds et)
  have cG:∃ W∈𝓝 z,ContinuousOn G W:=by
    obtain ⟨W,subW,oW,zW⟩:=_root_.mem_nhds_iff.mp (((wp.eventually (by simp)).and (up.eventually (by simp))).and (wm.and Gv))
    have csw:ContinuousOn w W:=fun a ha=>(subW ha).1.1.continuousAt.continuousWithinAt
    have csu:ContinuousOn u W:=fun a ha=>(subW ha).1.2.continuousAt.continuousWithinAt
    have csf:ContinuousOn f W:=e.symm.continuousOn.comp csw (fun a ha=>(subW ha).2.1)
    refine ⟨W,oW.mem_nhds zW,(show Topology.IsInducing (Subtype.val:E→ℂ×(M×ℝ)) from ⟨rfl⟩).continuousOn_iff.mpr ?_⟩
    exact (continuousOn_id.prodMk (csf.prodMk csu)).congr (fun a ha=>(subW ha).2.2)
  have cp:Continuous (fun q:E=>q.1.2.1):=continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have ch:Continuous (fun q:E=>q.1.2.2):=continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have cwJ:ContinuousAt (fun a:ℂ=>(a,(w a,u a))) z:=continuousAt_id.prodMk (sw.continuousAt.prodMk su.continuousAt)
  have cw0:(z,(w z,u z))=(z,(e m,t)):=by rw [w0,u0]
  have j1:∀ᶠ a in 𝓝 z,(a,(w a,u a))∈J:=cwJ.preimage_mem_nhds (cw0 ▸ Jn)
  have cpJ:ContinuousAt (fun q:E=>(q.1.1,(e q.1.2.1,q.1.2.2))) p:=cf.continuousAt.prodMk (((e.continuousAt em).comp cp.continuousAt).prodMk ch.continuousAt)
  have ca:∀ᶠ q in 𝓝 p,q.1.2.1∈e.source:=cp.continuousAt (e.open_source.mem_nhds em)
  have gi:∀ᶠ q in 𝓝 p,G (F q)=q:=by
    filter_upwards [cf.continuousAt.preimage_mem_nhds Gv,ca,cpJ.preimage_mem_nhds Jn,
       cf.continuousAt.preimage_mem_nhds j1,cf.continuousAt.preimage_mem_nhds sol] with q gr eqs qJ wJ solved
    let b:=F q
    have raw:X b+q.1.2.2 • V b=(Y ∘ e.symm) (e q.1.2.1):=by rw [Function.comp_apply,e.left_inv eqs];exact q.2.2.1
    have same:=only (b,(w b,u b)) wJ (b,(e q.1.2.1,q.1.2.2)) qJ rfl solved raw
    have we:w b=e q.1.2.1:=congrArg (fun h:ℂ×(ℂ×ℝ)=>h.2.1) same
    have ue:u b=q.1.2.2:=congrArg (fun h:ℂ×(ℂ×ℝ)=>h.2.2) same
    apply Subtype.ext
    rw [gr]
    exact Prod.ext rfl (Prod.ext (show f b=q.1.2.1 by change e.symm (w b)=_;rw [we,e.left_inv eqs]) ue)
  exact sheet_local_inverse_of_germs cf cG gi (Gv.mono (fun a eq=>congrArg Prod.fst eq))

end TwoAxisHelicoid.Paper
