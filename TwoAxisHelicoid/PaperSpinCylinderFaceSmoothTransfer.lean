import TwoAxisHelicoid.PaperSpinBoundaryArcSmoothTransfer

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {C:Set ℂ} {A:Set Y} {I:Type} {d:ℝ} {H:A ≃ₜ SpinSaddleCylinders I d ⊕ C}

theorem spinCirclePatch_curve_regular {γ:ℝ→A} {t:ℝ} (cγ:Continuous γ)
    {i:I} {v:Icc (-d) d} (patch:SpinPhysicalCirclePatch A C d I H (γ t))
    (coord:∀x:ℝ,H (γ x)=Sum.inl (⟨i,(x:OrientationCircle)⟩,v)) :
    SmoothRegularSurfaceGerm (fun x=>(γ x).1) t := by
  obtain ⟨j,θ,e,F,G,hz,F0,sf,sg,tr⟩:=patch
  have e0:=Sum.inl.inj (hz.symm.trans (coord t))
  have eve:e=v:=congrArg Prod.snd e0
  subst e
  have th:(θ:OrientationCircle)=(t:OrientationCircle):=congrArg (fun b:SpinSaddleCylinders I d=>b.1.2) e0
  let k:=θ-t
  let L (x:ℝ):=x+k
  have Lt:L t=θ:=by dsimp [L,k];ring
  have kth:(k:OrientationCircle)=0:=by change ((θ-t:ℝ):OrientationCircle)=0;rw [AddCircle.coe_sub,th,sub_self]
  have angle (x:ℝ):(L x:OrientationCircle)=(x:OrientationCircle):=by
    change ((x+k:ℝ):OrientationCircle)=_
    rw [AddCircle.coe_add,kth,add_zero]
  let u (x:ℝ):=(F (γ x).1).1
  have shr:ContinuousAt (fun x:ℝ=>(γ x).1) t:=(continuous_subtype_val.comp cγ).continuousAt
  have sf2:ContinuousAt (fun x:ℝ=>F (γ x).1) t:=sf.continuousAt.comp (f:=fun x:ℝ=>(γ x).1) shr
  have cu:ContinuousAt u t:=continuous_fst.continuousAt.comp (f:=fun x:ℝ=>F (γ x).1) sf2
  have u0:u t=θ:=congrArg Prod.fst F0
  have near:∀ᶠ x in 𝓝 t, (u x:OrientationCircle)=(x:OrientationCircle) ∧ F (γ x).1=(u x,v.1) ∧ G (u x,v.1)=(γ x).1:=by
    filter_upwards [cγ.continuousAt tr] with x hx
    obtain ⟨r,a,hr,fr,gr⟩:=hx
    have p:=Sum.inl.inj (hr.symm.trans (coord x))
    have ra:(r:OrientationCircle)=(x:OrientationCircle):=congrArg (fun b:SpinSaddleCylinders I d=>b.1.2) p
    have av:a=v:=congrArg Prod.snd p
    have ur:u x=r:=congrArg Prod.fst fr
    rw [ur,←av]
    exact ⟨ra,fr,gr⟩
  obtain ⟨c,ct,ce⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph θ
  have cu0:u t∈c.source:=u0 ▸ ct
  have cl0:L t∈c.source:=Lt ▸ ct
  have cl:Continuous L:=continuous_id.add continuous_const
  have same:u =ᶠ[𝓝 t] L:=by
    filter_upwards [cu (c.open_source.mem_nhds cu0),cl.continuousAt (c.open_source.mem_nhds cl0),near] with x ux lx e
    apply c.injOn ux lx
    rw [←ce];exact e.1.trans (angle x).symm
  have Ls:ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ L:=(contDiff_id.add contDiff_const).contMDiff
  have pair:ContMDiff 𝓘(ℝ) RR ∞ (fun x:ℝ=>(L x,v.1)):=Ls.prodMk contMDiff_const
  have γs:ContMDiffAt 𝓘(ℝ) Rp ∞ (fun x=>(γ x).1) t:=by
    have sG:ContMDiffAt RR Rp ∞ G (L t,v.1):=Lt ▸ sg
    apply (sG.comp t (pair t)).congr_of_eventuallyEq
    filter_upwards [same,near] with x eq h
    exact (eq ▸ h.2.2).symm
  let read:Y→ℝ:=fun p=>(F p).1-k
  have proj:ContMDiffAt Rp 𝓘(ℝ) ∞ (fun p=>(F p).1) (γ t).1:=contMDiffAt_fst.comp _ sf
  have rd:ContMDiffAt Rp 𝓘(ℝ) ∞ read (γ t).1:=proj.sub contMDiffAt_const
  apply spinArcRegular_of_read γs rd
  filter_upwards [same] with x eq
  change u x-k=x
  rw [eq];dsimp [L];ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCirclePatch_curve_regular
