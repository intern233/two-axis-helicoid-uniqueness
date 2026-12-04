import TwoAxisHelicoid.PaperSpinMergePhysicalCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z I:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem spin_diffeomorphism_of_finite_closed_pieces [Finite I] [CompactSpace Y] [T2Space Z]
    (P:I→Set Y) (Q:I→Set Z) (c:I→PartialDiffeomorph Rp Rp Y Z ∞)
    (closed:∀i,IsClosed (P i)) (src:∀i,P i⊆(c i).source)
    (cover:∀y,∃i,y∈P i) (onto:∀z,∃i,z∈Q i) (maps:∀i,c i '' P i=Q i)
    (agree:∀i j,∀x∈P i∩P j,(c i:Y→Z)=ᶠ[𝓝 x] c j)
    (hits:∀i j,Q i∩Q j⊆c i '' (P i∩P j)):
    ∃F:Y≃ₘ^∞⟮Rp,Rp⟯Z,∀i,∀x∈P i,(F:Y→Z)=ᶠ[𝓝 x] c i:=by
  classical
  let pick (x:Y):I:=(cover x).choose
  have picked (x:Y):x∈P (pick x):=(cover x).choose_spec
  let f (x:Y):Z:=c (pick x) x
  have localEq (i:I) (x:Y) (hx:x∈P i):f=ᶠ[𝓝 x] c i:=by
    have cond (j:I):∀ᶠ u in 𝓝 x,u∈P j→c j u=c i u:=by
      by_cases h:x∈P j
      · filter_upwards [agree j i x ⟨h,hx⟩] with u e _ using e
      · filter_upwards [(closed j).isOpen_compl.mem_nhds h] with u n h' using False.elim (n h')
    filter_upwards [Filter.eventually_all.mpr cond] with u hu
    exact hu (pick u) (picked u)
  have smooth:ContMDiff Rp Rp ∞ f:=by
    intro x
    have s:=src _ (picked x)
    exact (((c (pick x)).contMDiffOn_toFun _ s).contMDiffAt ((c (pick x)).open_source.mem_nhds s)).congr_of_eventuallyEq (localEq _ x (picked x))
  have inj:Injective f:=by
    intro x y e
    let i:=pick x
    let j:=pick y
    have qi:f x∈Q i:=maps i ▸ mem_image_of_mem (c i) (picked x)
    have qj:f x∈Q j:=e.symm ▸ (maps j ▸ mem_image_of_mem (c j) (picked y))
    obtain ⟨w,hw,ew⟩:=hits i j ⟨qi,qj⟩
    have xx:w=x:=(c i).toOpenPartialHomeomorph.injOn (src i hw.1) (src i (picked x)) ew
    have yy:w=y:=(c j).toOpenPartialHomeomorph.injOn (src j hw.2) (src j (picked y)) (((agree i j w hw).self_of_nhds).symm.trans (ew.trans e))
    exact xx.symm.trans yy
  have sur:Surjective f:=by
    intro z
    obtain ⟨i,hi⟩:=onto z
    rw [←maps] at hi
    obtain ⟨w,hw,rfl⟩:=hi
    exact ⟨w,(localEq i w hw).self_of_nhds⟩
  let E:Y≃Z:=Equiv.ofBijective f ⟨inj,sur⟩
  let D:Y≃ₜZ:=Continuous.homeoOfEquivCompactToT2 (f:=E) smooth.continuous
  have back:ContMDiff Rp Rp ∞ D.symm:=by
    intro z
    let x:=D.symm z
    let i:=pick x
    have hxi:=picked x
    have xs:x∈(c i).source:=src i hxi
    have eq:c i x=z:=((localEq i x hxi).self_of_nhds).symm.trans (D.apply_symm_apply z)
    have zs:z∈(c i).target:=eq ▸ (c i).map_source xs
    have rev:(D.symm:Z→Y)=ᶠ[𝓝 z] (c i).symm:=by
      filter_upwards [D.symm.continuous.continuousAt (localEq i x hxi),D.symm.continuous.continuousAt ((c i).open_source.mem_nhds xs)] with v ev hv
      change f (D.symm v)=c i (D.symm v) at ev
      have xv:c i (D.symm v)=v:=ev.symm.trans (D.apply_symm_apply v)
      exact ((c i).left_inv hv).symm.trans (congrArg (c i).symm xv)
    exact (((c i).contMDiffOn_invFun _ zs).contMDiffAt ((c i).open_target.mem_nhds zs)).congr_of_eventuallyEq rev
  exact ⟨⟨E,smooth,back⟩,localEq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_diffeomorphism_of_finite_closed_pieces
