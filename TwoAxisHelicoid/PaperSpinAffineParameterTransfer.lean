import TwoAxisHelicoid.PaperSpinRealModelReflection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

theorem spin_complex_smooth_via_charts {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (f:Y→Z) (d:OpenPartialHomeomorph Y ℂ) (e:OpenPartialHomeomorph Z ℂ)
    (hd:d∈IsManifold.maximalAtlas Cp ω Y) (he:e∈IsManifold.maximalAtlas Cp ω Z) {x:Y}
    (hx:x∈d.source) (hy:f x∈e.source) (hcont:ContinuousAt f x)
    (localRead:AnalyticAt ℂ (e ∘ f ∘ d.symm) (d x)) : ContMDiffAt Cp Cp ω f x := by
  let g:=e ∘ f ∘ d.symm
  have at_x:g (d x)=e (f x):=by dsimp [g];rw [d.left_inv hx]
  have read:=localRead.contDiffAt.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hd hx)
  have inv:=contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)
  have inv':ContMDiffAt Cp Cp ω e.symm (g (d x)):=at_x ▸ inv
  apply (inv'.comp x read).congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds hx,hcont (e.open_source.mem_nhds hy)] with y yd ye
  change f y=e.symm (e (f (d.symm (d y))))
  rw [d.left_inv yd,e.left_inv ye]

namespace SpinOddBranchModel
variable (B:SpinOddBranchModel)
/-- Analytic affine-plane coordinates on the actual branched curve. -/
theorem physical_xy_analytic (q:SpinAffineSheet B.S):
    ContMDiffAt Cp 𝓘(ℂ,ℂ × ℂ) ω B.xy (B.incl q):=by
  obtain ⟨b,hb⟩:=B.affine_chart_at q
  have cs:=contMDiffAt_of_mem_maximalAtlas (B.finiteChart_maximal b) ((finiteOnePointChart_coe_source _ _).mpr hb)
  have read:=b.inverse_hol _ (b.chart.map_source hb)
  have h:ContMDiffAt Cp 𝓘(ℂ,ℂ × ℂ) ω (fun p=>B.xy ((B.finiteChart b).symm ((B.finiteChart b) p))) (B.incl q):=by
    have f:ContMDiffAt Cp 𝓘(ℂ,ℂ × ℂ) ω (fun w=>B.xy ((B.finiteChart b).symm w)) ((B.finiteChart b) (B.incl q)):=
      read.contDiffAt.contMDiffAt
    exact f.comp (B.incl q) cs
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(B.finiteChart b).open_source.mem_nhds ((finiteOnePointChart_coe_source _ _).mpr hb)] with p hp
  exact congrArg B.xy ((B.finiteChart b).left_inv hp).symm

/-- A pair-valued analytic parameter satisfying the curve equation in a
neighborhood is a genuine analytic map into the compact model. -/
theorem physical_parameter_analytic {f:ℂ→B.Curve} {x:ℂ} {z : ℂ → ℂ × ℂ}
    (hol:AnalyticAt ℂ z x) (q:SpinAffineSheet B.S) (atx:f x=B.incl q)
    (actual:∀ᶠ t in 𝓝 x,∃ p:SpinAffineSheet B.S,f t=B.incl p ∧ p.val=z t):
    ContMDiffAt Cp Cp ω f x:=by
  obtain ⟨b,hb⟩:=B.affine_chart_at q
  have core:q.val=z x:=by
    obtain ⟨p,h,v⟩:=actual.self_of_nhds
    rw [atx] at h
    have eq:q=p:=OnePoint.coe_injective h
    exact eq ▸ v
  have opens:IsOpen (Subtype.val '' b.chart.source ∪ (spinBranchAffineCurve B.S)ᶜ):=by
    obtain ⟨U,op,e⟩:=isOpen_induced_iff.mp b.chart.open_source
    have identify:Subtype.val '' b.chart.source ∪ (spinBranchAffineCurve B.S)ᶜ=U∪(spinBranchAffineCurve B.S)ᶜ:=by
      ext w;constructor
      · rintro (⟨p,h,rfl⟩|out)
        · exact Or.inl (show p∈Subtype.val ⁻¹' U from e.symm ▸ h)
        · exact Or.inr out
      · rintro (inside|out)
        · by_cases ok:w∈spinBranchAffineCurve B.S
          · exact Or.inl ⟨⟨w,ok⟩,show (⟨w,ok⟩:SpinAffineSheet B.S)∈b.chart.source from e ▸ (show (⟨w,ok⟩:SpinAffineSheet B.S)∈Subtype.val ⁻¹' U from inside),rfl⟩
          · exact Or.inr ok
        · exact Or.inr out
    exact identify ▸ op.union (spinAffineSheet_closed B.S).isOpen_compl
  have zx:z x∈Subtype.val '' b.chart.source ∪ (spinBranchAffineCurve B.S)ᶜ:=Or.inl ⟨q,hb,core⟩
  have localP:∀ᶠ t in 𝓝 x,∃ p∈b.chart.source,f t=B.incl p ∧ p.val=z t:=by
    filter_upwards [actual,hol.continuousAt (opens.mem_nhds zx)] with w lift inside
    obtain ⟨p,fp,pv⟩:=lift
    have mem:p.val∈Subtype.val '' b.chart.source:=by
      rcases (show z w∈Subtype.val '' b.chart.source ∪ (spinBranchAffineCurve B.S)ᶜ from inside) with yes|no
      · exact pv ▸ yes
      · exact False.elim (no (pv ▸ p.property))
    obtain ⟨p',pm,eq⟩:=mem
    exact ⟨p,(Subtype.ext eq : p'=p) ▸ pm,fp,pv⟩
  have realRead:AnalyticAt ℂ (b.read ∘ z) x:=by
    have read:=b.read_hol q hb
    rw [core] at read
    exact read.comp hol
  have val:b.read (z x)=b.chart q:=core ▸ (b.reads q hb).symm
  have sm:ContMDiffAt Cp Cp ω ((B.finiteChart b).symm ∘ b.read ∘ z) x:=by
    have ht:b.read (z x)∈(B.finiteChart b).target:=val ▸ b.chart.map_source hb
    exact (contMDiffAt_symm_of_mem_maximalAtlas (B.finiteChart_maximal b) ht).comp x realRead.contDiffAt.contMDiffAt
  apply sm.congr_of_eventuallyEq
  filter_upwards [localP] with w hw
  obtain ⟨p,hp,fp,pv⟩:=hw
  change f w=(B.finiteChart b).symm (b.read (z w))
  rw [fp,←pv,←b.reads p hp]
  exact congrArg B.incl (b.chart.left_inv hp).symm

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.physical_parameter_analytic
