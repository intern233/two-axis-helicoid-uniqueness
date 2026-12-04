import TwoAxisHelicoid.PaperSpinPartialMapFromGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Y:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_equal_chart_germs_inverse (c d:PartialDiffeomorph Rp Rp X Y ∞) {x:X}
    (cx:x∈c.source) (dx:x∈d.source) (eq:(c:X→Y)=ᶠ[𝓝 x] d):(c.symm:Y→X)=ᶠ[𝓝 (c x)] d.symm:=by
  have inside:c x∈c.target:=c.map_source cx
  have ct:Tendsto c.symm (𝓝 (c x)) (𝓝 x):=by
    have u:Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))):=(c.symm.toOpenPartialHomeomorph.continuousAt inside).tendsto
    simpa only [show c.symm (c x)=x from c.left_inv cx] using u
  filter_upwards [ct eq,ct (d.open_source.mem_nhds dx),c.open_target.mem_nhds inside] with y agree ds cs
  change c (c.symm y)=d (c.symm y) at agree
  have back:d (c.symm y)=y:=agree.symm.trans (c.right_inv cs)
  exact (d.left_inv ds).symm.trans (congrArg d.symm back)

theorem spin_merge_physical_charts [T2Space X] [T2Space Y]
    (c d:PartialDiffeomorph Rp Rp X Y ∞) {A B:Set X} (ca:IsCompact A) (cb:IsCompact B)
    (sa:A⊆c.source) (sb:B⊆d.source) (matchGerms:∀x∈A∩B,(c:X→Y)=ᶠ[𝓝 x] d)
    (cross:∀x∈A,∀z∈B,c x=d z→x=z):
    ∃C:PartialDiffeomorph Rp Rp X Y ∞, A∪B⊆C.source ∧
      (∀x∈A,(C:X→Y)=ᶠ[𝓝 x] c) ∧ (∀x∈B,(C:X→Y)=ᶠ[𝓝 x] d) ∧
      (∀x∈A,(C.symm:Y→X)=ᶠ[𝓝 (c x)] c.symm) ∧ (∀x∈B,(C.symm:Y→X)=ᶠ[𝓝 (d x)] d.symm) ∧
      C '' (A∪B)=(c '' A)∪(d '' B):=by
  obtain ⟨f,ac,bd⟩:=spin_glue_compact_map_germs ca cb c d matchGerms
  have targetC:=ca.image_of_continuousOn (c.toOpenPartialHomeomorph.continuousOn.mono sa)
  have targetD:=cb.image_of_continuousOn (d.toOpenPartialHomeomorph.continuousOn.mono sb)
  have compatible:∀y∈(c '' A)∩(d '' B),(c.symm:Y→X)=ᶠ[𝓝 y] d.symm:=by
    rintro _ ⟨⟨x,hx,rfl⟩,⟨z,hz,e⟩⟩
    have same:x=z:=cross x hx z hz e.symm
    subst z
    exact spin_equal_chart_germs_inverse c d (sa hx) (sb hz) (matchGerms x ⟨hx,hz⟩)
  obtain ⟨g,ic,id'⟩:=spin_glue_compact_map_germs targetC targetD c.symm d.symm compatible
  let chart:=spinPartialMapFromGerms f g
  refine ⟨chart,?_,ac,bd,fun x h=>ic (c x) (mem_image_of_mem _ h),fun x h=>id' (d x) (mem_image_of_mem _ h),?_⟩
  · rintro x (hx|hx)
    · exact spinGermChart_contains f g c (sa hx) (ac x hx) (ic _ (mem_image_of_mem _ hx))
    · exact spinGermChart_contains f g d (sb hx) (bd x hx) (id' _ (mem_image_of_mem _ hx))
  · change f '' (A∪B)=_
    rw [image_union]
    exact congrArg₂ (·∪·) (Set.EqOn.image_eq fun x h=>(ac x h).self_of_nhds) (Set.EqOn.image_eq fun x h=>(bd x h).self_of_nhds)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_merge_physical_charts
