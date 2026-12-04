import TwoAxisHelicoid.PaperSpinParametrizedCircleGermExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_glue_compact_map_germs {X Z:Type*} [TopologicalSpace X] [T2Space X]
    {A B:Set X} (ca:IsCompact A) (cb:IsCompact B) (f g:X→Z)
    (compat:∀x∈A∩B,f=ᶠ[𝓝 x] g):
    ∃h:X→Z,(∀x∈A,h=ᶠ[𝓝 x] f) ∧ ∀x∈B,h=ᶠ[𝓝 x] g:=by
  classical
  have common:{x|f x=g x}∈𝓝ˢ (A∩B):=eventually_nhdsSet_iff_forall.mpr compat
  rw [ca.nhdsSet_inter_eq cb] at common
  obtain ⟨U,hU,V,hV,sub⟩:=Filter.mem_inf_iff.mp common
  obtain ⟨O,oo,ao,ou⟩:=mem_nhdsSet_iff_exists.mp hU
  obtain ⟨Q,qo,bq,qv⟩:=mem_nhdsSet_iff_exists.mp hV
  let h:=fun x=>if x∈O then f x else g x
  refine ⟨h,?_,?_⟩
  · intro x hx
    filter_upwards [oo.mem_nhds (ao hx)] with y hy
    exact ite_eq_left hy
  · intro x hx
    filter_upwards [qo.mem_nhds (bq hx)] with y hy
    by_cases c:y∈O
    · exact (ite_eq_left c).trans (show y∈{x|f x=g x} from sub ▸ ⟨ou c,qv hy⟩)
    · exact ite_eq_right c

theorem spin_eventually_inverse_open {X:Type*} [TopologicalSpace X] (f:X→X):IsOpen {x|f=ᶠ[𝓝 x] id}:=
  isOpen_iff_mem_nhds.mpr (fun x hx=>(show f=ᶠ[𝓝 x] id from hx).eventually_nhds)

theorem spin_eventually_smooth_open {X Y:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (f:X→Y):IsOpen {x|∀ᶠ z in 𝓝 x,ContMDiffAt Rp Rp ∞ f z}:=
  isOpen_iff_mem_nhds.mpr (fun x hx=>(show ∀ᶠ z in 𝓝 x,ContMDiffAt Rp Rp ∞ f z from hx).eventually_nhds)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_glue_compact_map_germs
