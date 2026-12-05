import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology
/-- Pointwise control of all converging choices of material samples
gives simultaneous control over every original sample in a fixed
compact physical set, for the very same blowdown filter. -/
theorem compact_material_test_of_all_converging_samples
    {Y X:Type*}[MetricSpace X]{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (Z:ℕ→Y→X)(H:ℕ→Y→Prop){K:Set X}(compact:IsCompact K)
    (test:∀x∈K,∀q:ℕ→Y,Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 x)→∀ᶠ i in (l:Filter ℕ),H i (q i)):
    ∀ᶠ i in (l:Filter ℕ),∀q:Y,Z i q∈K→H i q:=by
  obtain ⟨U,_,sub,all⟩:=compact_eventual_physical_neighborhood compact
    (fun i x=>∀q:Y,Z i q=x → H i q) (by
      intro x hx
      obtain ⟨r,rp,hold⟩:=uniform_physical_neighborhood_of_all_selected_points finer Z H (test x hx)
      refine ⟨r,rp,?_⟩
      filter_upwards [hold] with i ok
      intro y hy q eq
      exact ok q (eq.symm ▸ hy))
  exact all.mono fun i h q fit=>h (Z i q) (sub fit) q rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_material_test_of_all_converging_samples
