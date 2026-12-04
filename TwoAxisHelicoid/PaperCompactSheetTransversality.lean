import TwoAxisHelicoid.PaperRawParameterTransversality
import TwoAxisHelicoid.PaperCompactSeedWindows

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Metric Topology
open scoped Topology

/-- Compactness chooses one thickness for all points of a compact parameter
window and one eventual set of original indices for all intersections. -/
theorem uniform_compact_sheet_threshold {Z J:Type*} [TopologicalSpace Z] {l:Filter J}
    {K:Set Z} (comp:IsCompact K) (P:J→Z→ℝ→Prop)
    (near:∀ x∈K,∃ U∈𝓝 x,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ y∈U,∀ t:ℝ,|t|<d → P j y t):
    ∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ y∈K,∀ t:ℝ,|t|<d → P j y t := by
  classical
  have step (x:K) : ∃ U:Set Z,IsOpen U ∧ x.1∈U ∧ ∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ y∈U,∀ t:ℝ,|t|<d → P j y t := by
    obtain ⟨U,nu,d,dp,ev⟩:=near x x.2
    obtain ⟨W,sub,op,inside⟩:=_root_.mem_nhds_iff.mp nu
    exact ⟨W,op,inside,d,dp,ev.mono fun j hj y hy=>hj y (sub hy)⟩
  choose U op inside d positive facts using step
  obtain ⟨F,covers⟩:=comp.elim_finite_subcover U op (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,inside _⟩)
  have minD : ∀ᶠ e in 𝓝[>] (0:ℝ),∀ z:F,e<d z.1 :=
    Filter.eventually_all.mpr fun z=>nhdsWithin_le_nhds (Iio_mem_nhds (positive _))
  have posE : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e:=self_mem_nhdsWithin
  obtain ⟨e,ep,small⟩:=(posE.and minD).exists
  refine ⟨e,ep,?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun z:F=>facts z.1)] with j hj
  intro y hy t ht
  obtain ⟨z,zf,zu⟩:=mem_iUnion₂.mp (covers hy)
  exact hj ⟨z,zf⟩ y zu t (ht.trans (small ⟨z,zf⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_compact_sheet_threshold
