import TwoAxisHelicoid.PaperSpinMorseCoordinateDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

theorem spin_extend_coordinate_bump (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {r:ℝ} (target:closedBall (0:ℂ) r⊆c.target)
    (B:ℂ→ℝ) (sm:ContDiff ℝ ∞ B) (off:∀ z, r≤‖z‖ → B z=0) :
    ∃ w:Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ w ∧ (∀x∈c.source,w x=B (c x)) ∧
      (∀x∉c.source,w =ᶠ[𝓝 x] 0) := by
  classical
  let w (x:Y):=if x∈c.source then B (c x) else 0
  let L:=c.symm '' closedBall (0:ℂ) r
  have lc:IsCompact L := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono target)
  have ls:L⊆c.source := by rintro _ ⟨z,zb,rfl⟩;exact c.map_target (target zb)
  have exterior {x:Y} (xl:x∉L):w x=0 := by
    by_cases xs:x∈c.source
    · have large:r≤‖c x‖ := by
        by_contra! h
        apply xl
        exact ⟨c x,by simpa only [mem_closedBall,dist_zero_right] using h.le,c.left_inv xs⟩
      simpa [w,xs] using off (c x) large
    · simp [w,xs]
  have near (x:Y) (xs:x∉c.source):w =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (lc.isClosed.isOpen_compl.mem_nhds (fun m=>xs (ls m))) (fun _ hm=>exterior hm)
  refine ⟨w,?_,fun x xs=>by simp [w,xs],near⟩
  intro x
  by_cases xs:x∈c.source
  · have sc:ContMDiffAt Rplane Rplane ∞ c x := (c.contMDiffOn_toFun x xs).contMDiffAt (c.open_source.mem_nhds xs)
    have eq:w =ᶠ[𝓝 x] B ∘ c := Filter.Eventually.mono (c.open_source.mem_nhds xs) (fun y ys=>by change y∈c.source at ys;simp [w,ys])
    exact (sm.contMDiff.contMDiffAt.comp x sc).congr_of_eventuallyEq eq
  · exact contMDiffAt_const.congr_of_eventuallyEq (near x xs)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_extend_coordinate_bump
