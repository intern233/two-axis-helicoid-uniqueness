import TwoAxisHelicoid.PaperMaterialTransitionOnOverlap
import TwoAxisHelicoid.PaperSmoothMaterialDiskPartition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped unitInterval

/-- Root paths and overlap paths for actual disks of a parameter domain. -/
structure MaterialDiskRoutes (ι : Type*) (o : ℂ) (Ω : Set ℂ) where
  center : ι→ℂ
  radius : ι→ℝ
  positive : ∀ i, 0<radius i
  closed_inside : ∀ i, closedBall (center i) (radius i) ⊆ Ω
  root : ∀ i, Path o (center i)
  root_inside : ∀ i t,root i t∈Ω

namespace MaterialDiskRoutes
variable {ι : Type*} {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω)

def disk (i : ι) := ball (G.center i) (G.radius i)

def Edge := {p : ι×ι // (G.disk p.1 ∩ G.disk p.2).Nonempty}

noncomputable instance [Fintype ι] : Fintype G.Edge := by classical exact Subtype.fintype _

def seam (e : G.Edge) : ℂ := e.property.choose

theorem seam_mem (e : G.Edge) : G.seam e∈G.disk e.val.1 ∩ G.disk e.val.2 :=
  e.property.choose_spec

theorem overlap_connected (e : G.Edge) : IsPathConnected (G.disk e.val.1 ∩ G.disk e.val.2) :=
  ((convex_ball _ _).inter (convex_ball _ _)).isPathConnected e.property

def localPath (i : ι) (z : ℂ) (hz : z∈G.disk i) : Path (G.center i) z :=
  ((convex_ball (G.center i) (G.radius i)).isPathConnected ⟨z,hz⟩ |>.joinedIn
    (G.center i) (mem_ball_self (G.positive i)) z hz).somePath

theorem localPath_mem (i : ι) (z : ℂ) (hz : z∈G.disk i) (t : unitInterval) :
    G.localPath i z hz t∈G.disk i := JoinedIn.somePath_mem _ _

def outbound (e : G.Edge) : Path o (G.seam e) :=
  (G.root e.val.1).trans (G.localPath e.val.1 (G.seam e) (G.seam_mem e).1)

def inbound (e : G.Edge) : Path o (G.seam e) :=
  (G.root e.val.2).trans (G.localPath e.val.2 (G.seam e) (G.seam_mem e).2)

def loop (e : G.Edge) : Path o o := (G.outbound e).trans (G.inbound e).symm

def compactRegion := ({o} : Set ℂ) ∪
    ⋃ i, (closedBall (G.center i) (G.radius i) ∪ range (G.root i))

theorem compact_region [Finite ι] : IsCompact G.compactRegion :=
  isCompact_singleton.union (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).union (isCompact_range (G.root i).continuous))

theorem disk_mem {i : ι} {z : ℂ} (h : z∈G.disk i) : z∈G.compactRegion :=
  Or.inr (mem_iUnion.mpr ⟨i,Or.inl (ball_subset_closedBall h)⟩)

theorem root_mem (i : ι) (t : unitInterval) : G.root i t∈G.compactRegion :=
  Or.inr (mem_iUnion.mpr ⟨i,Or.inr (mem_range_self t)⟩)

theorem region_inside (ho : o∈Ω) : G.compactRegion ⊆ Ω := by
  rintro z (hz|hz)
  · exact (mem_singleton_iff.mp hz).symm ▸ ho
  · obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    rcases hi with h|⟨t,rfl⟩
    · exact G.closed_inside i h
    · exact G.root_inside i t

theorem route_mem (i : ι) (z : ℂ) (hz : z∈G.disk i) (t : unitInterval) :
    ((G.root i).trans (G.localPath i z hz)) t∈G.compactRegion := by
  rw [Path.trans_apply]
  split
  · exact G.root_mem i _
  · exact G.disk_mem (G.localPath_mem i z hz _)

theorem loop_mem (e : G.Edge) (t : unitInterval) : G.loop e t∈G.compactRegion := by
  unfold loop
  rw [Path.trans_apply]
  split
  · exact G.route_mem _ _ _ _
  · rw [Path.symm_apply]
    exact G.route_mem _ _ _ _

end MaterialDiskRoutes
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialDiskRoutes.compact_region
#print axioms TwoAxisHelicoid.Paper.MaterialDiskRoutes.loop_mem
#print axioms TwoAxisHelicoid.Paper.MaterialDiskRoutes.overlap_connected
