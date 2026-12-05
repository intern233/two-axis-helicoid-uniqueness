import TwoAxisHelicoid.PaperGenuineCenteredLimitDisksWhoseCompactRimsAvoidOnePreconnectedPieceOfAnotherDiskCoverThatEntirePieceOnceTheyMeetItsInterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- A compact piece of any compatible true disk has no values accumulating
at an interior point outside the prescribed local patch of the other disk. -/
theorem CenteredOriginalLimitDisk.a_compact_piece_of_any_true_disk_is_near_another_disks_interior_mark_only_inside_any_specified_patch_of_that_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    (G Q:CenteredOriginalLimitDisk s q b l){u:ℂ}(iu:u∈ball (0:ℂ) Q.radius)
    {K:Set ℂ}(compact:IsCompact K)(sub:K⊆ball (0:ℂ) G.radius){U:Set ℂ}(near:U∈𝓝 u):
    let X:=coordinateToEuclidean ∘ G.position
    let F:=coordinateToEuclidean ∘ Q.position
    ∃r>0,∀z∈K,dist (X z) (F u)<r → X z∈F '' U := by
  intro X F
  let A:=X ⁻¹' (F '' U)
  have good(z:ℂ)(mem:z∈K)(eq:X z=F u):z∈interior A:=by
    apply mem_interior_iff_mem_nhds.mpr
    have meet:=G.equal_spatial_germs bp Q (sub mem) iu (surfaceCartesianEquiv.symm.injective eq)
    have e:Filter.map X (𝓝 z)=Filter.map F (𝓝 u):=by
      dsimp only [X,F];rw [←Filter.map_map,←Filter.map_map,meet]
    change F '' U∈Filter.map X (𝓝 z)
    rw [e]
    change F ⁻¹' (F '' U)∈𝓝 u
    exact Filter.mem_of_superset near (fun v hv=>⟨v,hv,rfl⟩)
  let bad:=K\interior A
  have ck:IsCompact bad:=compact.diff isOpen_interior
  have co:IsClosed (X '' bad):=(ck.image_of_continuousOn (fun z hz=>(coordinateToEuclidean.continuous.continuousAt.comp (G.analytic z (sub hz.1)).continuousAt).continuousWithinAt)).isClosed
  have off:F u∉X '' bad:=by rintro ⟨z,hz,eq⟩;exact hz.2 (good _ hz.1 eq)
  obtain ⟨r,rp,avoid⟩:=Metric.mem_nhds_iff.mp (co.isOpen_compl.mem_nhds off)
  refine ⟨r,rp,?_⟩
  intro z hz close
  have clear:=avoid (mem_ball.mpr close)
  by_contra ne
  exact clear ⟨z,⟨hz,fun incl=>ne (show z∈A from interior_subset incl)⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.a_compact_piece_of_any_true_disk_is_near_another_disks_interior_mark_only_inside_any_specified_patch_of_that_disk
