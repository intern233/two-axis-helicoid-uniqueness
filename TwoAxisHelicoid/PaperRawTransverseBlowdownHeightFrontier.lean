import TwoAxisHelicoid.PaperRawGenericHeightCompactFrontier
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
import TwoAxisHelicoid.PaperActualRegularPatchCrossingHeightInterval
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- The linear height for a blowdown in a fixed Euclidean frame. -/
def blowdownFrameLinearHeight (F:HelicoidSpatialFrame):E3→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj 2).comp (F.linear.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)

/-- A true transverse height slice of ANY two-axis blowdown must reach the
frontier of EVERY compact spatial neighborhood avoiding the origin. No
sheet multiplicity, curvature bound, flux convergence, or assumed axis
of a limiting foliation is used. -/
theorem raw_transverse_blowdown_height_meets_all_off_origin_compact_frontiers
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (positive:∀ j,0<a j)
    (shrinks:Tendsto a atTop (𝓝 0)) {L:Set E3} (closedL:IsClosed L)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (Q:ActualRegularLimitPatch s a l L x) (F:HelicoidSpatialFrame)
    (crossing:fderiv ℝ (blowdownFrameLinearHeight F ∘ coordinateToEuclidean ∘ Q.position) 0≠0)
    {V:Set E3} (compact:IsCompact V) (vx:V∈𝓝 x) (away:(0:E3)∉V) :
    ∃ y∈frontier V,y∈L ∧ blowdownFrameLinearHeight F y=blowdownFrameLinearHeight F x := by
  let H:=blowdownFrameLinearHeight F
  let X (j:ℕ)(q:s.carrier):=a j • coordinateToEuclidean (s.position q)
  let G:HelicoidSpatialFrame:=⟨F.linear,F.orthogonal,0⟩
  have identity (j:ℕ) (q:s.carrier):H (X j q)=a j*(G.homeo (s.position q) 2):=by
    change (F.linear (surfaceCartesianEquiv (a j • coordinateToEuclidean (s.position q)))) 2=a j*((0+F.linear (s.position q)) 2)
    simp only [map_smul,surfaceCartesian_toEuclidean,zero_add,Pi.smul_apply,smul_eq_mul]
  by_contra! missing
  obtain ⟨δ,δp,gap⟩:=raw_compact_frontier_without_level_has_uniform_original_gap X closedL
    (compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq compact.isClosed.closure_eq))
    (fun y hy=>by obtain ⟨U,uy,es⟩:=outside y hy;exact ⟨U,uy,finer es⟩) H H.continuous missing
  obtain ⟨ε,ep,roots⟩:=raw_regular_patch_fills_uniform_height_interval Q H crossing vx
  obtain ⟨C,cc,allFrames⟩:=raw_generic_heights_cross_compact_region_frontiers s
  obtain ⟨B,count,generic⟩:=allFrames G
  have core:=raw_compact_region_away_origin_avoids_original_core (shrinks.mono_left finer) compact away cc
  obtain ⟨j,noBoundary,root,noCore⟩:=(gap.and (roots.and core)).exists
  let I:=ball (H x) (min δ ε)
  have nonempty:I.Nonempty:=⟨H x,mem_ball_self (lt_min δp ep)⟩
  obtain ⟨t,allowed,near⟩:=((count.image (fun z=>a j*z)).dense_compl ℝ).exists_mem_open isOpen_ball nonempty
  have gt:t∉(fun z=>a j*z) '' B:=allowed
  have dist : dist t (H x) < min δ ε :=mem_ball.mp near
  have range: t∈ball (H x) ε:=mem_ball.mpr (dist.trans_le (min_le_right _ _))
  obtain ⟨p,pv,pheight⟩:=root t range
  let c:=t/(a j)
  have ct:a j*c=t:=by dsimp [c];field_simp [(positive j).ne']
  have cg:c∉B:=fun bad=>gt ⟨c,bad,ct⟩
  have ph:G.homeo (s.position p) 2=c:=by
    apply mul_left_cancel₀ (positive j).ne'
    rw [ct,←identity]
    exact pheight
  obtain ⟨q,qh,qv⟩:=generic (a j) (positive j) V compact noCore c cg p ph pv
  have blocked:=noBoundary q qv
  rw [identity,qh,ct] at blocked
  exact (not_lt_of_ge (dist.trans_le (min_le_left _ _)).le) blocked
end
end TwoAxisHelicoid.Paper
