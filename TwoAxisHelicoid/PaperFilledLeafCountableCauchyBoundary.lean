import TwoAxisHelicoid.PaperFiniteEndsOneSidedSingularCenters
import TwoAxisHelicoid.PaperSingularPlaqueHeightCone

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single countable set, determined by the spatial blowdown alone,
contains the images of every missing finite-distance end of every filled
regular leaf. Except for the origin these points have strict local
supporting cones in the original singular set. -/
theorem raw_filled_leaves_have_countable_spatial_cauchy_boundary
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
    let E:=insert (0:E3) (localStrictSupportPoints S)
    E.Countable ∧ ∀ (x:E3) (reg:x∈L \ S),
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → (¬∃ q,Tendsto u atTop (𝓝 q)) →
        ∃ o∈S∩E,Tendsto (fun n=>(u n).position) atTop (𝓝 o) := by
  obtain ⟨c,α,cp,ap,graphs⟩:=raw_singular_graphs_with_uniform_forbidden_balls s a shrinks finer A blowup regular hits outside
  refine ⟨(localStrictSupportPoints_countable S).insert _,?_⟩
  intro x reg
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let _:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
  intro u cu no
  obtain ⟨o,_,cv,alt⟩:=A.filled_leaf_cauchy_alternative finer regular reg hits outside u cu
  have so:=alt.resolve_right no
  refine ⟨o,⟨so,?_⟩,cv⟩
  by_cases zero:o=0
  · exact Or.inl zero
  right
  have op:=norm_pos_iff.mpr zero
  obtain ⟨R,Q,lo,_,voids⟩:=graphs o so zero
  have rp:0<R:=(mul_pos cp op).trans_le lo
  let d:= c*(‖o‖/2)
  have dp:0<d:=mul_pos cp (half_pos op)
  have cover:∀ᶠ b in 𝓝 o,b∈S → ∃ r:ℝ,d≤r ∧ Nonempty (RawSingularCenteredGraph A b r):=by
    filter_upwards [(continuous_norm.tendsto o).eventually (isOpen_Ioi.mem_nhds (half_lt_self op))] with b large
    intro bs
    have nb:0<‖b‖:=(half_pos op).trans large
    obtain ⟨r,P,lr,_,_⟩:=graphs b bs (norm_pos_iff.mp nb)
    refine ⟨r,?_,⟨P⟩⟩
    exact (mul_le_mul_of_nonneg_left large.le cp.le).trans lr
  obtain ⟨σ,sg,_,side⟩:=A.filled_missing_end_exposes_one_side_of_singular_set finer regular reg so rp Q dp cover u cu no cv
  obtain ⟨C,cp',distBd⟩:=Q.singular_height_controls_distance rp ap voids
  have h0:Q.heightGap o=0:=by simp [RawSingularCenteredGraph.heightGap,RawSingularCenteredGraph.localCoordinates,Q.basePoint_center,Q.zero_height]
  have diff:DifferentiableAt ℝ Q.heightGap o:=by
    have coord:DifferentiableAt ℝ Q.localCoordinates o:=Q.frame.symm.differentiableAt.comp o
      (surfaceCartesianEquiv.differentiableAt.comp o (differentiableAt_id.sub_const o))
    have base:DifferentiableAt ℝ Q.basePoint o:=(spatialGraphProjection 0 1).differentiableAt.comp o coord
    have hv:DifferentiableAt ℝ Q.height (Q.basePoint o):=Q.basePoint_center.symm ▸ (Q.graphData 0 (mem_ball_self rp)).1.differentiableAt (by simp)
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 2).differentiableAt.comp o coord).sub (hv.comp o base)
  apply localStrictSupportPoints_of_differentiable_height so (fun y=> -σ*Q.heightGap y) (by simp [h0]) (diff.const_mul (-σ)) cp'
  filter_upwards [side,distBd] with y hs bd
  intro ys
  have neg:=hs ys
  have eq:|Q.heightGap y|= -σ*Q.heightGap y:=by
    rcases sg with rfl|rfl
    · rw [one_mul] at neg
      simp [abs_of_nonpos neg]
    · simp only [neg_one_mul,neg_nonpos] at neg
      simp [abs_of_nonneg neg]
  rw [←eq]
  exact bd ys

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_leaves_have_countable_spatial_cauchy_boundary
