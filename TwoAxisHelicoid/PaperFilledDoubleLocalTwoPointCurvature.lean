import TwoAxisHelicoid.PaperFilledLocalPieceTwoSingularPoints
import TwoAxisHelicoid.PaperMetricBallInSpatialComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On any given connected component of the inverse image of a sufficiently
small spatial ball, the physical curvature of a filled double leaf obeys
the universal stable estimate up to the boundary of the ball or at most
two exceptional physical points. The ambient singular locus need not be
discrete and need not be closed outside the ball for this estimate. -/
theorem raw_filled_double_piece_curvature_except_at_two_points
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
      HasDoubleNormalSheets s N a l S L p.position →
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).2.1
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let X:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∃ v w:E3,∀ q∈connectedComponentIn (X ⁻¹' ball o ρ) c,
        ∀ R:ℝ,0<R → dist (X q) o+R<ρ → R<dist (X q) v → R<dist (X q) w →
        R*surfaceCurvatureScale (@RemovableLeafPoint.cartesian (A.leaf x) S) q≤12*universalStableCurvatureConstant := by
  obtain ⟨ρ,pr,cover⟩:=raw_filled_connected_piece_has_at_most_two_local_singular_limits s a shrinks finer A blowup regular hits outside so oz
  refine ⟨ρ,pr,?_⟩
  intro x reg p dbl
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).2.1
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  try dsimp only
  intro c
  let K:=connectedComponentIn (X ⁻¹' ball o ρ) c
  have inside:X '' K⊆ball o ρ:=by
    rintro _ ⟨v,hv,rfl⟩
    exact connectedComponentIn_subset (X ⁻¹' ball o ρ) c hv
  obtain ⟨v,w,bound⟩:=cover x reg K isPreconnected_connectedComponentIn inside
  have lip(q t):dist (X q) (X t)≤dist q t:=by simpa only [NNReal.coe_one,one_mul] using
    (A.filled_leaf_position_nonexpanding finer regular reg).dist_le_mul q t
  have pc(q:RemovableLeafPoint (A.leaf x) S) (r:ℝ) (rp:0<r):IsPreconnected (ball q r):=by
    have hp:IsPathConnected (ball q r):=⟨q,mem_ball_self rp,fun t h=>(intrinsicSurfaceMetric_short_paths g) q t r h⟩
    exact hp.isConnected.isPreconnected
  refine ⟨v,w,?_⟩
  intro q qk R rp room dv dw
  by_contra! violates
  obtain ⟨z,zs,u,close,_,cv,_⟩:=A.filled_double_leaf_reaches_nonconvergent_intrinsic_end hN_cont hN_unit hN_perp finer
    regular hits outside reg p dbl q R rp violates
  have allIn:=intrinsic_closed_ball_in_spatial_component X pc lip o ρ c q qk rp room
  have zcl:z∈closure (X '' K):=isClosed_closure.mem_of_tendsto cv
    (Eventually.of_forall (fun n=>subset_closure ⟨u n,allIn (close n),rfl⟩))
  have ce:Tendsto (fun n=>dist (X (u n)) (X q)) atTop (𝓝 (dist z (X q))):=cv.dist tendsto_const_nhds
  have distBd:dist z (X q)≤R:=le_of_tendsto ce (Eventually.of_forall (fun n=>(lip _ _).trans (close n)))
  have nz:z∈ball o ρ:=by change dist z o<ρ;linarith only [dist_triangle z (X q) o,distBd,room]
  rcases bound ⟨⟨zcl,zs⟩,nz⟩ with hv|hw
  · exact dv.not_ge (by rwa [dist_comm,←hv])
  · have eq:z=w:=hw
    exact dw.not_ge (by rwa [dist_comm,←eq])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_double_piece_curvature_except_at_two_points
