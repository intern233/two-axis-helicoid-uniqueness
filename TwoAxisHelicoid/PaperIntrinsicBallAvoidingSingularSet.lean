import TwoAxisHelicoid.PaperActualLeafCauchyEnds
import TwoAxisHelicoid.PaperLocalHopfRinowLengthBall
import TwoAxisHelicoid.PaperIntrinsicLengthBallThickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
  (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L \ S)

/-- The genuine regular leaf has a compact intrinsic closed R-ball wherever its physical closed R-ball avoids singular accumulation points of this same leaf, even if other parts of the same leaf accumulate at a singularity. -/
theorem BlowdownRegularAtlas.regular_leaf_compact_ball_away_from_accumulated_singularities
    (finer:(l:Filter ℕ)≤atTop)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (q:IntrinsicBlowdownLeaf A x) {R:ℝ} (rn:0≤R) (away:Disjoint (closedBall q.position R) (closure (A.leaf x) ∩ S)):
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    IsCompact {y|riemannianEDistOf (A.intrinsicLeafInducedMetric regular) q y≤ENNReal.ofReal R} := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _:=A.intrinsicLeaf_pathConnected regular
  let g:=A.intrinsicLeafInducedMetric regular
  let _:=intrinsicSurfaceMetric g
  rw [←intrinsicSurfaceMetric_closedBall g q rn]
  let _:LocallyCompactSpace (IntrinsicBlowdownLeaf A x):=ChartedSpace.locallyCompactSpace ℂ _
  apply local_compact_length_ball_of_complete_radii q rn (fun _ hr _ hd=>intrinsic_closed_ball_small_thickening g q hr hd)
  intro r _h0 hr
  apply completeSpace_coe_iff_isComplete.mp
  apply complete_of_cauchySeq_tendsto
  intro u c
  let v:=fun n:ℕ=>(u n).val
  have cv:CauchySeq v:=uniformContinuous_subtype_val.comp_cauchySeq c
  obtain ⟨z,_,t,alt⟩:=A.intrinsicLeaf_cauchy_ends_only_at_singularities regular finer bounded hits outside v cv
  have lip:=A.intrinsicLeaf_position_nonexpanding regular
  have zball:z∈closedBall q.position R:=isClosed_closedBall.mem_of_tendsto t (Eventually.of_forall fun n=>by
    have h:dist (v n).position q.position≤dist (v n) q:=by simpa using lip.dist_le_mul (v n) q
    exact (h.trans (u n).property).trans hr)
  rcases alt with bad|⟨y,ty⟩
  · have adherent:z∈closure (A.leaf x):=isClosed_closure.mem_of_tendsto t
      (Eventually.of_forall fun n=>subset_closure (v n).mem_leaf)
    exact (Set.disjoint_left.mp away zball ⟨adherent,bad⟩).elim
  · have inB:y∈closedBall q r:=isClosed_closedBall.mem_of_tendsto ty (Eventually.of_forall fun n=>(u n).property)
    exact ⟨⟨y,inB⟩,tendsto_subtype_rng.mpr ty⟩

/-- The genuine regular leaf has a compact intrinsic closed R-ball wherever its physical closed R-ball avoids the singular set, even if other parts of the same leaf accumulate at a singularity. -/
theorem BlowdownRegularAtlas.regular_leaf_compact_ball_away_from_singularities
    (finer:(l:Filter ℕ)≤atTop)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (q:IntrinsicBlowdownLeaf A x) {R:ℝ} (rn:0≤R) (away:Disjoint (closedBall q.position R) S):
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    IsCompact {y|riemannianEDistOf (A.intrinsicLeafInducedMetric regular) q y≤ENNReal.ofReal R} := by
  exact A.regular_leaf_compact_ball_away_from_accumulated_singularities regular finer bounded hits outside q rn
    (away.mono_right inter_subset_right)

end TwoAxisHelicoid.Paper
