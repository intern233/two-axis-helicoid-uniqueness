import TwoAxisHelicoid.PaperTransverseLeafProjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped RealInnerProductSpace Topology

/-- The physical projection is locally injective at a leaf point whenever
the scale-invariant tilt bound there is strictly transverse. -/
theorem BlowdownRegularAtlas.leaf_projection_injective_neighborhood_of_tilt
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x:E3}(reg:x∈L\S)(m:E3)(P:E3→L[ℝ]ℂ)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    {K:ℝ}(q:IntrinsicBlowdownLeaf A x)(low:K*inner ℝ q.position m < ‖q.position‖)
    (slope:∀u∈A.tangentPlane q.position,‖q.position‖*|inner ℝ (coordinateToEuclidean u) m|≤
        (K*inner ℝ q.position m)*‖coordinateToEuclidean u‖):
    letI:=A.intrinsicLeafTopology reg
    ∃V∈𝓝 q,InjOn (fun b:IntrinsicBlowdownLeaf A x=>P b.position) V:=by
  let _:=A.intrinsicLeafTopology reg
  have loc:=A.intrinsic_transverse_projection_locally_homeomorphic reg P {q} (by
    intro b hb u hu e
    have eq:b=q:=hb
    subst b
    have bd:=split (coordinateToEuclidean u)
    rw [e,norm_zero,zero_add] at bd
    by_contra bad
    have nz:coordinateToEuclidean u≠0:=fun eq=>bad (by
      have h:=congrArg surfaceCartesianEquiv eq
      simpa only [surfaceCartesian_toEuclidean,map_zero] using h)
    have lt:=mul_lt_mul_of_pos_right low (norm_pos_iff.mpr nz)
    have lo:=mul_le_mul_of_nonneg_left bd (norm_nonneg q.position)
    linarith [slope u hu])
  obtain ⟨e,h,eEq⟩:=loc q (mem_singleton q)
  exact ⟨e.source,e.open_source.mem_nhds h,eEq ▸ e.injOn⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.leaf_projection_injective_neighborhood_of_tilt
