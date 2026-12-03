import TwoAxisHelicoid.PaperActualLeafOpenCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

theorem BlowdownRegularAtlas.intrinsicLeaf_hausdorff :
    letI := A.intrinsicLeafTopology regular
    T2Space (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  exact T2Space.of_injective_continuous (fun _ _ h=>IntrinsicBlowdownLeaf.ext h)
    (A.intrinsicLeaf_position_continuous regular)

/-- On a genuine leaf chart the spatial map in the new coordinates is
the original regular harmonic conformal parameter, centered at zero. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_chart_at (q:IntrinsicBlowdownLeaf A x) :
    letI := A.intrinsicLeafTopology regular
    ∃ e:OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ,∃ r:ℝ,0<r ∧
      r≤1/4096 ∧ q∈e.source ∧ e q=0 ∧ e.target=ball 0 r ∧
      ∀ w∈ball (0:ℂ) r,(e.symm w).position=coordinateToEuclidean
        ((A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)).position w) := by
  let _ := A.intrinsicLeafTopology regular
  let P := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  obtain ⟨r,rp,rs,one,onLeaf⟩ := A.leaf_contains_patch_nbhd regular q.mem_leaf P
  let U := ball (0:ℂ) r
  let z₀ : U := ⟨0,mem_ball_self rp⟩
  let _ : Nonempty U := ⟨z₀⟩
  let f := A.intrinsicPatchMap P U (fun w hw=>(onLeaf w hw).1)
  have emb : IsOpenEmbedding f := A.intrinsicLeaf_openEmbedding_patch regular P
    isOpen_ball (ball_subset_ball rs) one _
  let E := emb.toOpenPartialHomeomorph f
  let D := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:U→ℂ)
  have eq : f z₀=q := IntrinsicBlowdownLeaf.ext P.center
  refine ⟨E.symm.trans D,r,rp,rs,?_,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · change q∈E.target
      rw [← eq]
      exact E.map_source (Set.mem_univ z₀)
    · exact Set.mem_univ _
  · change (E.symm q:ℂ)=0
    rw [← eq,emb.toOpenPartialHomeomorph_left_inv]
  · ext w
    change w∈D.target ∧ D.symm w∈E.source ↔ w∈U
    simp [D,E]
  · intro w hw
    change (f (D.symm w)).position=_
    have back : (D.symm w:ℂ)=w := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv
      (Subtype.val:U→ℂ) ⟨⟨w,hw⟩,rfl⟩
    change coordinateToEuclidean (P.position (D.symm w))=_
    rw [back]

/-- The atlas consists of the preferred genuine regular parameter at each
point, expressed in the intrinsic topology of the actual blowdown leaf. -/
@[instance_reducible] def BlowdownRegularAtlas.intrinsicLeafChartedSpace :
    letI := A.intrinsicLeafTopology regular
    ChartedSpace ℂ (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let e := fun q=>Classical.choose (A.intrinsicLeaf_chart_at regular q)
  refine ⟨range e,e,?_,fun q=>mem_range_self q⟩
  intro q
  obtain ⟨r,_,_,hq,_,_,_⟩ := Classical.choose_spec (A.intrinsicLeaf_chart_at regular q)
  exact hq

end TwoAxisHelicoid.Paper
