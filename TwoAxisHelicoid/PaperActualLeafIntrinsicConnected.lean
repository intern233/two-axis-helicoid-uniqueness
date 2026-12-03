import TwoAxisHelicoid.PaperActualLeafOpenCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- Connectivity in the leaf's own topology follows by lifting each
direct plaque step, even if the leaf recurs in the ambient space. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_pathConnected :
    letI := A.intrinsicLeafTopology regular
    PathConnectedSpace (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  have steps {u v:E3} (h:A.leafRel u v) :
      ∀ (hu:u∈A.leaf x) (hv:v∈A.leaf x),
      Joined (⟨u,hu⟩:IntrinsicBlowdownLeaf A x) ⟨v,hv⟩ := by
    induction h with
    | rel u v step =>
      intro hu hv
      obtain ⟨ur,_,r,rp,rs,regularDisk,w,hw,atw⟩ := step
      let P := A.patches u ur
      have onDisk (t:ℂ) (ht:t∈ball 0 r) : coordinateToEuclidean (P.position t)∈A.leaf x :=
        Relation.EqvGen.trans x u _ hu (Relation.EqvGen.rel _ _
          ⟨ur,regularDisk t ht,r,rp,rs,regularDisk,t,ht,rfl⟩)
      let E := A.intrinsicPatchMap P (ball 0 r) onDisk
      let z₀ : ball (0:ℂ) r := ⟨0,mem_ball_self rp⟩
      let z₁ : ball (0:ℂ) r := ⟨w,hw⟩
      have cu : Continuous E := A.intrinsicLeaf_patch_continuous regular P isOpen_ball
        (ball_subset_ball rs) onDisk
      let _ := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_ball (x:=(0:ℂ)) rp)
      have joined := (PathConnectedSpace.joined z₀ z₁).map cu
      have start : E z₀=(⟨u,hu⟩:IntrinsicBlowdownLeaf A x) := IntrinsicBlowdownLeaf.ext P.center
      have finish : E z₁=(⟨v,hv⟩:IntrinsicBlowdownLeaf A x) := IntrinsicBlowdownLeaf.ext atw
      rwa [start,finish] at joined
    | refl u => exact fun hu _=>Joined.refl (⟨u,hu⟩:IntrinsicBlowdownLeaf A x)
    | symm u v _ ih => exact fun hv hu=>(ih hu hv).symm
    | trans u v w huv _ left right =>
      intro hu hw
      have hv := Relation.EqvGen.trans x u v hu huv
      exact (left hu hv).trans (right hv hw)
  refine ⟨⟨⟨x,A.mem_leaf_self x⟩⟩,?_⟩
  intro p q
  exact steps (Relation.EqvGen.trans p.position x q.position
    (Relation.EqvGen.symm _ _ p.mem_leaf) q.mem_leaf) p.mem_leaf q.mem_leaf

end TwoAxisHelicoid.Paper
