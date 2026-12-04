import TwoAxisHelicoid.PaperFilledLeafCountability
import TwoAxisHelicoid.PaperSpinFiniteDeletedDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold

/-- Removing the physical origin from a connected regular blowdown leaf
leaves its spatial image connected, including when the origin is on it. -/
theorem BlowdownRegularAtlas.leaf_away_from_origin_preconnected
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (xr : x ∈ L \ S) :
    IsPreconnected (A.leaf x \ {0}) := by
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_hausdorff xr
  let _ := A.intrinsicLeaf_pathConnected xr
  let X := IntrinsicBlowdownLeaf.position (A := A) (x := x)
  have cont : Continuous X := A.intrinsicLeaf_position_continuous xr
  by_cases mem : (0:E3) ∈ A.leaf x
  · let p : IntrinsicBlowdownLeaf A x := ⟨0,mem⟩
    have source := spin_connected_domain_delete_point (univ : Set (IntrinsicBlowdownLeaf A x))
      isOpen_univ isPreconnected_univ p
    have img : X '' (univ \ {p}) = A.leaf x \ {0} := by
      ext z
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.mem_leaf,fun eq => hq.2 (IntrinsicBlowdownLeaf.ext eq)⟩
      · rintro ⟨hz,nz⟩
        let q : IntrinsicBlowdownLeaf A x := ⟨z,hz⟩
        exact ⟨q,⟨mem_univ q,fun eq => nz (congrArg X eq)⟩,rfl⟩
    exact img ▸ source.image X cont.continuousOn
  · have img : range X = A.leaf x \ {0} := by
      ext z
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨q.mem_leaf,fun eq => mem (eq ▸ q.mem_leaf)⟩
      · rintro ⟨hz,_⟩
        exact ⟨⟨z,hz⟩,rfl⟩
    exact img ▸ isPreconnected_range cont
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.leaf_away_from_origin_preconnected

