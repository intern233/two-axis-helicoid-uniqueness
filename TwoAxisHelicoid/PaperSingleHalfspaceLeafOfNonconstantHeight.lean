import TwoAxisHelicoid.PaperPuncturedProperHalfspaceLeaf
import TwoAxisHelicoid.PaperPlanarLeafTangent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A single leaf of nonconstant supporting height in a punctured halfspace
has a nonzero spatial boundary point, for arbitrary raw singular sets. -/
theorem BlowdownRegularAtlas.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∈L \ S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (n:E3) (un:‖n‖=1) (away:0∉A.leaf x) (side:∀ y∈A.leaf x,0≤⟪y,n⟫)
    (vary : ∃ z∈A.leaf x, inner ℝ z n ≠ inner ℝ x n) :
    ∃ y:E3,y∈closure (A.leaf x) ∧ y≠0 ∧ y∉A.leaf x:=by
  by_contra! no
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have image:range X = A.leaf x:=by
    ext v
    exact ⟨fun ⟨p,eq⟩=>eq ▸ p.mem_leaf,fun hv=>⟨⟨v,hv⟩,rfl⟩⟩
  have emb:=A.single_leaf_position_isEmbedding finer reg regular hits N nc unit orth single
  have cls:∀ z∈closure (range X),z≠0→z∈range X:=by simpa only [image] using no
  obtain ⟨d,hd⟩:=A.punctured_proper_halfspace_leaf_has_constant_height reg n un away side
    (compact_radial_shell_of_punctured_closed_embedding emb cls)
  obtain ⟨z,zh,neq⟩ := vary
  exact neq ((hd z zh).trans (hd x (A.mem_leaf_self x)).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary
