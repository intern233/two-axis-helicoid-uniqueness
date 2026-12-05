import TwoAxisHelicoid.PaperRawDoubleLeafFillsAffinePlane
import TwoAxisHelicoid.PaperFilledAffinePlaneCommonHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- All double leaves of a genuine arbitrary singular blowdown are parallel
affine planes with exactly the raw singular set removed. Every nonzero
singularity on each plane is actually removable for that leaf. -/
theorem raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set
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
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  ∀ (x:E3) (_xr:x∈L \ S) (p:IntrinsicBlowdownLeaf A x),
    HasDoubleNormalSheets s N a l S L p.position →
    ∃ n:E3, ‖n‖=1 ∧ ∀ (y:E3) (_yr:y∈L \ S) (q:IntrinsicBlowdownLeaf A y),
      HasDoubleNormalSheets s N a l S L q.position →
      let H := {z:E3 | inner ℝ n z=inner ℝ n y}
      A.leaf y=H \ S ∧ closure (A.leaf y)=H ∧
      ∀ z∈H, z≠0 → ∃ t:RemovableLeafPoint (A.leaf y) S,t.position=z := by
  intro x xr p dbl
  have data (y : E3) (yr : y∈L \ S) (q : IntrinsicBlowdownLeaf A y)
      (dq : HasDoubleNormalSheets s N a l S L q.position) :
      ∃ P : FilledLeafAffinePlane A y, A.leaf y = {z:E3 | inner ℝ P.normal z=inner ℝ P.normal y} \ S := by
    obtain ⟨m,unit,flat,cover⟩ := raw_every_double_leaf_fills_its_affine_plane_at_regular_or_nonzero_points
      hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside y yr q dq
    let P : FilledLeafAffinePlane A y := ⟨m,unit,flat,fun z nz => cover z (Or.inl nz)⟩
    exact ⟨P,P.regular_leaf_eq yr (fun z ns => cover z (Or.inr ns))⟩
  obtain ⟨P,_⟩ := data x xr p dbl
  refine ⟨P.normal,P.unit,?_⟩
  intro y yr q dq
  obtain ⟨Q,regularQ⟩ := data y yr q dq
  have eq : {z:E3 | inner ℝ Q.normal z=inner ℝ Q.normal y} =
      {z:E3 | inner ℝ P.normal z=inner ℝ P.normal y} :=
    Set.ext (fun z => Q.same_height_iff P yr xr z y)
  exact ⟨regularQ.trans (congrArg (fun H : Set E3 => H \ S) eq),
    (Q.closure_eq yr).trans eq,fun z hz nz => Q.covers z nz ((P.same_height_iff Q xr yr z y).mp hz)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set
