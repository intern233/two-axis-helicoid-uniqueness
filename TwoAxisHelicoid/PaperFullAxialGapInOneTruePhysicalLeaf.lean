import TwoAxisHelicoid.PaperTrueAxialGapLeavesContainAnInvariantInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- One and the same real leaf contains the whole material axial
interval between singular heights, including unbounded intervals. -/
theorem raw_full_connected_axis_gap_is_contained_in_one_leaf
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S):
    ∀q∈connectedComponentIn {c:ℝ|c • m∉S} t,q • m∈A.leaf (t • m):=by
  let I:=connectedComponentIn {c:ℝ|c • m∉S} t
  let _ : PreconnectedSpace I:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have same:IsLocallyConstant (fun z:I=>A.leaf (z.val • m)):=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have hgap:z.val • m∉S:=connectedComponentIn_subset _ _ z.property
    obtain ⟨_,_,_,near,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
      blowup regular hits outside nc un orth axis fp conf hgap
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with w hw
    exact (A.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (A.mem_leaf_self _) hw
  intro q hq
  have eq:=same.apply_eq_of_preconnectedSpace (⟨q,hq⟩:I) (⟨t,mem_connectedComponentIn gap⟩:I)
  change A.leaf (q • m)=A.leaf (t • m) at eq
  rw [←eq];exact A.mem_leaf_self _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_full_connected_axis_gap_is_contained_in_one_leaf
