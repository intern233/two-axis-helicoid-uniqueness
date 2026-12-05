import TwoAxisHelicoid.PaperFullAxialGapInOneTruePhysicalLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The range of height on a full true axial leaf, with no bounded-gap
assumption, is precisely the connected interval of regular axial heights. -/
theorem raw_actual_axial_leaf_physical_height_image_is_exact_gap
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
    (fun y:E3=>inner ℝ y m) '' A.leaf (t • m)=connectedComponentIn {c:ℝ|c • m∉S} t:=by
  let D:=A.leaf (t • m)
  have hh(q:ℝ):inner ℝ (q • m) m=q:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
  obtain ⟨xr,_,_,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  have avoid:=raw_leaf_at_a_gap_height_cannot_reach_any_singular_height s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf xr.1 (by simpa only [hh] using gap)
  let height:=fun y:E3=>inner ℝ y m
  have pre:IsPreconnected (height '' D):=(A.leaf_isConnected _).isPreconnected.image _ (continuous_id.inner continuous_const).continuousOn
  have sub:height '' D⊆{c:ℝ|c • m∉S}:=fun _ ⟨y,hy,eq⟩=>eq ▸ (avoid y hy).1
  have base:t∈height '' D:=⟨_,A.mem_leaf_self _,hh t⟩
  apply Subset.antisymm (pre.subset_connectedComponentIn base sub)
  intro q hq
  exact ⟨q • m,raw_full_connected_axis_gap_is_contained_in_one_leaf s horizontal vertical finer shrinks A blowup regular hits outside nc un orth axis fp conf gap q hq,hh q⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_actual_axial_leaf_physical_height_image_is_exact_gap
