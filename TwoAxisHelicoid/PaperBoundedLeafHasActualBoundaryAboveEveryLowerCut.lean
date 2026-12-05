import TwoAxisHelicoid.PaperUpperPhysicalCompactSlicesForceAHeightMaximum
import TwoAxisHelicoid.PaperOpenHalfspaceLeafHeightRange
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Each upper cap of a nonconstant upper-bounded actual minimal leaf
accumulates at a finite spatial point outside that leaf. -/
theorem BlowdownRegularAtlas.bounded_varying_leaf_has_exterior_boundary_above_each_cut
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (xr : x ∈ L \ S)
    {m : E3} (unit : ‖m‖ = 1) {δ B : ℝ} (above : δ < inner ℝ x m)
    (bounded : ∀ y ∈ A.leaf x, inner ℝ y m ≤ B)
    (varies : ∃ y ∈ A.leaf x, inner ℝ y m ≠ inner ℝ x m)
    (emb : letI := A.intrinsicLeafTopology xr
           IsEmbedding (IntrinsicBlowdownLeaf.position (A:=A) (x:=x))) :
    ∃ z ∈ closure (A.leaf x), z ∉ A.leaf x ∧ δ ≤ inner ℝ z m := by
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_hausdorff xr
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let p : IntrinsicBlowdownLeaf A x := ⟨x,A.mem_leaf_self x⟩
  by_contra no
  have slices (K : Set E3) (kc : IsCompact K) :
      IsCompact {q : IntrinsicBlowdownLeaf A x | δ ≤ inner ℝ (X q) m ∧ X q ∈ K} := by
    apply emb.isCompact_iff.mpr
    have eq : X '' {q : IntrinsicBlowdownLeaf A x | δ ≤ inner ℝ (X q) m ∧ X q ∈ K} =
        K ∩ ({z : E3 | δ ≤ inner ℝ z m} ∩ closure (A.leaf x)) := by
      ext z
      constructor
      · rintro ⟨q,⟨le,k⟩,rfl⟩
        exact ⟨k,le,subset_closure q.mem_leaf⟩
      · rintro ⟨k,le,cl⟩
        have member : z ∈ A.leaf x := by
          by_contra out
          exact no ⟨z,cl,out,le⟩
        exact ⟨⟨z,member⟩,⟨le,k⟩,rfl⟩
    change IsCompact (X '' _)
    rw [eq]
    exact kc.inter_right ((isClosed_le continuous_const (continuous_id.inner continuous_const)).inter isClosed_closure)
  obtain ⟨q,maxim⟩ := physical_minimal_height_attains_max_of_compact_upper_slices
    (X:=X) emb.continuous p m unit above slices (by
      intro v
      let e := chartAt ℂ v
      have vs : v ∈ e.source := mem_chart_source ℂ v
      have vt : e v ∈ e.target := e.map_source vs
      refine ⟨e.symm,e v,e.left_inv vs,e.symm.continuousAt vt,?_⟩
      have data := physical_geometry_of_harmonic_immersion_chart e (A.intrinsicLeaf_chart_geometry xr e (chart_mem_atlas ℂ v)).2 vt
      have eq : coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A (x:=x) ∘ e.symm) = X ∘ e.symm :=
        funext fun w => surfaceEuclidean_toCartesian _
      rwa [eq] at data) (by
        refine ⟨B,?_⟩
        rintro _ ⟨z,rfl⟩
        exact bounded _ z.mem_leaf)
  let T := -(innerSL ℝ m)
  have val (v:E3) : T v = -inner ℝ v m := by
    change -inner ℝ m v = -inner ℝ v m
    rw [real_inner_comm]
  have nn (v:IntrinsicBlowdownLeaf A x) : 0 ≤ T (v.position-q.position) := by
    have h : inner ℝ v.position m ≤ inner ℝ q.position m := maxim v
    rw [map_sub,val,val]
    linarith
  rcases A.intrinsicLeaf_affine_height_strong_minimum xr T q.position nn with positive|all
  · simpa only [sub_self,map_zero,lt_self_iff_false] using positive q
  · obtain ⟨z,hz,ne⟩ := varies
    have same (w:IntrinsicBlowdownLeaf A x) : inner ℝ w.position m = inner ℝ q.position m := by
      have h := all w
      rw [map_sub,val,val] at h
      linarith
    exact ne ((same ⟨z,hz⟩).trans (same p).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.bounded_varying_leaf_has_exterior_boundary_above_each_cut
