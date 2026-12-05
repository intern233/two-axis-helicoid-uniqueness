import TwoAxisHelicoid.PaperOpenHalfspaceLeafHeightRange
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A genuinely varying minimal leaf embedded and closed inside an open
finite slab must have a physical accumulation point on its upper plane. -/
theorem BlowdownRegularAtlas.bounded_varying_leaf_accumulates_on_upper_slab_boundary
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (xr : x ∈ L \ S)
    {m : E3} (unit : ‖m‖ = 1) {lo hi : ℝ}
    (bounds : ∀ y ∈ A.leaf x, lo < inner ℝ y m ∧ inner ℝ y m < hi)
    (varies : ∃ y ∈ A.leaf x, inner ℝ y m ≠ inner ℝ x m)
    (inside : ∀ y ∈ closure (A.leaf x), lo < inner ℝ y m → inner ℝ y m < hi → y ∈ A.leaf x)
    (emb : letI := A.intrinsicLeafTopology xr
           IsEmbedding (IntrinsicBlowdownLeaf.position (A:=A) (x:=x))) :
    ∃ z ∈ closure (A.leaf x), inner ℝ z m = hi := by
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_hausdorff xr
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let u : E3 := lo • m
  let Y := fun q : IntrinsicBlowdownLeaf A x => X q - u
  have hu : inner ℝ u m = lo := by simp [u,real_inner_smul_left,unit]
  have ht (q : IntrinsicBlowdownLeaf A x) : inner ℝ (Y q) m = inner ℝ (X q) m - lo := by
    simp only [Y,inner_sub_left,hu]
  have pos (q : IntrinsicBlowdownLeaf A x) : 0 < inner ℝ (Y q) m := by
    rw [ht]; exact sub_pos.mpr (bounds _ q.mem_leaf).1
  have upper : closure (A.leaf x) ⊆ {y : E3 | inner ℝ y m ≤ hi} :=
    closure_minimal (fun y hy => (bounds y hy).2.le)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  by_contra no
  let H := {y : E3 | 0 < inner ℝ y m}
  have ey : IsEmbedding Y := by
    have eq : Y = (Homeomorph.addRight (-u)) ∘ X := funext fun q => sub_eq_add_neg _ _
    rw [eq]
    exact (Homeomorph.addRight (-u)).isEmbedding.comp emb
  have past : closure (range Y) ⊆ {z : E3 | z + u ∈ closure (A.leaf x)} := by
    apply closure_minimal _ (isClosed_closure.preimage (continuous_id.add continuous_const))
    rintro _ ⟨q,rfl⟩
    change X q - u + u ∈ closure (A.leaf x)
    rw [sub_add_cancel]
    exact subset_closure q.mem_leaf
  have lifted : range (H.codRestrict Y pos) = Subtype.val ⁻¹' closure (range Y) := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩; exact subset_closure (mem_range_self q)
    · intro hc
      have cl := past hc
      have zh : inner ℝ ((z:E3)+u) m = inner ℝ (z:E3) m + lo := by rw [inner_add_left,hu]
      have low : lo < inner ℝ ((z:E3)+u) m := by rw [zh]; linarith [show 0 < inner ℝ (z:E3) m from z.property]
      have high : inner ℝ ((z:E3)+u) m < hi := lt_of_le_of_ne (upper cl) (fun eq => no ⟨_,cl,eq⟩)
      refine ⟨⟨_,inside _ cl low high⟩,Subtype.ext ?_⟩
      exact add_sub_cancel_right (z:E3) u
  have closed : IsClosedEmbedding (H.codRestrict Y pos) :=
    ⟨ey.codRestrict H pos,lifted ▸ isClosed_closure.preimage continuous_subtype_val⟩
  let p : IntrinsicBlowdownLeaf A x := ⟨x,A.mem_leaf_self x⟩
  obtain ⟨q,maxim⟩ := proper_open_halfspace_slab_height_attains_max ey.continuous p m unit pos closed.isProperMap (by
    intro v
    let e := chartAt ℂ v
    have vs : v∈e.source := mem_chart_source ℂ v
    have vt : e v∈e.target := e.map_source vs
    refine ⟨e.symm,e v,e.left_inv vs,e.symm.continuousAt vt,?_⟩
    have data := physical_geometry_of_harmonic_immersion_chart e (A.intrinsicLeaf_chart_geometry xr e (chart_mem_atlas ℂ v)).2 vt
    have eq : coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A (x:=x) ∘ e.symm)=X ∘ e.symm :=
      funext fun w => surfaceEuclidean_toCartesian _
    rw [eq] at data
    have form : Y ∘ e.symm = (X ∘ e.symm) - (fun _ => u) := rfl
    have diff := data.1.1.differentiableAt two_ne_zero
    have der := (diff.hasFDerivAt.sub (hasFDerivAt_const u (e v) (𝕜:=ℝ))).fderiv
    rw [form]
    refine ⟨data.1.sub (harmonicAt_const u),?_,?_⟩
    · simpa only [der,sub_zero] using data.2.1
    · simpa only [der,sub_zero] using data.2.2) (by
      refine ⟨hi-lo,?_⟩
      rintro _ ⟨z,rfl⟩
      change inner ℝ (Y z) m ≤ hi-lo
      rw [ht]
      exact sub_le_sub_right (bounds _ z.mem_leaf).2.le _)
  let T := -(innerSL ℝ m)
  have val (v:E3) : T v = -inner ℝ v m := by
    change -inner ℝ m v = -inner ℝ v m
    rw [real_inner_comm]
  have nn (v:IntrinsicBlowdownLeaf A x) : 0 ≤ T (v.position-q.position) := by
    have h := maxim v
    rw [ht,ht] at h
    change inner ℝ v.position m - lo ≤ inner ℝ q.position m - lo at h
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
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.bounded_varying_leaf_accumulates_on_upper_slab_boundary
