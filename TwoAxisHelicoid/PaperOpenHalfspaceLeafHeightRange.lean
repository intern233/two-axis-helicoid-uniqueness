import TwoAxisHelicoid.PaperProperOpenHalfspaceSlab
import TwoAxisHelicoid.PaperAffineLeafHeightMinimum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An intrinsically regular blowdown leaf proper in its strict open
halfspace and accumulating at its boundary origin meets every positive
height. The compactness requirement is only relative to the open side. -/
theorem BlowdownRegularAtlas.proper_open_halfspace_leaf_realizes_positive_heights
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (m:E3) (unit:‖m‖=1) (pos:∀ v∈A.leaf x,0 < inner ℝ v m)
    (zero:(0:E3)∈closure (A.leaf x))
    (proper : letI := A.intrinsicLeafTopology reg
      IsProperMap (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict
        (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) (fun q=>pos _ q.mem_leaf))) :
    ∀ t:ℝ,0<t → ∃ y∈A.leaf x,inner ℝ y m=t := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let h (q:IntrinsicBlowdownLeaf A x) := inner ℝ (X q) m
  have cx:Continuous X:=A.intrinsicLeaf_position_continuous reg
  have ch:Continuous h:=cx.inner continuous_const
  have low (t:ℝ) (ht:0<t) : ∃ q:IntrinsicBlowdownLeaf A x,h q<t := by
    by_contra! none
    have sub : A.leaf x ⊆ {z:E3|t ≤ inner ℝ z m} := fun y hy=>none ⟨y,hy⟩
    have cut := closure_minimal sub (isClosed_le continuous_const (continuous_id.inner continuous_const)) zero
    change t ≤ inner ℝ 0 m at cut
    simp only [inner_zero_left,not_le.mpr ht] at cut
  have unbounded:¬BddAbove (range h) := by
    intro B
    obtain ⟨q,high⟩ := proper_open_halfspace_slab_height_attains_max cx p m unit
      (fun v=>pos _ v.mem_leaf) proper (by
        intro v
        let e:=chartAt ℂ v
        have vs:v∈e.source:=mem_chart_source ℂ v
        have vt:e v∈e.target:=e.map_source vs
        refine ⟨e.symm,e v,e.left_inv vs,e.symm.continuousAt vt,?_⟩
        have data:=physical_geometry_of_harmonic_immersion_chart e (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ v)).2 vt
        have eq:coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A (x:=x) ∘ e.symm)=X ∘ e.symm:=by
          funext w
          exact surfaceEuclidean_toCartesian _
        rwa [eq] at data) B
    let T := -(innerSL ℝ m)
    have eqT (v:E3):T v= -inner ℝ v m := by
      change -inner ℝ m v= -inner ℝ v m
      rw [real_inner_comm]
    have nn(v:IntrinsicBlowdownLeaf A x):0≤T (v.position-q.position):=by
      rw [map_sub,eqT,eqT]
      linarith [show inner ℝ v.position m ≤ inner ℝ q.position m from high v]
    rcases A.intrinsicLeaf_affine_height_strong_minimum reg T q.position nn with positive|all
    · have contra:=positive q
      simp only [sub_self,map_zero,lt_self_iff_false] at contra
    · obtain ⟨z,lt⟩ := low (h q) (pos _ q.mem_leaf)
      have same:=all z
      rw [map_sub,eqT,eqT] at same
      change inner ℝ z.position m < inner ℝ q.position m at lt
      linarith
  intro t ht
  obtain ⟨u,hu⟩:=low t ht
  have above: ∃ v:IntrinsicBlowdownLeaf A x,t<h v := by
    by_contra! none
    exact unbounded ⟨t,fun _ ⟨z,hz⟩=>hz ▸ none z⟩
  obtain ⟨v,hv⟩:=above
  obtain ⟨w,hw⟩:=intermediate_value_univ₂ (a:=u) (b:=v) ch (continuous_const (y:=t)) hu.le hv.le
  exact ⟨w.position,w.mem_leaf,hw⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.proper_open_halfspace_leaf_realizes_positive_heights
