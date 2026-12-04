import TwoAxisHelicoid.PaperOriginalGaussTiltAtFilledRegularPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff

/-- Inside every prescribed neighbourhood of a genuine height-pair chart there
are points strictly below and above the actual height of its centre. -/
theorem true_pair_crosses_level_in_each_neighborhood {Y : Type*} [TopologicalSpace Y]
    (u v : Y → ℝ) (p : Y) (coord : IsLocalHomeomorphOn (fun q => (u q,v q)) {p})
    {U : Set Y} (near : U∈𝓝 p) : ∃ y∈U, ∃ z∈U, u y<u p ∧ u p<u z := by
  obtain ⟨e,src,eq⟩ := coord p (mem_singleton _)
  let T := fun t : ℝ => (u p+t,v p)
  have base : T 0=e p := by simpa [T] using congrFun eq p
  have hit : T 0∈e.target := base ▸ e.map_source src
  have ct : Continuous T := (continuous_const.add continuous_id).prodMk continuous_const
  have back : e.symm (T 0)=p := base ▸ e.left_inv src
  have inU : ∀ᶠ t in 𝓝 (0:ℝ), e.symm (T t)∈U := ((e.symm.continuousAt hit).comp ct.continuousAt).preimage_mem_nhds (by simpa only [Function.comp_apply,back] using near)
  have inChart := ct.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hit)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inU.and inChart)
  have neg : -(r/2)∈ball (0:ℝ) r := by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_neg,abs_of_pos (half_pos rp)]; linarith
  have pos : r/2∈ball (0:ℝ) r := by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos (half_pos rp)]; linarith
  obtain ⟨un,tn⟩ := sub neg
  obtain ⟨up,tp⟩ := sub pos
  have val (t : ℝ) (h : T t∈e.target) : u (e.symm (T t))=u p+t :=
    congrArg Prod.fst ((congrFun eq _).trans (e.right_inv h))
  exact ⟨_,un,_,up,by rw [val _ tn]; linarith,by rw [val _ tp]; linarith⟩

/-- At all regular points of an actual filled leaf's genuine two-height chart the
surrounding original regular leaf crosses to both sides of its spatial level. -/
theorem BlowdownRegularAtlas.filled_height_pair_gives_regular_spatial_level_crossings
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ q : s.carrier,
      a j • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a j • s.position w) q ≤ B)
    {x : E3} (xr : x∈L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ (g:E3→ℝ) (v:RemovableLeafPoint (A.leaf x) S→ℝ) p, p.position∈A.leaf x →
      IsLocalHomeomorphOn (fun q => (g q.position,v q)) {p} →
      ∀ r>0, ∃ y∈L, ∃ z∈L, dist y p.position<r ∧ dist z p.position<r ∧
        g y<g p.position ∧ g p.position<g z := by
  let _ := A.intrinsicLeafTopology xr
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro g v p hp coord r rp
  let q : IntrinsicBlowdownLeaf A x := ⟨p.position,hp⟩
  let i := @IntrinsicBlowdownLeaf.toRemovable _ _ _ _ _ A x
  let X := @IntrinsicBlowdownLeaf.position _ _ _ _ _ A x
  let U := i '' (X ⁻¹' ball p.position r)
  have openU : IsOpen U := (A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).isOpenMap _
    (isOpen_ball.preimage (A.intrinsicLeaf_position_continuous xr))
  have pin : p∈U := ⟨q,mem_ball_self rp,RemovableLeafPoint.ext rfl⟩
  obtain ⟨y,⟨u,du,rfl⟩,z,⟨w,dw,rfl⟩,low,high⟩ :=
    true_pair_crosses_level_in_each_neighborhood (fun q => g q.position) v p coord (openU.mem_nhds pin)
  exact ⟨u.position,(A.leaf_subset_regular xr u.mem_leaf).1,w.position,(A.leaf_subset_regular xr w.mem_leaf).1,du,dw,low,high⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_pair_crosses_level_in_each_neighborhood
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_height_pair_gives_regular_spatial_level_crossings
