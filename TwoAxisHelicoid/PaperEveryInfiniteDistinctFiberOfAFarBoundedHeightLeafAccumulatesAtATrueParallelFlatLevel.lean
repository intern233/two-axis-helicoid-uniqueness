import TwoAxisHelicoid.PaperEveryExteriorLogarithmicSheetOfANonflatBoundedHeightLeafInAnyActualBlowdownHasStrictFullTurnOrder
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every injective sequence of points of a bounded single leaf over one
sufficiently distant projected point has a convergent subsequence. Its limit
lies on an actual full flat plane and has the same horizontal projection. -/
theorem an_infinite_sequence_of_distinct_returns_over_one_far_projected_point_of_an_actual_bounded_leaf_accumulates_on_a_genuine_flat_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3}(flat:IsFlatBlowdownPlane A n 0)(P:E3→L[ℝ]ℂ)(pn:∀u,‖P u‖≤‖u‖)
    (split:∀u,‖u‖≤‖P u‖+|inner ℝ u n|){H:ℝ}(_hp:0<H):
    ∃R>0,∀y∈L \ S,R<‖P y‖ → (∀z∈A.leaf y,|inner ℝ z n|≤H) →
      (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) →
      ∀u:ℕ→E3,(∀k,u k∈A.leaf y) → (∀k,P (u k)=P y) → Injective u →
      ∃w∈closure (A.leaf y),P w=P y ∧ w∉A.leaf y ∧ IsFlatBlowdownPlane A n (inner ℝ w n) ∧
        ∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) := by
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s finer sh A blow regular hits outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let R:=max 1 (max B (max (H/η) (K*H)))
  have Rp:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far band single u into same inj
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  have emb:=A.single_leaf_position_isEmbedding finer yr (fun z hz=>regular z hz.2) hits N nc unit orth single
  let V: Set M:={q|R<‖P (X q)‖}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply A.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q vq u hu kill
    let v:=coordinateToEuclidean u
    have phys:R<‖X q‖:=lt_of_lt_of_le vq (pn _)
    have eqleaf:|inner ℝ (X q) m|≤H:=(equiv _).symm ▸ band _ q.mem_leaf
    have far':B<‖X q‖:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt phys
    have small:H/η<‖X q‖:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt phys
    have eqtilt:=tilt (X q) (A.leaf_subset_regular yr q.mem_leaf) far' (eqleaf.trans_lt (by simpa only [mul_comm η] using (div_lt_iff₀ ep).mp small)) 0 fm u hu
    rw [sub_zero] at eqtilt
    have low:‖v‖≤|inner ℝ v m|:=by rw [equiv];simpa only [show P v=0 from kill,norm_zero,zero_add] using split v
    have big:K*H<‖X q‖:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt phys
    by_contra ne
    have vp:0<‖v‖:=norm_pos_iff.mpr (fun e=>ne (by
      have eq:=congrArg (fun z:E3=>surfaceCartesianEquiv z) e
      simpa only [v,surfaceCartesian_toEuclidean,map_zero] using eq))
    have pos:=mul_lt_mul_of_pos_right big vp
    exact pos.not_ge ((mul_le_mul_of_nonneg_left low (Rp.trans phys).le).trans
      (eqtilt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eqleaf kp.le) vp.le)))
  have bounded(k:ℕ):u k∈closedBall (0:E3) (‖P y‖+H):=by
    rw [mem_closedBall,dist_zero_right]
    exact (split _).trans (by rw [same];exact add_le_add_right (band _ (into k)) _)
  obtain ⟨w,_,φ,inc,cv⟩:=(isCompact_closedBall (0:E3) (‖P y‖+H)).tendsto_subseq bounded
  have wP:P w=P y:=tendsto_nhds_unique ((P.continuous.tendsto w).comp cv)
    (show Tendsto (P ∘ (u ∘ φ)) atTop (𝓝 (P y)) from (show P ∘ (u ∘ φ)=fun _=>P y from funext fun k=>same _) ▸ tendsto_const_nhds)
  have wc:w∈closure (A.leaf y):=mem_closure_of_tendsto cv (Eventually.of_forall fun k=>into _)
  have off:w∉A.leaf y:=by
    intro wy
    let p:M:=⟨w,wy⟩
    let q(k:ℕ):M:=⟨u (φ k),into _⟩
    have conv:Tendsto q atTop (𝓝 p):=emb.tendsto_nhds_iff.mpr cv
    obtain ⟨e,src,align⟩:=loc p (show p∈V from by change R<‖P w‖;rwa [wP])
    have fixed:∀ᶠ k in atTop,u (φ k)=w:=by
      filter_upwards [conv (e.open_source.mem_nhds src)] with k here
      have eq:q k=p:=e.injOn here src (by rw [←align];exact (same _).trans wP.symm)
      exact congrArg X eq
    obtain ⟨k,all⟩:=eventually_atTop.mp fixed
    exact (Nat.ne_of_lt (Nat.lt_succ_self k)) (inc.injective (inj ((all k le_rfl).trans (all (k+1) (Nat.le_succ _)).symm)))
  refine ⟨w,wc,wP,off,?_,φ,inc,cv⟩
  by_cases sw:w∈S
  · apply a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL flat w sw
    intro zero
    rw [zero,map_zero] at wP
    exact (norm_pos_iff.mp (Rp.trans far)) wP.symm
  have wl:=closure_minimal (fun z (hz:z∈A.leaf y)=>(A.leaf_subset_regular yr hz).1) A.closedL wc
  have diff:A.leaf w≠A.leaf y:=fun eq=>off (eq ▸ A.mem_leaf_self _)
  have dis:=((A.leaf_eq_or_disjoint w y).resolve_left diff).symm
  have mult:=accumulating_leaves_force_actual_double_normal_sheets finer A ⟨wl,sw⟩ (regular _ sw) hits N nc unit orth
    (closure_mono (show A.leaf y⊆L \ A.leaf w from fun z hz=>⟨(A.leaf_subset_regular yr hz).1,disjoint_left.mp dis hz⟩) wc)
  exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc unit orth flat mult
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_infinite_sequence_of_distinct_returns_over_one_far_projected_point_of_an_actual_bounded_leaf_accumulates_on_a_genuine_flat_plane
