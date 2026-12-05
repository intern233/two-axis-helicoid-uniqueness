import TwoAxisHelicoid.PaperEveryCompactPhysicalWindowOfNonflatHeightsInAFirstMergerMeetsOnlyFinitelyManyGenuinePrimaryLeaves
import TwoAxisHelicoid.PaperEveryInfiniteDistinctFiberOfAFarBoundedHeightLeafAccumulatesAtATrueParallelFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At every exterior point of a fixed-height window on a regular
nonflat level the horizontal projection is injective on the entire
nearby physical support, even when its leaf has unbounded height. -/
theorem far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){H:ℝ}(_hp:0<H):
    ∃R>0,∀y∈D.L\D.P,R<‖P y‖ → |inner ℝ y n|≤H → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      ∃U∈𝓝 y,InjOn P (U∩D.L) := by
  let A:=D.atlas
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer A D.singular D.regular D.hits D.outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let R:=max 1 (max B (max (H/η) (K*H)))
  have Rp:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,Rp,?_⟩
  intro y yr far bounded gap
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside N nc unit orth flat yr gap
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  have emb:=A.single_leaf_position_isEmbedding D.finer yr (fun z hz=>D.regular z hz.2) D.hits N nc unit orth single
  let V:Set M:={q|R<‖P (X q)‖ ∧ |inner ℝ (X q) n|≤H}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply A.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q vq u hu kill
    let v:=coordinateToEuclidean u
    have phys:R<‖X q‖:=lt_of_lt_of_le vq.1 (pn _)
    have eqleaf:|inner ℝ (X q) m|≤H:=(equiv _).symm ▸ vq.2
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
  let seed:M:=⟨y,A.mem_leaf_self _⟩
  obtain ⟨e,src,align⟩:=loc seed ⟨far,bounded⟩
  have repel:y∉closure (D.L\A.leaf y):=fun acc=>single y (A.mem_leaf_self y) (accumulating_leaves_force_actual_double_normal_sheets D.finer A yr (D.regular y yr.2) D.hits N nc unit orth acc)
  have nb:e.source∈𝓝 seed:=e.open_source.mem_nhds src
  rw [emb.isInducing.nhds_eq_comap] at nb
  obtain ⟨W,wn,sub⟩:=Filter.mem_comap.mp nb
  let U:=W∩(closure (D.L\A.leaf y))ᶜ
  refine ⟨U,inter_mem wn (isClosed_closure.isOpen_compl.mem_nhds repel),?_⟩
  intro z hz v hv peq
  have inLeaf (z:E3)(hz:z∈U∩D.L):z∈A.leaf y:=by
    by_contra outside
    exact hz.1.2 (subset_closure ⟨hz.2,outside⟩)
  let z':M:=⟨z,inLeaf z hz⟩
  let v':M:=⟨v,inLeaf v hv⟩
  have ez:z'∈e.source:=sub (show X z'∈W from hz.1.1)
  have ev:v'∈e.source:=sub (show X v'∈W from hv.1.1)
  have eq:z'=v':=e.injOn ez ev (by rw [←align];exact peq)
  exact congrArg X eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support
