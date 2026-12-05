import TwoAxisHelicoid.PaperEveryCompactStarShapedProjectionWindowAvoidingTheUniquePunctureOfARealSecondarySingularHeightCarriesOneGenuineUniformlyShallowOriginalTransverseSection
import Mathlib.Topology.TietzeExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem a_compact_projection_section_is_a_neighborhood_of_each_lift_over_its_interior
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(cp:Continuous P){W:Set ℂ}(F:C(W,M))
    (right:∀v:W,P (F v)=v.val)(reg:∀v:W,∃A∈𝓝 (F v),InjOn P A){u:W}(inside:u.val∈interior W):
    range F∈𝓝 (F u) := by
  let O:=P ⁻¹' interior W
  have op:IsOpen O:=isOpen_interior.preimage cp
  let j:C(O,W):=⟨fun v=>⟨P v,interior_subset v.property⟩,Continuous.subtype_mk (cp.comp continuous_subtype_val) _⟩
  let v:O:=⟨F u,by show P (F u)∈interior W; rwa [right]⟩
  have ju:j v=u:=Subtype.ext (right u)
  obtain ⟨A,An,inj⟩:=reg u
  have z1:∀ᶠ z:O in 𝓝 v,(z:M)∈A:=continuous_subtype_val.continuousAt An
  have z2:∀ᶠ z:O in 𝓝 v,F (j z)∈A:=by
    have hit:A∈𝓝 (F (j v)):=by rwa [ju]
    exact (F.continuous.comp j.continuous).continuousAt hit
  have near:∀ᶠ z:O in 𝓝 v,(z:M)∈range F:=by
    filter_upwards [z1,z2] with z za Fa
    exact ⟨j z,inj Fa za (right _)⟩
  change range F∈𝓝 (v:M)
  rw [←op.isOpenEmbedding_subtypeVal.map_nhds_eq v]
  exact near

/-- Only the central band of the tested connected material set has to
project into the section domain. No length bound, parametrization or
connectivity of the set cut down to that band is required. -/
theorem a_compact_shallow_material_section_blocks_every_connected_material_set_whose_middle_height_band_projects_inside_its_domain
    {M:Type*}[TopologicalSpace M][T2Space M](Z:M→E3)(emb:IsEmbedding Z){n:E3}(un:‖n‖=1)
    (h:ℝ){W:Set ℂ}(wc:IsCompact W)(F:C(W,M)){ε:ℝ}(ep:0<ε):
    let P:=concentrationPlaneProjection un
    let H:=fun q:M=>inner ℝ n (Z q)
    (∀v:W,P (Z (F v))=v.val ∧ |H (F v)-h|<ε ∧ F v∈OriginalProjectionChartRegion (P ∘ Z)) →
    ∀{C:Set M},IsPreconnected C → (∀q∈C,|H q-h|≤ε → P (Z q)∈interior W) →
      ¬((∃q∈C,H q<h-ε) ∧ (∃q∈C,h+ε<H q)) := by
  intro P H graph C con guard points
  have _:CompactSpace W:=isCompact_iff_compactSpace.mp wc
  have cp:Continuous (P ∘ Z):=P.continuous.comp emb.continuous
  have ch:Continuous H:=continuous_const.inner emb.continuous
  have cr:IsClosed (range F):=(isCompact_range F.continuous).isClosed
  have reg(v:W):∃A∈𝓝 (F v),InjOn (P ∘ Z) A:=by
    obtain ⟨e,src,eq⟩:=(graph v).2.2
    exact ⟨e.source,e.open_source.mem_nhds src,fun a ai b bi same=>e.injOn ai bi ((eq ai).symm.trans (same.trans (eq bi)))⟩
  let G:C(W,ℝ):=⟨fun z=>H (F z),ch.comp F.continuous⟩
  have low(z:W):G z∈Icc (h-ε) (h+ε):=by
    obtain ⟨l,r⟩:=abs_lt.mp (graph z).2.1
    change h-ε≤H (F z) ∧ H (F z)≤h+ε
    constructor <;> linarith
  obtain ⟨g,between,agrees⟩:=G.exists_restrict_eq_forall_mem_of_closed low (show (Icc (h-ε) (h+ε)).Nonempty from ⟨h,by constructor <;> linarith⟩) wc.isClosed
  let d:=fun q:M=>H q-g (P (Z q))
  have cd:Continuous d:=ch.sub (g.continuous.comp cp)
  obtain ⟨⟨u,uc,under⟩,⟨v,vc,above⟩⟩:=points
  have left:d u<0:=sub_neg.mpr (under.trans_le (between _).1)
  have right:0<d v:=sub_pos.mpr ((between _).2.trans_lt above)
  obtain ⟨q,qc,zero⟩:=con.intermediate_value uc vc cd.continuousOn (show (0:ℝ)∈Icc (d u) (d v) from ⟨left.le,right.le⟩)
  have lev:H q=g (P (Z q)):=sub_eq_zero.mp zero
  have mid:|H q-h|≤ε:=by
    rw [lev,abs_le]
    obtain ⟨a,b⟩:=between (P (Z q))
    constructor <;> linarith
  let mark:W:=⟨P (Z q),interior_subset (guard q qc mid)⟩
  have hg:g mark=G mark:=DFunLike.congr_fun agrees mark
  have ht:inner ℝ n (Z (F mark))=inner ℝ n (Z q):=(show H (F mark)=H q from hg.symm.trans lev.symm)
  have spatial:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (Z (F mark)) (Z q) (graph mark).1
  rw [ht,sub_self,zero_smul,add_zero] at spatial
  have qin:q∈range F:=⟨mark,emb.injective spatial⟩
  let K:Set C:=(Subtype.val:C→M) ⁻¹' range F
  have op:IsOpen K:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨a,ac⟩ ⟨y,ey⟩
    have inside:y.val∈interior W:=by
      rw [←(graph y).1]
      exact guard _ (ey.symm ▸ ac) (graph y).2.1.le
    have nb:=a_compact_projection_section_is_a_neighborhood_of_each_lift_over_its_interior (P ∘ Z) cp F (fun z=>(graph z).1) reg inside
    rw [ey] at nb
    exact continuous_subtype_val.continuousAt nb
  let _:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp con
  have whole:K=univ:=(show IsClopen K from ⟨cr.preimage continuous_subtype_val,op⟩).eq_univ ⟨⟨q,qc⟩,qin⟩
  have um:u∈range F:=show (⟨u,uc⟩:C)∈K from whole.symm ▸ mem_univ _
  obtain ⟨y,rfl⟩:=um
  exact under.not_ge (low y).1
/-- When the selected graph already contains one mark, its image captures
the entire connected material set. Membership is open even though only
points within the middle band have projections in the interior. -/
theorem a_compact_shallow_material_section_containing_one_mark_captures_an_entire_connected_material_set_whose_middle_band_projects_inside_its_domain
    {M:Type*}[TopologicalSpace M][T2Space M](Z:M→E3)(emb:IsEmbedding Z){n:E3}(un:‖n‖=1)
    (h:ℝ){W:Set ℂ}(wc:IsCompact W)(F:C(W,M)){ε:ℝ}:
    let P:=concentrationPlaneProjection un
    let H:=fun q:M=>inner ℝ n (Z q)
    (∀v:W,P (Z (F v))=v.val ∧ |H (F v)-h|<ε ∧ F v∈OriginalProjectionChartRegion (P ∘ Z)) →
    ∀{C:Set M},IsPreconnected C → (∀q∈C,|H q-h|≤ε → P (Z q)∈interior W) →
    (C∩range F).Nonempty → C⊆range F := by
  intro P H graph C con guard meets
  let _:CompactSpace W:=isCompact_iff_compactSpace.mp wc
  have cp:Continuous (P ∘ Z):=P.continuous.comp emb.continuous
  have cr:IsClosed (range F):=(isCompact_range F.continuous).isClosed
  have reg(v:W):∃A∈𝓝 (F v),InjOn (P ∘ Z) A:=by
    obtain ⟨e,src,eq⟩:=(graph v).2.2
    exact ⟨e.source,e.open_source.mem_nhds src,fun a ai b bi same=>e.injOn ai bi ((eq ai).symm.trans (same.trans (eq bi)))⟩
  let K:Set C:=(Subtype.val:C→M) ⁻¹' range F
  have op:IsOpen K:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨a,ac⟩ ⟨y,ey⟩
    have inside:y.val∈interior W:=by
      rw [←(graph y).1]
      exact guard _ (ey.symm ▸ ac) (graph y).2.1.le
    have nb:=a_compact_projection_section_is_a_neighborhood_of_each_lift_over_its_interior (P ∘ Z) cp F (fun z=>(graph z).1) reg inside
    rw [ey] at nb
    exact continuous_subtype_val.continuousAt nb
  let _:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp con
  obtain ⟨v,vc,vg⟩:=meets
  have whole:K=univ:=(show IsClopen K from ⟨cr.preimage continuous_subtype_val,op⟩).eq_univ ⟨⟨v,vc⟩,vg⟩
  intro u uc
  exact show (⟨u,uc⟩:C)∈K from whole.symm ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_shallow_material_section_containing_one_mark_captures_an_entire_connected_material_set_whose_middle_band_projects_inside_its_domain
#print axioms TwoAxisHelicoid.Paper.a_compact_shallow_material_section_blocks_every_connected_material_set_whose_middle_height_band_projects_inside_its_domain
