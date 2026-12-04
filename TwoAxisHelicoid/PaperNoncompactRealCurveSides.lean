import TwoAxisHelicoid.PaperNoncompactRealCurveCut
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology TopologicalSpace Metric
open scoped Topology

/-- The closure of an open branch attached at a single point is a
continuous retract, hence is locally connected in a locally connected space. -/
theorem locally_connected_attached_closure {M:Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    {U:Set M} (ou:IsOpen U) {p:M} (cl:closure U=insert p U) :
    LocallyConnectedSpace (closure U) := by
  classical
  have pc:p∈closure U := cl.symm ▸ mem_insert p U
  let r (x:M) : M := if x∈U then x else p
  have cr:Continuous r := continuous_iff_continuousAt.mpr (by
    intro x
    by_cases xu:x∈U
    · exact continuousAt_id.congr_of_eventuallyEq (by filter_upwards [ou.mem_nhds xu] with z hz; simp [r,hz])
    · by_cases xp:x=p
      · subst x
        change Tendsto r (𝓝 p) (𝓝 (r p))
        rw [show r p=p by simp [r]]
        apply tendsto_def.mpr
        intro V hv
        filter_upwards [hv] with z hz
        by_cases zu:z∈U
        · simpa [r,zu] using hz
        · simpa [r,zu] using mem_of_mem_nhds hv
      · have out:x∉closure U := fun h=>((cl ▸ h):x∈insert p U).elim xp xu
        apply (continuousAt_const (y:=p)).congr_of_eventuallyEq
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds out] with z hz
        have no:z∉U := fun u=>hz (subset_closure u)
        simp [r,no])
  have rc (x:M) : r x∈closure U := by
    by_cases hx:x∈U
    · simpa [r,hx] using subset_closure hx
    · simpa [r,hx] using pc
  let R (x:M) : closure U := ⟨r x,rc x⟩
  have cR:Continuous R := cr.subtype_mk rc
  have fix (x:closure U) : R x.val=x := by
    apply Subtype.ext
    rcases (show x.val∈insert p U from cl ▸ x.property) with eq|u
    · simp [R,r,eq]
    · simp [R,r,u]
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x V hv
  have hV:R ⁻¹' V∈𝓝 x.val := cR.continuousAt.preimage_mem_nhds (by simpa [fix] using hv)
  obtain ⟨S,hs,conn,sub⟩ := locallyConnectedSpace_iff_connected_subsets.mp ‹LocallyConnectedSpace M› x.val _ hV
  refine ⟨R '' S,?_,conn.image R cR.continuousOn,image_subset_iff.mpr sub⟩
  apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
  intro y hy
  exact ⟨y.val,hy,fix y⟩

/-- Both branches in a punctured noncompact connected real one-manifold
have noncompact closure. In particular neither can terminate at a finite cap. -/
theorem noncompact_real_curve_side_noncompact {M:Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace ℝ M] (nc:¬IsCompact (univ:Set M)) {p q:M} (qp:q≠p) :
    ¬ IsCompact (closure (connectedComponentIn ({p}ᶜ:Set M) q)) := by
  classical
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℝ _
  let U := connectedComponentIn ({p}ᶜ:Set M) q
  have qu:q∈U := mem_connectedComponentIn qp
  have ou:IsOpen U := isOpen_ne.connectedComponentIn
  have cl:closure U = insert p U := closure_punctured_real_component qp
  let C := closure U
  let P:C := ⟨p,show p∈closure U from cl.symm ▸ mem_insert p U⟩
  let Q:C := ⟨q,subset_closure qu⟩
  intro cc
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp cc
  let _ : LocallyConnectedSpace C := locally_connected_attached_closure ou cl
  let _ : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr (show q∈({p}ᶜ:Set M) from qp)).closure
  obtain ⟨x,xp,cx⟩ := exists_nonseparating_point P Q (fun h=>qp (congrArg Subtype.val h))
  have xu:x.val∈U := ((cl ▸ x.property):x.val∈insert p U).resolve_left (fun e=>xp (Subtype.ext e))
  let O : Opens M := ⟨U,ou⟩
  obtain ⟨a,ea,ax⟩ := open_line_at_point (⟨x.val,xu⟩:O)
  let j := fun t:ℝ=>(a t).val
  have ej:IsOpenEmbedding j := ou.isOpenEmbedding_subtypeVal.comp ea
  have jx:j 0=x.val := congrArg Subtype.val ax
  let T := Subtype.val '' (({x}ᶜ):Set C)
  have inT (t:ℝ) (ne:t≠0) : j t∈T := by
    refine ⟨⟨j t,subset_closure (a t).property⟩,?_,rfl⟩
    intro e
    exact ne (ej.injective ((congrArg Subtype.val e).trans jx.symm))
  apply real_curve_no_connected_bypass nc ej (cx.isPreconnected.image _ continuous_subtype_val.continuousOn)
    (fun ⟨z,zn,eq⟩=>zn (Subtype.ext (eq.trans jx))) (inT (-1) (by norm_num)) (inT 1 one_ne_zero)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_connected_attached_closure
#print axioms TwoAxisHelicoid.Paper.noncompact_real_curve_side_noncompact

