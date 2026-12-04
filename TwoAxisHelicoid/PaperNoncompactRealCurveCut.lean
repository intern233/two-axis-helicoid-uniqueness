import TwoAxisHelicoid.CompactRealCurveCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology TopologicalSpace Metric
open scoped Topology

/-- A path-connected bypass around the center of an embedded real chart
would give a compact simple loop exhausting the entire one-manifold. -/
theorem real_curve_no_connected_bypass {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace ℝ M] (nc:¬IsCompact (univ:Set M))
    {j:ℝ→M} (ej:IsOpenEmbedding j) {T:Set M} (conn:IsPreconnected T)
    (avoid:j 0∉T) (left:j (-1)∈T) : j 1∉T := by
  intro right
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℝ _
  let U : Opens M := ⟨connectedComponentIn ({j 0}ᶜ:Set M) (j (-1)), isOpen_ne.connectedComponentIn⟩
  have sub : T⊆(U:Set M) := conn.subset_connectedComponentIn left (by
    intro x hx he
    exact avoid (he ▸ hx))
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr
    (show j (-1)≠j 0 from fun h=>(by norm_num : (-1:ℝ)≠0) (ej.injective h)))
  let v : U := ⟨_,sub left⟩
  let w : U := ⟨_,sub right⟩
  rcases real_manifold_simple_arc_joined v w with h|⟨δ,di⟩
  · exact (by norm_num : (-1:ℝ)≠1) (ej.injective (congrArg Subtype.val h))
  · let γ := δ.map continuous_subtype_val
    have miss : j 0∉range γ := by
      rintro ⟨t,h⟩
      exact connectedComponentIn_subset ({j 0}ᶜ:Set M) (j (-1)) (δ t).2 h
    obtain ⟨f⟩ := simple_closed_loop_from_bypass j ej γ (Subtype.val_injective.comp di) miss
    let _ : CompactSpace M := f.symm.compactSpace
    exact nc isCompact_univ

/-- Every component of the complement of one point in a locally
connected continuum has that point as its entire outer boundary. -/
theorem closure_punctured_real_component {M : Type*} [TopologicalSpace M] [T1Space M]
    [LocallyConnectedSpace M] [ConnectedSpace M] {p q:M} (qp:q≠p) :
    closure (connectedComponentIn ({p}ᶜ:Set M) q)= insert p (connectedComponentIn ({p}ᶜ:Set M) q) := by
  let U := connectedComponentIn ({p}ᶜ:Set M) q
  have qu:q∈U := mem_connectedComponentIn qp
  have pu:p∉U := fun h=>connectedComponentIn_subset ({p}ᶜ:Set M) q h rfl
  have upper : closure U⊆insert p U := by
    intro z hz
    by_cases eq:z=p
    · exact Or.inl eq
    · let A := connectedComponentIn ({p}ᶜ:Set M) z
      have az:z∈A := mem_connectedComponentIn eq
      obtain ⟨w,wa,wu⟩ := mem_closure_iff.mp hz A isOpen_ne.connectedComponentIn az
      have same := (connectedComponentIn_eq wu).trans (connectedComponentIn_eq wa).symm
      exact Or.inr ((show U=A from same).symm ▸ az)
  have pc:p∈closure U := by
    by_contra miss
    have closed : IsClosed U := closure_eq_iff_isClosed.mp (subset_antisymm (by
      intro z hz
      rcases upper hz with e|hit
      · subst z; exact (miss hz).elim
      · exact hit) subset_closure)
    exact pu ((IsClopen.eq_univ ⟨closed,isOpen_ne.connectedComponentIn⟩ ⟨q,qu⟩).symm ▸ mem_univ p)
  exact upper.antisymm (insert_subset pc subset_closure)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_curve_no_connected_bypass
#print axioms TwoAxisHelicoid.Paper.closure_punctured_real_component

