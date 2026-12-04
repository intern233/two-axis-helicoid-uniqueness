import TwoAxisHelicoid.PaperNoncompactRealCurveSides
import TwoAxisHelicoid.PaperPathThroughEscapingSamples
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology TopologicalSpace
open scoped Topology

/-- A proper spatial observation of any noncompact connected real
one-manifold has two disjoint continuously parametrized unbounded sides. -/
theorem noncompact_1manifold_physical_arms {M:Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace ℝ M] (nc:¬IsCompact (univ:Set M))
    (X:M→E3) (proper:IsProperMap X) :
    ∃ f g:ℝ→M,Continuous f ∧ Continuous g ∧ Disjoint (range f) (range g) ∧
      (∀R:ℝ,∃t:ℝ,0≤t ∧ R<‖X (f t)‖) ∧ (∀R:ℝ,∃t:ℝ,0≤t ∧ R<‖X (g t)‖) := by
  classical
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℝ _
  obtain ⟨j,ej,_⟩ := open_line_at_point (Classical.arbitrary M)
  let U (q:M) := connectedComponentIn ({j 0}ᶜ:Set M) q
  have branch (q:M) (qp:q≠j 0) :
      ∃f:ℝ→M,Continuous f ∧ (∀t,f t∈U q) ∧ ∀R:ℝ,∃t:ℝ,0≤t ∧ R<‖X (f t)‖ := by
    have ou:IsOpen (U q) := isOpen_ne.connectedComponentIn
    have conn:IsConnected (U q) := isConnected_connectedComponentIn_iff.mpr qp
    let _ : PathConnectedSpace (U q) := isPathConnected_iff_pathConnectedSpace.mp (ou.isConnected_iff_isPathConnected.mp conn)
    have far (B:ℝ) : ∃z:U q,B<‖X z.val‖ := by
      by_contra! bounded
      apply noncompact_real_curve_side_noncompact nc qp
      apply (proper.isCompact_preimage (isCompact_closedBall (0:E3) B)).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (isClosed_closedBall.preimage proper.continuous)
      exact fun z hz=>mem_closedBall_zero_iff.mpr (bounded ⟨z,hz⟩)
    let a (n:ℤ) := (far (n:ℝ)).choose
    obtain ⟨f,cf,samples⟩ := continuous_real_interpolation a
    refine ⟨(fun t=>(f t).val),continuous_subtype_val.comp cf,fun t=>(f t).property,?_⟩
    intro R
    obtain ⟨N,larger⟩ := exists_nat_gt (max R 0)
    refine ⟨((N:ℤ):ℝ),by positivity,?_⟩
    change R < ‖X (f ((N:ℤ):ℝ)).val‖
    rw [samples]
    exact (le_max_left R 0).trans_lt (larger.trans (by simpa [a] using (far ((N:ℤ):ℝ)).choose_spec))
  have neg:j (-1)≠j 0 := fun h=>(by norm_num : (-1:ℝ)≠0) (ej.injective h)
  have pos:j 1≠j 0 := fun h=>(one_ne_zero : (1:ℝ)≠0) (ej.injective h)
  obtain ⟨f,hf,uf,ff⟩ := branch _ neg
  obtain ⟨g,hg,ug,gg⟩ := branch _ pos
  refine ⟨f,g,hf,hg,?_,ff,gg⟩
  apply disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨v,eq⟩
  have hit:g v∈U (j (-1)) := eq ▸ uf t
  have same:U (j (-1))=U (j 1) := (connectedComponentIn_eq hit).trans (connectedComponentIn_eq (ug v)).symm
  apply real_curve_no_connected_bypass nc ej (T:=U (j (-1))) isPreconnected_connectedComponentIn
    (fun h=>connectedComponentIn_subset ({j 0}ᶜ:Set M) (j (-1)) h rfl)
    (mem_connectedComponentIn neg)
  exact same.symm ▸ mem_connectedComponentIn pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.noncompact_1manifold_physical_arms

