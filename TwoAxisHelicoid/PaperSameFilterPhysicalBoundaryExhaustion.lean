import TwoAxisHelicoid.PaperMorreyClosedPhysicalDisk
import TwoAxisHelicoid.PaperPositiveHalfspaceExhaustion
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- From the original-filter Morrey windows, choose actual disks with
one fixed anchor compact and all physical boundary curves escaping every
compact subset of the positive halfspace, without changing that filter. -/
theorem same_filter_exhausting_closed_physical_disks_of_morrey_windows
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (m:E3) (Surf:ℕ→Set E3) {C:Set E3}
    (disks:∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} →
      ∃ (c:E3) (r b tol:ℝ),0<tol ∧ closedBall c b⊆{v:E3|0 < inner ℝ v m} ∧ E∪C⊆ball c (r-tol) ∧
        ∀ᶠ j in (l:Filter ℕ),∃ ρ∈Ioo r b,HasAnchoredMorreySeparator (Surf j) c ρ r tol C) :
    ∃ (Y:ℕ→PhysicalClosedHeightDisk (innerSL ℝ m)) (p:ℕ→cm1OpenDisk 1),
      (∀ j,(Y j).X (p j)∈C) ∧ (∀ᶠ j in (l:Filter ℕ),∀ z∈cm1OpenDisk 1,(Y j).X z∉Surf j) ∧
      ∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} → ∀ᶠ j in (l:Filter ℕ),
        ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉E := by
  classical
  let T:=innerSL ℝ m
  let F:Type:={d:PhysicalClosedHeightDisk T × (cm1OpenDisk 1) // d.1.X d.2∈C}
  let P:=fun k j d=> (∀ z∈cm1OpenDisk 1,(d:F).1.1.X z∉Surf j) ∧
    ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → d.1.1.extension w∉positiveHalfspaceCore m k
  have each(k:ℕ):∀ᶠ j in (l:Filter ℕ),∃ d:F,P k j d:=by
    let E:=positiveHalfspaceCore m k
    obtain ⟨c,r,b,tol,_,whole,large,late⟩:=disks E (positiveHalfspaceCore_compact m k) (positiveHalfspaceCore_inside m k)
    filter_upwards [late] with j sep
    obtain ⟨ρ,bounds,h⟩:=sep
    have side:closedBall c ρ⊆{v:E3|0<T v}:=by
      intro v hv
      change 0 < inner ℝ m v
      rw [real_inner_comm]
      exact whole (closedBall_subset_closedBall bounds.2.le hv)
    obtain ⟨Y,p,atC,off,bd⟩:=h.exists_closed_height_disk T side (fun z hz=>large (Or.inr hz))
    refine ⟨⟨(Y,p),atC⟩,off,?_⟩
    intro w hw hit
    exact not_lt_of_ge (bd w hw).le (large (Or.inl hit))
  obtain ⟨k,grows,good⟩:=diverging_diagonal_of_eventually_each finer _ each
  obtain ⟨j,ex⟩:=good.exists
  let fallback:F:=ex.choose
  let d(i:ℕ):F:=if h:∃ u:F,P (k i) i u then h.choose else fallback
  have chosen:∀ᶠ i in (l:Filter ℕ),P (k i) i (d i):=good.mono (fun i hi=>by simpa only [d,dite_eq_left hi] using hi.choose_spec)
  refine ⟨fun i=>(d i).1.1,fun i=>(d i).1.2,fun i=>(d i).2,chosen.mono (fun _ h=>h.1),?_⟩
  intro E ec ei
  have includes:∀ᶠ j in (l:Filter ℕ),E⊆positiveHalfspaceCore m (k j):=grows (positiveHalfspaceCore_contains_compacts ec ei)
  filter_upwards [chosen,includes] with j hj inc w hw hit
  exact hj.2 w hw (inc hit)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.same_filter_exhausting_closed_physical_disks_of_morrey_windows
