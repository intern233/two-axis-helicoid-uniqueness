import TwoAxisHelicoid.PaperUniformSeedNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

/-- For countably incomplete sampling of metric spaces, the set of all
physical limits realized by one selection on the *same prescribed*
ultrafilter is closed, without any compactness of the sample spaces. -/
theorem all_same_filter_material_selection_limits_are_closed
    {P E:Type*}[Nonempty P][PseudoMetricSpace E](l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (X:ℕ→P→E): IsClosed {x:E|∃p:ℕ→P,Tendsto (fun j=>X j (p j)) (l:Filter ℕ) (𝓝 x)}:=by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro x missing
  obtain ⟨r,rp,avoid⟩:=uniform_neighborhood_of_converging_seeds l finer X (fun _ _=>False) (isCompact_singleton (x:=x)) (by
    intro y hy p cv
    obtain rfl:y=x:=hy
    exact False.elim (missing ⟨p,cv⟩))
  refine ⟨r,rp,?_⟩
  rintro y yb ⟨p,cv⟩
  obtain ⟨j,out,near⟩:=(avoid.and (cv.eventually (isOpen_ball.mem_nhds yb))).exists
  exact out _ rfl (p j) near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_same_filter_material_selection_limits_are_closed
