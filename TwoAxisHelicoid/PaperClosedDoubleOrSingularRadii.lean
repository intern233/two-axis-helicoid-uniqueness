import TwoAxisHelicoid.PaperRegularDoubleSheetsClosed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

/-- All singular points together with the physically double sheets form a closed subset of ambient space. -/
theorem closed_singular_or_double_normal_sheets
    {s:PaperSurface} {N:s.carrier→E3} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (closedS:IsClosed S) (closedL:IsClosed L):
    IsClosed (S ∪ {z:E3|HasDoubleNormalSheets s N a l S L z}) := by
  let D: Set E3:={z|HasDoubleNormalSheets s N a l S L z}
  apply isClosed_of_closure_subset
  rw [closure_union,closedS.closure_eq]
  intro x hx
  rcases hx with sing|lim
  · exact Or.inl sing
  · by_cases bad:x∈S
    · exact Or.inl bad
    · have inc:D⊆L:=fun _ h=>h.1.1
      have inL:x∈L:=closure_minimal inc closedL lim
      exact Or.inr (hasDoubleNormalSheets_of_mem_closure_at_regular_point finer ⟨inL,bad⟩ lim)

/-- Norm is proper on Euclidean space, so clustering of singular or double points in narrowing shells gives a genuine point on the exact target sphere, for the same fixed blowdown and normal. -/
theorem singular_or_double_on_exact_sphere_from_thin_shells
    {s:PaperSurface} {N:s.carrier→E3} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (closedS:IsClosed S) (closedL:IsClosed L) (r:ℝ)
    (hits:∀ δ>0,∃ x:E3,r≤‖x‖ ∧ ‖x‖≤r+δ ∧ (x∈S ∨ HasDoubleNormalSheets s N a l S L x)):
    ∃ x:E3,‖x‖=r ∧ (x∈S ∨ HasDoubleNormalSheets s N a l S L x) := by
  let C:=S ∪ {x:E3|HasDoubleNormalSheets s N a l S L x}
  have closed:IsClosed C:=closed_singular_or_double_normal_sheets finer closedS closedL
  have radii:IsClosed ((fun x:E3=>‖x‖) '' C):=by
    simpa only [dist_zero_left] using (isClosedMap_dist (0:E3) C closed)
  have near:r∈closure ((fun x:E3=>‖x‖) '' C):=by
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨x,lo,hi,inC⟩:=hits (ε/2) (half_pos ep)
    refine ⟨‖x‖,⟨x,inC,rfl⟩,?_⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lo)]
    linarith
  obtain ⟨x,hx,same⟩:=radii.closure_eq ▸ near
  exact ⟨x,same,hx⟩

end TwoAxisHelicoid.Paper
