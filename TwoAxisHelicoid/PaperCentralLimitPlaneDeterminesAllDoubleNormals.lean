import TwoAxisHelicoid.PaperRawConcentrationPlaneFoliation
import TwoAxisHelicoid.PaperTwoAffinePlanesMeetOffOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace ContDiff Manifold
/-- One identified entire central leaf determines the height hyperplanes of all double
leaves in the isolated-origin alternative. The sign of the chosen normal is immaterial. -/
theorem BlowdownRegularAtlas.convert_parallel_double_plane_normal
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (iso:P⊆{0}) {N:s.carrier→E3} {n m:E3} (unit:‖n‖=1)
    (ours:∀y,inner ℝ y n=0→y∉P→A.leaf y={z:E3|inner ℝ z n=0} \ P)
    (planes:∀y,HasDoubleNormalSheets s N a l P L y→A.leaf y={z:E3|inner ℝ z m=inner ℝ y m} \ P)
    (central:∀y,inner ℝ y m=0→y∉P→HasDoubleNormalSheets s N a l P L y):
    ∀y,HasDoubleNormalSheets s N a l P L y→A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ P:=by
  obtain ⟨v,vn,vo,vp⟩:=two_real_normal_planes_have_nonzero_common_direction n m unit
  have good:v∉P:=fun h=>vn (iso h)
  have same:({z:E3|inner ℝ z n=0} \ P)=({z:E3|inner ℝ z m=0} \ P):=by
    rw [←ours v vo good,planes v (central v vp good),vp]
  have ker(w:E3):inner ℝ w n=0 ↔ inner ℝ w m=0:=by
    by_cases zero:w=0
    · simp [zero]
    have out:w∉P:=fun h=>zero (iso h)
    have h:=Set.ext_iff.mp same w
    change (inner ℝ w n=0 ∧ w∉P) ↔ (inner ℝ w m=0 ∧ w∉P) at h
    exact ⟨fun v=>(h.mp ⟨v,out⟩).1,fun v=>(h.mpr ⟨v,out⟩).1⟩
  intro y dy
  rw [planes y dy]
  ext z
  apply and_congr_left
  intro _
  change inner ℝ z m=inner ℝ y m ↔ inner ℝ z n=inner ℝ y n
  have h:=ker (z-y)
  simpa only [inner_sub_left,sub_eq_zero] using h.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.convert_parallel_double_plane_normal
