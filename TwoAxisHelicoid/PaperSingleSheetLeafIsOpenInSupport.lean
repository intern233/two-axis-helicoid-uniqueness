import TwoAxisHelicoid.PaperSingleSheetSupportChordProjection
import TwoAxisHelicoid.PaperSupportProjectionFillsNeighborhood

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- For any of the actual regular patches at a point with a single sheet, every parameter neighborhood contains a patch whose spatial image contains the whole support locally at its center. -/
theorem single_sheet_actual_patch_fills_nearby_support
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) (P:ActualRegularLimitPatch s a l L x) {U:Set ℂ} (u:U∈𝓝 (0:ℂ)):
    ∀ᶠ y in 𝓝 x, y∈L→y∈(coordinateToEuclidean ∘ P.position) '' U := by
  obtain ⟨r,rp,T,_,chords⟩:=single_sheet_regular_support_has_planar_chord_projection finer A reg regular hits N nc unit orth single
  let X:=coordinateToEuclidean ∘ P.position
  have cx:X 0=x:=P.center
  have inD:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have sx:ContDiffAt ℝ ∞ X 0:=coordinateToEuclidean.contDiff.contDiffAt.comp 0 (P.analytic 0 inD).contDiffAt
  have dx:fderiv ℝ X 0=coordinateToEuclidean.comp (fderiv ℝ P.position 0):=
    (coordinateToEuclidean.hasFDerivAt.comp 0 (P.analytic 0 inD).differentiableAt.hasFDerivAt).fderiv
  have di:Injective (fderiv ℝ X 0):=by
    rw [dx]
    exact surfaceCartesianEquiv.symm.injective.comp (P.regular 0 inD)
  have goal:∀ᶠ y in 𝓝 (X 0), y∈L→y∈X '' U:=by
    apply immersed_disk_fills_support_neighborhood_of_chord_projection sx di _ (cx.symm ▸ reg.1) rp T _ u
    · filter_upwards [isOpen_ball.mem_nhds inD] with z hz
      exact P.in_limit z hz
    · simpa only [cx] using chords
  exact (congrArg (fun c:E3=>∀ᶠ y in 𝓝 c, y∈L→y∈X '' U) cx).mp goal

/-- If other leaves approach a regular point of the limit support then that point has genuinely distinct moving-normal sheets on the original surfaces for the fixed ultrafilter. -/
theorem accumulating_leaves_force_actual_double_normal_sheets
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (acc:x∈closure (L \ A.leaf x)):HasDoubleNormalSheets s N a l S L x := by
  by_contra single
  let P:=A.patches x reg
  obtain ⟨r,rp,_,_,inside⟩:=A.leaf_contains_patch_nbhd reg (A.mem_leaf_self x) P
  have patch:=single_sheet_actual_patch_fills_nearby_support finer A reg regular hits N nc unit orth single P (ball_mem_nhds (0:ℂ) rp)
  obtain ⟨y,near,bad⟩:=mem_closure_iff_nhds.mp acc {y:E3|y∈L→y∈(coordinateToEuclidean ∘ P.position) '' ball 0 r} patch
  obtain ⟨u,hu,eq⟩:=near bad.1
  exact bad.2 (eq ▸ (inside u hu).1)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_sheet_actual_patch_fills_nearby_support
#print axioms TwoAxisHelicoid.Paper.accumulating_leaves_force_actual_double_normal_sheets
