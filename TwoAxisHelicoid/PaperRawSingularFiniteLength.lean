import TwoAxisHelicoid.PaperLipschitzSecantGraph
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal MeasureTheory

/-- The local singular set is contained in one Lipschitz graph over a
line, with a left inverse defined on the whole parameter line. Its
one-dimensional Hausdorff measure is finite in the same ambient ball. -/
theorem raw_nonzero_singular_points_have_finite_length_graph_neighborhoods
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ (ρ:ℝ) (f:E3→L[ℝ]ℝ) (γ:ℝ→E3) (K:ℝ≥0),0<ρ ∧ LipschitzWith K γ ∧ LeftInverse f γ ∧
      S∩ball o ρ=γ '' (f '' (S∩ball o ρ)) ∧ μH[1] (S∩ball o ρ)<⊤ := by
  obtain ⟨f,ρ,C,rp,Cp,fn,inj,est⟩ := raw_singular_set_single_local_lipschitz_projection s a shrinks finer A blowup regular hits outside so oz
  let U:=S∩ball o ρ
  have une : U.Nonempty := ⟨o,so,mem_ball_self rp⟩
  obtain ⟨γ,K,lip,left,back,eq⟩ := entire_lipschitz_graph_of_single_projection une f fn Cp inj est
  refine ⟨ρ,f,γ,K,rp,lip,left,eq,?_⟩
  let R:=‖f‖*(ρ+‖o‖)
  have sub : U⊆γ '' Icc (-R) R := by
    intro x hx
    have tri : ‖x‖≤dist x o+‖o‖ := by simpa only [dist_zero_right] using dist_triangle x o 0
    have h := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (tri.trans (add_le_add (mem_ball.mp hx.2).le (le_refl _))) (norm_nonneg _))
    have bound : |f x|≤R := h
    exact ⟨f x,abs_le.mp bound,back x hx⟩
  apply lt_of_le_of_lt (measure_mono sub)
  apply lt_of_le_of_lt (lip.hausdorffMeasure_image_le (d:=1) (by norm_num) _)
  rw [hausdorffMeasure_real,ENNReal.rpow_one,Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_singular_points_have_finite_length_graph_neighborhoods
