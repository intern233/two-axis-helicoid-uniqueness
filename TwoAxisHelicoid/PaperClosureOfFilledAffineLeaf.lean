import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
import TwoAxisHelicoid.PaperRadialLeafAffinePlane
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace

/-- Actual filled points over the punctured affine plane force the Euclidean
closure of the original regular leaf to be exactly the whole plane. -/
theorem BlowdownRegularAtlas.regular_leaf_closure_of_punctured_plane_coverage
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (reg : x ∈ L \ S)
    (flat : ∀ q : RemovableLeafPoint (A.leaf x) S, inner ℝ n q.position = inner ℝ n x)
    (covers : ∀ y : E3, y ≠ 0 → inner ℝ n y = inner ℝ n x →
      ∃ q : RemovableLeafPoint (A.leaf x) S, q.position = y) :
    closure (A.leaf x) = {y : E3 | inner ℝ n y = inner ℝ n x} := by
  have inPlane (y : E3) (hy : y ∈ A.leaf x) : inner ℝ n y = inner ℝ n x :=
    flat ⟨y,Or.inl hy⟩
  have hit (y : E3) (nz : y ≠ 0) (hy : inner ℝ n y = inner ℝ n x) : y ∈ closure (A.leaf x) := by
    obtain ⟨q,rfl⟩ := covers y nz hy
    exact A.filled_leaf_position_mem_regular_closure q
  refine Subset.antisymm (closure_minimal inPlane (isClosed_eq (innerSL ℝ n).continuous continuous_const)) ?_
  intro y hy
  by_cases nz : y = 0
  · subst y
    have level : inner ℝ n x = 0 := by simpa using hy.symm
    obtain ⟨w,nonzero⟩ := A.regular_leaf_contains_nonzero_position reg
    have wp := (inPlane _ w.mem_leaf).trans level
    let f (k : ℕ) := (1 / ((k:ℝ)+1)) • w.position
    have cv : Tendsto f atTop (𝓝 (0:E3)) := by
      have tk : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_smul] using
        tk.smul (tendsto_const_nhds (x:=w.position))
    apply isClosed_closure.mem_of_tendsto cv
    apply Eventually.of_forall
    intro k
    apply hit
    · exact smul_ne_zero (by positivity : (1:ℝ)/((k:ℝ)+1) ≠ 0) nonzero
    · change inner ℝ n (_ • w.position) = _
      rw [real_inner_smul_right,wp,level,mul_zero]
  · exact hit y nz hy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.regular_leaf_closure_of_punctured_plane_coverage
