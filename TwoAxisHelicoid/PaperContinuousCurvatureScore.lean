import TwoAxisHelicoid.PaperBlowdownCurvatureSupremum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Tactic.Positivity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E]

/-- The probe sees curvature only near the given physical marker at scale t.
The common 1/t factor in rescaled curvatures can be inserted after taking
the supremum, so no singular value at t=0 is required. -/
def blowdownCurvatureWeight (X : P → E) (κ : P → ℝ) (v : E) (r t : ℝ) (p : P) : ℝ :=
  max 0 (r-dist (t • X p) v) * max 0 (κ p)

def blowdownCurvatureScore (X : P → E) (κ : P → ℝ) (v : E) (r t : ℝ) : ℝ :=
  sSup (range (blowdownCurvatureWeight X κ v r t))

theorem proper_scale_curvature_score [Nonempty P] (X : P → E) (proper : IsProperMap X)
    {κ : P → ℝ} (ck : Continuous κ) (v : E) (r : ℝ) {t : ℝ} (tp : 0 < t) :
    BddAbove (range (blowdownCurvatureWeight X κ v r t)) ∧
      ContinuousAt (blowdownCurvatureScore X κ v r) t := by
  let f := blowdownCurvatureWeight X κ v r
  have joint : Continuous (Function.uncurry f) := by
    change Continuous (fun q : ℝ × P => max 0 (r-dist (q.1 • X q.2) v) * max 0 (κ q.2))
    fun_prop (disch := first | exact proper.continuous | exact ck)
  have pos (s : ℝ) (p : P) : 0 ≤ f s p := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  let R := (r+‖v‖)/(t/2)
  let q : P := Classical.choice ‹Nonempty P›
  let K := insert q (X ⁻¹' closedBall (0:E) R)
  have kc : IsCompact K := (proper.isCompact_preimage (isCompact_closedBall _ _)).insert q
  have kn : K.Nonempty := ⟨q,mem_insert _ _⟩
  have cut : ∀ᶠ s in 𝓝 t, ∀ p∉K, f s p=0 := by
    filter_upwards [lt_mem_nhds (show t/2 < t by linarith)] with s hs
    intro p hp
    have out : X p ∉ closedBall (0:E) R := fun hin => hp (Or.inr hin)
    have big : R < ‖X p‖ := lt_of_not_ge (fun h => out (by simpa only [mem_closedBall,dist_zero_right] using h))
    have lower : r + ‖v‖ < (t/2)*‖X p‖ := by
      have h := (div_lt_iff₀ (by linarith : 0<t/2)).mp big
      linarith
    have triangle : ‖s • X p‖ ≤ dist (s • X p) v + ‖v‖ := by
      simpa only [dist_zero_right] using dist_triangle (s • X p) v 0
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)] at triangle
    have fd : r ≤ dist (s • X p) v := by
      linarith [mul_le_mul_of_nonneg_right hs.le (norm_nonneg (X p))]
    change max 0 (r-dist (s • X p) v) * max 0 (κ p)=0
    rw [max_eq_left (sub_nonpos.mpr fd),zero_mul]
  exact continuous_sup_of_locally_uniform_compact_cutoff joint pos t kc kn cut

end TwoAxisHelicoid.Paper
