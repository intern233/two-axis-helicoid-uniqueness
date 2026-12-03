import TwoAxisHelicoid.PaperRawLogSheetSignedTails
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ContDiff

/-- Every full angular circle in the universal cover attains all real
heights, and the buffered seam escapes at both ends. Only the physical
sheet inclusion, smoothness, and ordering of its consecutive turns are
used. -/
theorem raw_full_log_sheet_vertical_range {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) (a : ℝ) {u : ℂ → ℝ}
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (onSurface : ∀ z:ℂ,a<z.re → coordinateToEuclidean (logarithmicGraph u z)∈M)
    (sep : (∀ z:ℂ, a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ, a<z.re → u (z+logarithmicGraphStep)<u z)) :
    (∀ r:ℝ, 0≤r → Surjective (fun t:ℝ => u ((⟨r,t⟩:ℂ)+((a+1:ℝ):ℂ)))) ∧
    ∀ B:ℝ, ∃ T:ℝ, ∀ t:ℝ,T < |t| → B≤|u ((⟨0,t⟩:ℂ)+((a+1:ℝ):ℂ))| := by
  obtain ⟨s,sign,escape⟩ := raw_log_sheet_opposite_height_tails hM a smooth onSurface sep
  constructor
  · intro r rn k
    let v := fun t:ℝ => u ((⟨r,t⟩:ℂ)+((a+1:ℝ):ℂ))
    have cont : Continuous v := by
      apply continuous_iff_continuousAt.mpr
      intro t
      let p := fun t:ℝ => Complex.equivRealProdCLM.symm (r,t)+((a+1:ℝ):ℂ)
      have cp : Continuous p := (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).add continuous_const
      have inside : a<(p t).re := by change a<r+(a+1); linarith
      exact ContinuousAt.comp (f:=p) (g:=u) (x:=t) (smooth _ inside).continuousAt cp.continuousAt
    obtain ⟨C,_,tail⟩ := escape r rn (|k|+1)
    have hi := (tail (⟨r,C+1⟩:ℂ) rn le_rfl).1 (lt_add_one C)
    have lo := (tail (⟨r,-(C+1)⟩:ℂ) rn le_rfl).2 (show -(C+1)< -C by linarith)
    change |k|+1 < s*v (C+1) at hi
    change s*v (-(C+1)) < -(|k|+1) at lo
    rcases sign with rfl|rfl
    · simp only [one_mul] at hi lo
      exact intermediate_value_univ (-(C+1)) (C+1) cont (by constructor <;> linarith [le_abs_self k,neg_le_abs k])
    · simp only [neg_one_mul] at hi lo
      exact intermediate_value_univ (C+1) (-(C+1)) cont (by constructor <;> linarith [le_abs_self k,neg_le_abs k])
  · intro B
    obtain ⟨T,bound⟩ := (raw_full_log_sheet_escapes_in_height hM a smooth onSurface sep).2 0 B
    refine ⟨T,?_⟩
    intro t ht
    by_contra! less
    exact ht.not_ge (bound ⟨⟨0,t⟩,le_rfl⟩ le_rfl less.le)

end TwoAxisHelicoid.Paper
