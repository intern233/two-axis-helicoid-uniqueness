import TwoAxisHelicoid.PaperRawLogSheetEscape
import TwoAxisHelicoid.PaperLogSheetSignedEscape

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- In the physical surface each compact radial band of a genuine smooth
separated multi-valued graph escapes in opposite vertical directions at
its two angular ends, uniformly on that band. The choice of sign depends
only on the ordering of two consecutive turns. -/
theorem raw_log_sheet_opposite_height_tails {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) (a : ℝ) {u : ℂ → ℝ}
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (onSurface : ∀ z:ℂ,a<z.re → coordinateToEuclidean (logarithmicGraph u z)∈M)
    (sep : (∀ z:ℂ, a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ, a<z.re → u (z+logarithmicGraphStep)<u z)) :
    ∃ s:ℝ, (s=1 ∨ s= -1) ∧ ∀ R:ℝ, 0≤R → ∀ H:ℝ, ∃ C:ℝ, 0≤C ∧
      ∀ z:ℂ, 0≤z.re → z.re≤R →
        (C<z.im → H<s*u (z+((a+1:ℝ):ℂ))) ∧ (z.im < -C → s*u (z+((a+1:ℝ):ℂ)) < -H) := by
  have absB := (raw_full_log_sheet_escapes_in_height hM a smooth onSurface sep).2
  obtain ⟨s,sign,t⟩ : ∃ s:ℝ, (s=1 ∨ s= -1) ∧ ∀ w:ℂ,a<w.re →
      s*u w<s*u (w+logarithmicGraphStep) := by
    rcases sep with h|h
    · exact ⟨1,Or.inl rfl,fun w hw => by simpa only [one_mul] using h w hw⟩
    · exact ⟨-1,Or.inr rfl,fun w hw => by simpa only [neg_one_mul] using neg_lt_neg (h w hw)⟩
  refine ⟨s,sign,?_⟩
  intro R rn H
  let d := 2*Real.pi
  let shift := ((a+1:ℝ):ℂ)
  let f := fun z:ℂ => s*u (z+shift)
  have inside (z:ℂ) (hz : 0≤z.re) : a<(z+shift).re := by
    simp only [shift,add_re,ofReal_re]
    linarith
  have cf : ContinuousOn f ({z:ℂ | 0≤z.re}∩{z:ℂ | z.re≤R}) := by
    intro z hz
    have add : ContinuousAt (fun w:ℂ => w+shift) z := continuousAt_id.add continuousAt_const
    have composite := ContinuousAt.comp (f:=fun w:ℂ => w+shift) (g:=u) (x:=z) (smooth _ (inside z hz.1)).continuousAt add
    exact ((continuousAt_const (y:=s)).mul composite).continuousWithinAt
  have step (n:ℤ) : f ((n:ℂ)*(d:ℂ)*I)<f (((n+1:ℤ):ℂ)*(d:ℂ)*I) := by
    let z := (n:ℂ)*(d:ℂ)*I
    have zz : 0≤z.re := by simp [z,mul_re,mul_im]
    have idn : (((n+1:ℤ):ℂ)*(d:ℂ)*I)+shift=(z+shift)+logarithmicGraphStep := by
      simp only [z,d,logarithmicGraphStep,Int.cast_add,Int.cast_one,ofReal_mul,ofReal_ofNat]
      ring
    change s*u (z+shift) < s*u ((((n+1:ℤ):ℂ)*(d:ℂ)*I)+shift)
    rw [idn]
    exact t (z+shift) (inside z zz)
  have bounded (B:ℝ) : ∃ C:ℝ, ∀ z:ℂ, 0≤z.re → z.re≤R → |f z|≤B → |z.im|≤C := by
    obtain ⟨C,c⟩ := absB R B
    refine ⟨C,?_⟩
    intro z hz zr b
    apply c ⟨z,hz⟩ zr
    change |u (z+shift)|≤B
    rcases sign with rfl|rfl
    · simpa only [f,one_mul] using b
    · simpa only [f,neg_one_mul,abs_neg] using b
  exact separated_height_escapes_on_log_band rn (show 0<d by dsimp [d]; positivity) cf step bounded H

end TwoAxisHelicoid.Paper
