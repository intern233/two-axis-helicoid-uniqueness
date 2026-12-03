import TwoAxisHelicoid.PaperPhysicalVerticalHeightRange
import TwoAxisHelicoid.PaperAngularNonconstancy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- The physical full-sheet and monotone real height supply the upper
and lower seam escape, every-height range, and angular ordering required
by the conformal-height argument, with an arbitrary real shift of the
primitive. -/
theorem raw_graph_complex_height_profiles {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) (a d : ℝ) {u : ℂ → ℝ} {W:ℂ→ℂ}
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (onSurface : ∀ z:ℂ,a<z.re → coordinateToEuclidean (logarithmicGraph u z)∈M)
    (order : (∀ x:ℝ,a<x → StrictMono (fun t:ℝ => u ⟨x,t⟩)) ∨
      (∀ x:ℝ,a<x → StrictAnti (fun t:ℝ => u ⟨x,t⟩)))
    (height : ∀ z:ℂ,a<z.re → (W z).re=u z+d) :
    let F := fun z:ℂ => W (z+((a+1:ℝ):ℂ))
    ((∀ x:ℝ,0≤x → StrictMono (fun t:ℝ => (F ⟨x,t⟩).re)) ∨
      (∀ x:ℝ,0≤x → StrictAnti (fun t:ℝ => (F ⟨x,t⟩).re))) ∧
      (∀ x:ℝ,0≤x → Surjective (fun t:ℝ => (F ⟨x,t⟩).re)) ∧
      (∀ B:ℝ, ∃ T:ℝ, ∀ t:ℝ,T < |t| → B≤|(F ⟨0,t⟩).re|) ∧
      ∀ z:ℂ,a<z.re → ¬(W =ᶠ[𝓝 z] fun _ => W z) := by
  intro F
  let shift := ((a+1:ℝ):ℂ)
  have hshift (r t:ℝ) : (⟨r,t⟩:ℂ)+shift=⟨r+(a+1),t⟩ := by
    apply Complex.ext <;> simp [shift]
  have cap (r t:ℝ) (rp:0≤r) : (F ⟨r,t⟩).re=u ((⟨r,t⟩:ℂ)+shift)+d := by
    apply height
    change a<r+(a+1)
    linarith
  have normed (r t:ℝ) (rp:0≤r) : (F ⟨r,t⟩).re=u ⟨r+(a+1),t⟩+d := by rw [cap r t rp,hshift]
  obtain ⟨range,edge⟩ := raw_full_log_sheet_vertical_range hM a smooth onSurface (angular_order_gives_turn_order order)
  refine ⟨?_,?_,?_,?_⟩
  · rcases order with inc|dec
    · left
      intro r rp x y lt
      change (F ⟨r,x⟩).re < (F ⟨r,y⟩).re
      rw [normed _ _ rp,normed _ _ rp]
      exact add_lt_add_of_lt_of_le (inc (r+(a+1)) (by linarith) lt) le_rfl
    · right
      intro r rp x y lt
      change (F ⟨r,y⟩).re < (F ⟨r,x⟩).re
      rw [normed _ _ rp,normed _ _ rp]
      exact add_lt_add_of_lt_of_le (dec (r+(a+1)) (by linarith) lt) le_rfl
  · intro r rp k
    obtain ⟨t,ht⟩ := range r rp (k-d)
    refine ⟨t,?_⟩
    change (F ⟨r,t⟩).re=k
    rw [cap r t rp,show u ((⟨r,t⟩:ℂ)+shift)=k-d from ht]
    ring
  · intro B
    obtain ⟨T,up⟩ := edge (B+|d|)
    refine ⟨T,?_⟩
    intro t ht
    have h := up t ht
    rw [cap 0 t le_rfl]
    have abs : |u ((⟨0,t⟩:ℂ)+shift)| ≤ |u ((⟨0,t⟩:ℂ)+shift)+d|+|d| := by
      simpa only [add_sub_cancel_right] using abs_sub (u ((⟨0,t⟩:ℂ)+shift)+d) d
    change B+|d| ≤ |u ((⟨0,t⟩:ℂ)+shift)| at h
    linarith
  · intro z hz
    apply not_locally_constant_of_angular_injection
    intro s t ht
    have eq : u ⟨z.re,s⟩=u ⟨z.re,t⟩ := by
      have hs := height (⟨z.re,s⟩:ℂ) hz
      have h1 := height (⟨z.re,t⟩:ℂ) hz
      change (W ⟨z.re,s⟩).re=(W ⟨z.re,t⟩).re at ht
      linarith
    rcases order with h|h
    · exact (h _ hz).injective eq
    · exact (h _ hz).injective eq

end TwoAxisHelicoid.Paper
