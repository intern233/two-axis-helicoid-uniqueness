import TwoAxisHelicoid.PaperTwistingSheetHeightInjection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology NNReal

private theorem continuous_injective_ray_side {v : ℝ≥0 → ℝ} (hv : Continuous v)
    (inj : Function.Injective v) :
    (∀ r, v r ≤ v 0) ∨ ∀ r, v 0 ≤ v r := by
  by_cases left : ∀ r, v r ≤ v 0
  · exact Or.inl left
  right
  push Not at left
  obtain ⟨s,up⟩ := left
  intro r
  by_contra! down
  have sr : 0 < s := lt_of_le_of_ne (bot_le : (0:ℝ≥0) ≤ _) (fun z => by subst s; exact up.false)
  have rr : 0 < r := lt_of_le_of_ne (bot_le : (0:ℝ≥0) ≤ _) (fun z => by subst r; exact down.false)
  obtain ⟨t,inside,eq⟩ := isPreconnected_Ioi.intermediate_value₂
    (show r ∈ Ioi (0:ℝ≥0) from rr) (show s ∈ Ioi (0:ℝ≥0) from sr)
    hv.continuousOn (continuousOn_const (c:=v 0)) down.le up.le
  exact (show 0 < t from inside).ne' (inj eq)

/-- On a strictly turning closed half-plane sheet each physical height level
is a ray. Its conjugate coordinate is bounded on one side by its actual
boundary value, with the side derived from the local geometry. -/
theorem twisting_sheet_level_imaginary_side (Z : ℝ≥0 × ℝ → ℂ)
    (cz : Continuous Z) (iz : Function.Injective Z)
    (mono : ∀ x, StrictMono (fun θ => (Z (x,θ)).re))
    (onto : ∀ x, Function.Surjective (fun θ => (Z (x,θ)).re)) (c : ℝ) :
    (∃ C : ℝ, ∀ q, (Z q).re = c → (Z q).im ≤ C) ∨
    (∃ C : ℝ, ∀ q, (Z q).re = c → C ≤ (Z q).im) := by
  obtain ⟨θ,ct,same⟩ := continuous_twisting_level_angle (continuous_re.comp cz) mono onto c
  let j := fun r : ℝ≥0 => (r,θ r)
  let v := fun r : ℝ≥0 => (Z (j r)).im
  have cv : Continuous v := continuous_im.comp (cz.comp (continuous_id.prodMk ct))
  have inj : Function.Injective v := by
    intro r s eq
    have e := iz (Complex.ext ((same r).trans (same s).symm) eq)
    exact congrArg Prod.fst e
  have identified (q : ℝ≥0 × ℝ) (h : (Z q).re = c) : j q.1 = q :=
    Prod.ext rfl ((mono q.1).injective ((same q.1).trans h.symm))
  rcases continuous_injective_ray_side cv inj with low|high
  · exact Or.inl ⟨v 0,fun q h => by simpa only [v,identified q h] using low q.1⟩
  · exact Or.inr ⟨v 0,fun q h => by simpa only [v,identified q h] using high q.1⟩

/-- The two orientations of angular spiraling give the same one-sidedness conclusion. -/
theorem twisting_sheet_level_side_both_orientations (Z : ℝ≥0 × ℝ → ℂ)
    (cz : Continuous Z) (iz : Function.Injective Z)
    (turn : (∀ x, StrictMono (fun θ => (Z (x,θ)).re)) ∨
      (∀ x, StrictAnti (fun θ => (Z (x,θ)).re)))
    (onto : ∀ x, Function.Surjective (fun θ => (Z (x,θ)).re)) (c : ℝ) :
    (∃ C : ℝ, ∀ q, (Z q).re = c → (Z q).im ≤ C) ∨
    (∃ C : ℝ, ∀ q, (Z q).re = c → C ≤ (Z q).im) := by
  rcases turn with up|down
  · exact twisting_sheet_level_imaginary_side Z cz iz up onto c
  let flip := fun p : ℝ≥0 × ℝ => (p.1,-p.2)
  have cf : Continuous flip := continuous_fst.prodMk continuous_snd.neg
  have invol (p : ℝ≥0 × ℝ) : flip (flip p) = p := by simp [flip]
  have fi : Function.Injective flip := Function.LeftInverse.injective invol
  have increasing (x : ℝ≥0) : StrictMono (fun θ => ((Z ∘ flip) (x,θ)).re) :=
    fun _ _ h => down x (neg_lt_neg h)
  have full (x : ℝ≥0) : Function.Surjective (fun θ => ((Z ∘ flip) (x,θ)).re) := by
    intro k
    obtain ⟨t,ht⟩ := onto x k
    exact ⟨-t,by simpa [flip] using ht⟩
  rcases twisting_sheet_level_imaginary_side (Z ∘ flip) (cz.comp cf) (iz.comp fi) increasing full c
    with ⟨a,h⟩|⟨a,h⟩
  · exact Or.inl ⟨a,fun p eq => by simpa only [Function.comp_apply,invol] using h (flip p) (by simpa only [Function.comp_apply,invol] using eq)⟩
  · exact Or.inr ⟨a,fun p eq => by simpa only [Function.comp_apply,invol] using h (flip p) (by simpa only [Function.comp_apply,invol] using eq)⟩

end TwoAxisHelicoid.Paper
