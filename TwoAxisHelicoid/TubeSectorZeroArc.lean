import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue


/-!
# Osserman step 2, analytic core: a simple zero of the leading profile persists as an arc

In the root coordinate `λ = t e^{iθ}` at a true branch point, the height difference of the two
preimages `ζ⁻¹(λ)` and `ζ⁻¹(ωλ)` has the expansion

`D(t e^{iθ}) / tⁿ = a(θ) + O(t)`, with `a(θ) = Re(c (1 − ωⁿ) e^{inθ})`

(`branch_double_points` proves this in C⁰). The profile `a` has 2n simple zeros, at which
`|a'| = n |c (1 − ωⁿ)| > 0`. If the expansion also holds in C¹ in `θ` (the "C¹ control of
`h ∘ ζ⁻¹`" still to be proved from the branch normal form), each simple zero continues as a
continuous arc `θ(t)` of zeros of `D`. These arcs are Osserman's double curves.

`perturbed_simple_zero_arc` is the real-variable statement behind the "IFT on sectors"
step. It needs no geometry: the zero is unique in the sector, and continuity follows from
uniqueness by the usual sign argument.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- **A simple zero of the leading profile continues as a unique continuous arc of zeros.** -/
theorem perturbed_simple_zero_arc {f : ℝ → ℝ → ℝ} {a a' : ℝ → ℝ} {θ₁ η α C t₀ : ℝ}
    (positiveη : 0 < η) (positiveα : 0 < α) (nonnegativeC : 0 ≤ C) (positiveT₀ : 0 < t₀)
    (zero : a θ₁ = 0)
    (profileDeriv : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), HasDerivAt a (a' θ) θ)
    (steep : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), α ≤ a' θ)
    (close : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), |f t θ - a θ| ≤ C * t)
    (derivative : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ∃ d, HasDerivAt (f t) d θ ∧ |d - a' θ| ≤ C * t)
    (jointly : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ContinuousWithinAt (fun p : ℝ × ℝ => f p.1 p.2) (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ)) :
    ∃ t₁ > 0, t₁ ≤ t₀ ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioc 0 t₁) ∧ ∀ t ∈ Ioc 0 t₁,
      θ t ∈ Ioo (θ₁ - η) (θ₁ + η) ∧ f t (θ t) = 0 ∧
      ∀ φ ∈ Icc (θ₁ - η) (θ₁ + η), f t φ = 0 → φ = θ t := by
  set I := Icc (θ₁ - η) (θ₁ + η) with hI
  have convexI : Convex ℝ I := convex_Icc _ _
  have left : θ₁ - η ∈ I := ⟨le_refl _, by linarith⟩
  have right : θ₁ + η ∈ I := ⟨by linarith, le_refl _⟩
  have center : θ₁ ∈ I := ⟨by linarith, by linarith⟩
  -- The profile is at least `αη` at the right end and at most `-αη` at the left end.
  have profileContinuous : ContinuousOn a I := fun θ hθ =>
    (profileDeriv θ hθ).continuousAt.continuousWithinAt
  have profileGrowth : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → α * (y - x) ≤ a y - a x := by
    apply convexI.mul_sub_le_image_sub_of_le_deriv profileContinuous
    · intro θ hθ
      exact (profileDeriv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt
    · intro θ hθ
      rw [(profileDeriv θ (interior_subset hθ)).deriv]
      exact steep θ (interior_subset hθ)
  have aRight : α * η ≤ a (θ₁ + η) := by
    have growth := profileGrowth θ₁ center (θ₁ + η) right (by linarith)
    rw [zero] at growth
    linarith
  have aLeft : a (θ₁ - η) ≤ -(α * η) := by
    have growth := profileGrowth (θ₁ - η) left θ₁ center (by linarith)
    rw [zero] at growth
    linarith
  -- Choose `t₁` so that the perturbation is at most half the profile's size and slope.
  set t₁ := min t₀ (min (α / (2 * (C + 1))) (α * η / (2 * (C + 1)))) with ht₁
  have positiveT₁ : 0 < t₁ := by
    have p₁ : 0 < α / (2 * (C + 1)) := by positivity
    have p₂ : 0 < α * η / (2 * (C + 1)) := by positivity
    exact lt_min positiveT₀ (lt_min p₁ p₂)
  have t₁t₀ : t₁ ≤ t₀ := min_le_left _ _
  have smallSlope : ∀ t ∈ Ioc 0 t₁, C * t ≤ α / 2 := by
    intro t ht
    have bound : t ≤ α / (2 * (C + 1)) := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have positiveD : 0 < 2 * (C + 1) := by positivity
    have scaled : t * (2 * (C + 1)) ≤ α := (le_div_iff₀ positiveD).mp bound
    nlinarith [ht.1]
  have smallValue : ∀ t ∈ Ioc 0 t₁, C * t ≤ α * η / 2 := by
    intro t ht
    have bound : t ≤ α * η / (2 * (C + 1)) :=
      ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have positiveD : 0 < 2 * (C + 1) := by positivity
    have scaled : t * (2 * (C + 1)) ≤ α * η := (le_div_iff₀ positiveD).mp bound
    nlinarith [ht.1]
  have inner : ∀ t ∈ Ioc 0 t₁, t ∈ Ioc 0 t₀ := fun t ht => ⟨ht.1, ht.2.trans t₁t₀⟩
  -- For each small `t`, `f t` is strictly increasing on `I`, negative at the left end and
  -- positive at the right end.
  have strictly : ∀ t ∈ Ioc 0 t₁, StrictMonoOn (f t) I := by
    intro t ht
    have positiveSlope : ∀ θ ∈ I, ∃ d, HasDerivAt (f t) d θ ∧ 0 < d := by
      intro θ hθ
      obtain ⟨d, hd, near⟩ := derivative t (inner t ht) θ hθ
      refine ⟨d, hd, ?_⟩
      have := steep θ hθ
      have := smallSlope t ht
      rw [abs_le] at near
      linarith
    have continuousF : ContinuousOn (f t) I := fun θ hθ => by
      obtain ⟨d, hd, -⟩ := positiveSlope θ hθ
      exact hd.continuousAt.continuousWithinAt
    apply strictMonoOn_of_deriv_pos convexI continuousF
    intro θ hθ
    obtain ⟨d, hd, positive⟩ := positiveSlope θ (interior_subset hθ)
    rw [hd.deriv]
    exact positive
  have negativeLeft : ∀ t ∈ Ioc 0 t₁, f t (θ₁ - η) < 0 := by
    intro t ht
    have near := close t (inner t ht) (θ₁ - η) left
    have := smallValue t ht
    rw [abs_le] at near
    nlinarith
  have positiveRight : ∀ t ∈ Ioc 0 t₁, 0 < f t (θ₁ + η) := by
    intro t ht
    have near := close t (inner t ht) (θ₁ + η) right
    have := smallValue t ht
    rw [abs_le] at near
    nlinarith
  have existsZero : ∀ t, ∃ θ : ℝ, t ∈ Ioc 0 t₁ →
      θ ∈ Ioo (θ₁ - η) (θ₁ + η) ∧ f t θ = 0 := by
    intro t
    by_cases ht : t ∈ Ioc 0 t₁
    · have continuousF : ContinuousOn (f t) I := fun θ hθ => by
        obtain ⟨d, hd, -⟩ := derivative t (inner t ht) θ hθ
        exact hd.continuousAt.continuousWithinAt
      obtain ⟨θ, hθ, value⟩ := intermediate_value_Icc (by linarith : θ₁ - η ≤ θ₁ + η)
        continuousF ⟨(negativeLeft t ht).le, (positiveRight t ht).le⟩
      refine ⟨θ, fun _ => ⟨⟨?_, ?_⟩, value⟩⟩
      · rcases eq_or_lt_of_le hθ.1 with equal | lt
        · rw [← equal] at value
          exact absurd value (negativeLeft t ht).ne
        · exact lt
      · rcases eq_or_lt_of_le hθ.2 with equal | lt
        · rw [equal] at value
          exact absurd value (positiveRight t ht).ne'
        · exact lt
    · exact ⟨θ₁, fun h => absurd h ht⟩
  choose θ hθ using existsZero
  have unique : ∀ t ∈ Ioc 0 t₁, ∀ φ ∈ I, f t φ = 0 → φ = θ t := by
    intro t ht φ hφ value
    have member := (hθ t ht).1
    exact (strictly t ht).injOn hφ (Ioo_subset_Icc_self member) (value.trans (hθ t ht).2.symm)
  refine ⟨t₁, positiveT₁, t₁t₀, θ, ?_, fun t ht => ⟨(hθ t ht).1, (hθ t ht).2, unique t ht⟩⟩
  -- Continuity: the sign pattern around `θ t` persists for nearby parameters.
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨lowθ, highθ⟩ := (hθ t ht).1
  set ε' := min (ε / 2) (min ((θ t - (θ₁ - η)) / 2) (((θ₁ + η) - θ t) / 2)) with hε'
  have positiveε' : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have ε'ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ε'low : ε' ≤ (θ t - (θ₁ - η)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ε'high : ε' ≤ ((θ₁ + η) - θ t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have minus : θ t - ε' ∈ I := ⟨by linarith, by linarith⟩
  have plus : θ t + ε' ∈ I := ⟨by linarith, by linarith⟩
  have thetaI : θ t ∈ I := Ioo_subset_Icc_self (hθ t ht).1
  have belowZero : f t (θ t - ε') < 0 := by
    have := (strictly t ht) minus thetaI (by linarith)
    rwa [(hθ t ht).2] at this
  have aboveZero : 0 < f t (θ t + ε') := by
    have := (strictly t ht) thetaI plus (by linarith)
    rwa [(hθ t ht).2] at this
  -- Continuity of `f` in `t` at the two fixed angles.
  have along : ∀ φ ∈ I, ContinuousWithinAt (fun s => f s φ) (Ioc 0 t₁) t := by
    intro φ hφ
    have joint := jointly t (inner t ht) φ hφ
    have path : ContinuousWithinAt (fun s : ℝ => (s, φ)) (Ioc 0 t₁) t :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    exact ContinuousWithinAt.comp (f := fun s : ℝ => (s, φ)) (x := t) joint path
      (fun s hs => ⟨inner s hs, hφ⟩)
  have eventuallyBelow : ∀ᶠ s in 𝓝[Ioc 0 t₁] t, f s (θ t - ε') < 0 :=
    (along _ minus).eventually (gt_mem_nhds belowZero)
  have eventuallyAbove : ∀ᶠ s in 𝓝[Ioc 0 t₁] t, 0 < f s (θ t + ε') :=
    (along _ plus).eventually (lt_mem_nhds aboveZero)
  obtain ⟨δ₁, hδ₁, ball₁⟩ := Metric.mem_nhdsWithin_iff.mp eventuallyBelow
  obtain ⟨δ₂, hδ₂, ball₂⟩ := Metric.mem_nhdsWithin_iff.mp eventuallyAbove
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s hs distance
  have d₁ : s ∈ ball t δ₁ := lt_of_lt_of_le distance (min_le_left _ _)
  have d₂ : s ∈ ball t δ₂ := lt_of_lt_of_le distance (min_le_right _ _)
  have b : f s (θ t - ε') < 0 := ball₁ ⟨d₁, hs⟩
  have c : 0 < f s (θ t + ε') := ball₂ ⟨d₂, hs⟩
  obtain ⟨member, value⟩ := hθ s hs
  have memberI : θ s ∈ I := Ioo_subset_Icc_self member
  have lowerBound : θ t - ε' < θ s := by
    by_contra not
    push Not at not
    rcases eq_or_lt_of_le not with equal | lt
    · rw [equal] at value
      linarith
    · have := (strictly s hs) memberI minus lt
      linarith
  have upperBound : θ s < θ t + ε' := by
    by_contra not
    push Not at not
    rcases eq_or_lt_of_le not with equal | lt
    · rw [← equal] at value
      linarith
    · have := (strictly s hs) plus memberI lt
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.perturbed_simple_zero_arc
