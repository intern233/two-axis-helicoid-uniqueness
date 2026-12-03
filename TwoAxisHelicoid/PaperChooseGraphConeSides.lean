import TwoAxisHelicoid.PaperTwoSheetConeSign
import TwoAxisHelicoid.PaperActualLogGraphNormalSign

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- Choose the height half-plane opposite the first sheet. Only the other
sheet can then occur, and its assigned vertical normal has one fixed sign.
No orientation, distinctness, or witnesses of either height side are inputs. -/
theorem two_sheets_choose_height_and_gauss_sides {T M : Type*} [TopologicalSpace T]
    {D : Set T} (pd : IsPreconnected D) (Q : Bool → T → M) (y n : M → ℝ)
    (cy : ContinuousOn (y ∘ Q false) D) (cn : ContinuousOn (n ∘ Q true) D)
    (yn : ∀ z ∈ D, y (Q false z) ≠ 0) (nn : ∀ z ∈ D, n (Q true z) ≠ 0) :
    ∃ a b : ℝ, (a=1 ∨ a=(-1)) ∧ (b=1 ∨ b=(-1)) ∧
      ∀ i z, z ∈ D → 0 < a*y (Q i z) → 0 < b*n (Q i z) := by
  have pick (f : T → ℝ) (ct : ContinuousOn f D) (notz : ∀ z ∈ D,f z ≠ 0) :
      ∃ b : ℝ, (b=1 ∨ b=(-1)) ∧ ∀ z ∈ D, 0 < b*f z := by
    rcases pd.mapsTo_Ioi_or_Iio ct notz with plus|minus
    · exact ⟨1,Or.inl rfl,fun z hz => by rw [one_mul]; exact plus hz⟩
    · exact ⟨-1,Or.inr rfl,fun z hz => by rw [neg_one_mul,neg_pos]; exact minus hz⟩
  obtain ⟨a,ap,ad⟩ := pick _ cy yn
  obtain ⟨b,bp,bd⟩ := pick _ cn nn
  refine ⟨-a,b,?_,bp,?_⟩
  · rcases ap with rfl|rfl <;> norm_num
  · intro i z hz h
    cases i with
    | false =>
      have d : 0 < a*y (Q false z) := ad z hz
      rw [neg_mul,neg_pos] at h
      exact (d.not_gt h).elim
    | true => exact bd z hz

theorem two_exterior_sheets_confine_wrong_sign {T M : Type*} [TopologicalSpace T]
    {D : Set T} (pd : IsPreconnected D) (Q : Bool → T → M) (y n h radius : M → ℝ)
    (cy : ContinuousOn (y ∘ Q false) D) (cn : ContinuousOn (n ∘ Q true) D)
    (yn : ∀ z ∈ D, y (Q false z) ≠ 0) (nn : ∀ z ∈ D, n (Q true z) ≠ 0)
    (atEnd : Filter M) (A B : ℝ)
    (cover : ∀ᶠ x in atEnd, A+B*|h x| < radius x → ∃ i z, z ∈ D ∧ Q i z=x) :
    ∃ a b : ℝ, (a=1 ∨ a=(-1)) ∧ (b=1 ∨ b=(-1)) ∧
      ∀ᶠ x in atEnd, 0 < a*y x → b*n x ≤ 0 → radius x ≤ A+B*|h x| := by
  obtain ⟨a,b,ap,bp,sign⟩ := two_sheets_choose_height_and_gauss_sides pd Q y n cy cn yn nn
  refine ⟨a,b,ap,bp,?_⟩
  filter_upwards [cover] with x hx
  intro side bad
  by_contra! far
  obtain ⟨i,z,hz,rfl⟩ := hx far
  exact bad.not_gt (sign i z hz side)

end TwoAxisHelicoid.Paper
