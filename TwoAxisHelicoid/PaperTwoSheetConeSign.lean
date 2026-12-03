import TwoAxisHelicoid.PaperPhysicalTwistingLogCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology

/-- Two connected sheets suffice to assign a single Gauss sign to all
sheet points on the upper side of the physical height plane. The two sheets
may have either handedness. Only one lower point is needed. -/
theorem two_sheets_fix_upper_normal_sign {T M : Type*} [TopologicalSpace T]
    {D : Set T} (pd : IsPreconnected D) (Q : Bool → T → M) (y n : M → ℝ)
    (cy : ∀ i, ContinuousOn (y ∘ Q i) D) (cn : ∀ i, ContinuousOn (n ∘ Q i) D)
    (yn : ∀ i z, z ∈ D → y (Q i z) ≠ 0) (nn : ∀ i z, z ∈ D → n (Q i z) ≠ 0)
    (low : ∃ i z, z ∈ D ∧ y (Q i z) < 0) :
    ∃ sign : ℝ, (sign=1 ∨ sign=(-1)) ∧ ∀ i z, z ∈ D → 0 < y (Q i z) → 0 < sign*n (Q i z) := by
  obtain ⟨i,p,hp,neg⟩ := low
  have below : ∀ z ∈ D, y (Q i z) < 0 := by
    rcases pd.mapsTo_Ioi_or_Iio (cy i) (yn i) with up|dn
    · exact (neg.not_gt (up hp)).elim
    · exact fun z hz => dn hz
  have other (j : Bool) (z : T) (hz : z ∈ D) (pos : 0 < y (Q j z)) : j = !i := by
    have ne : j ≠ i := by rintro rfl; exact pos.not_gt (below z hz)
    cases j <;> cases i <;> simp_all
  rcases pd.mapsTo_Ioi_or_Iio (cn (!i)) (nn (!i)) with pos|neg
  · refine ⟨1,Or.inl rfl,?_⟩
    intro j z hz up
    rw [other j z hz up,one_mul]
    exact pos hz
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro j z hz up
    rw [other j z hz up,neg_one_mul,neg_pos]
    exact neg hz

/-- If the region outside a linearly widening cone belongs to the two
sheets, all upper-half-plane points with the other sign lie inside the cone. -/
theorem upper_wrong_sign_in_physical_cone {T M : Type*} [TopologicalSpace T]
    {D : Set T} (pd : IsPreconnected D) (Q : Bool → T → M) (y n h radius : M → ℝ)
    (cy : ∀ i, ContinuousOn (y ∘ Q i) D) (cn : ∀ i, ContinuousOn (n ∘ Q i) D)
    (yn : ∀ i z, z ∈ D → y (Q i z) ≠ 0) (nn : ∀ i z, z ∈ D → n (Q i z) ≠ 0)
    (low : ∃ i z, z ∈ D ∧ y (Q i z) < 0) (atEnd : Filter M) (a b : ℝ)
    (cover : ∀ᶠ x in atEnd, a+b*|h x| < radius x → ∃ i z, z ∈ D ∧ Q i z=x) :
    ∃ sign : ℝ, (sign=1 ∨ sign=(-1)) ∧
      ∀ᶠ x in atEnd, 0 < y x → sign*n x ≤ 0 → radius x ≤ a+b*|h x| := by
  obtain ⟨s,pm,side⟩ := two_sheets_fix_upper_normal_sign pd Q y n cy cn yn nn low
  refine ⟨s,pm,?_⟩
  filter_upwards [cover] with x forced
  intro up bad
  by_contra! far
  obtain ⟨i,z,hz,rfl⟩ := forced far
  exact bad.not_gt (side i z hz up)

end TwoAxisHelicoid.Paper
