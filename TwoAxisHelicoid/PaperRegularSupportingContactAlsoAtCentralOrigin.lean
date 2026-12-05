import TwoAxisHelicoid.PaperPhysicalAreaGapHasRegularSupportingContact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Closed countable singular contacts have an isolated point, which the
one-sided logarithmic barrier excludes even at the spatial origin. -/
theorem BlowdownRegularAtlas.exists_regular_contact_on_any_countable_supporting_slice
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (xr : x ∈ L \ S) {t : ℝ}
    (above : ∀ y ∈ A.leaf x, t < inner ℝ n y)
    (slice : (S ∩ {z : E3 | inner ℝ n z = t}).Countable)
    (touch : ∃ p ∈ closure (A.leaf x), inner ℝ n p = t)
    (away : ∀ p ∈ closure (A.leaf x), inner ℝ n p = t →
      ∀ᶠ y in 𝓝 p, y ∈ closure (A.leaf x) → inner ℝ n y ≠ t → y ∈ A.leaf x) :
    ∃ p ∈ closure (A.leaf x), p ∉ S ∧ inner ℝ n p = t := by
  by_contra no
  let K := closure (A.leaf x) ∩ {z : E3 | inner ℝ n z = t}
  have closed : IsClosed K := isClosed_closure.inter (isClosed_eq (innerSL ℝ n).continuous continuous_const)
  have cnt : K.Countable := by
    apply slice.mono
    intro z hz
    refine ⟨?_,hz.2⟩
    by_contra ns
    exact no ⟨z,hz.1,ns,hz.2⟩
  obtain ⟨p,pc,pt⟩ := touch
  obtain ⟨v,⟨vk,_⟩,only⟩ := countable_closed_contacts_have_isolated_points_in_open_sets
    closed cnt isOpen_univ ⟨p,⟨pc,pt⟩,mem_univ p⟩
  apply A.no_isolated_supporting_height_contact xr vk.1 n
  · intro y hy
    exact vk.2.symm ▸ above y hy
  · filter_upwards [only,away v vk.1 vk.2] with y iso belongs yc yn
    exact belongs yc (fun ht => yn (iso ⟨yc,ht⟩))

/-- A gap free of actual concentration and curvature singularities spreads
any supporting-plane contact, even a central one, to the full plane. -/
theorem raw_regular_slab_contact_spreads_over_entire_lower_plane
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {x n : E3} (xr : x ∈ L \ S) (unit : ‖n‖ = 1) {t : ℝ}
    (above : ∀ y ∈ A.leaf x, t < inner ℝ n y)
    (slice : (S ∩ {z : E3 | inner ℝ n z = t}).Countable)
    (touch : ∃ p ∈ closure (A.leaf x), inner ℝ n p = t)
    (gap : ∀ y : E3, t < inner ℝ n y → inner ℝ n y < inner ℝ n x →
      y ∉ S ∧ y ∉ areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ)) :
    {z : E3 | inner ℝ n z = t} ⊆ closure (A.leaf x) := by
  have onSide : closure (A.leaf x) ⊆ {y : E3 | t ≤ inner ℝ n y} :=
    closure_minimal (fun y hy => (above y hy).le)
      (isClosed_le continuous_const (innerSL ℝ n).continuous)
  have touchReg := A.exists_regular_contact_on_any_countable_supporting_slice xr above slice touch (by
    intro p _ pt
    have lt : inner ℝ n p < inner ℝ n x := pt.symm ▸ above x (A.mem_leaf_self x)
    have below : ∀ᶠ y in 𝓝 p, inner ℝ n y < inner ℝ n x :=
      (innerSL ℝ n).continuous.continuousAt.eventually_lt_const lt
    filter_upwards [below] with y ltY cy neq
    obtain ⟨off,noMass⟩ := gap y (lt_of_le_of_ne (onSide cy) (Ne.symm neq)) ltY
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cy off noMass)
  have rs : ({z : E3 | inner ℝ z n = t} ∩ S).Countable := by
    simpa only [real_inner_comm _ n,Set.inter_comm] using slice
  obtain ⟨q,qc,qs,qt⟩ := touchReg
  have inclusion := A.one_sided_leaf_closure_contains_supporting_plane finer regular hits outside xr unit
    (fun y hy => (real_inner_comm n y) ▸ (above y hy).le) rs ⟨q,qc,qs,(real_inner_comm _ _).trans qt⟩
  have smallDim := (raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  intro v hv
  rw [←(isClosed_closure (s := A.leaf x)).closure_eq,Metric.mem_closure_iff]
  intro ρ rp
  obtain ⟨w,ht,hd,off⟩ := physical_planar_ball_has_point_off_one_dimensional_set smallDim unit v rp
  exact ⟨w,inclusion ⟨ht.trans ((real_inner_comm _ _).trans hv),off⟩,by rwa [dist_comm]⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_regular_slab_contact_spreads_over_entire_lower_plane
