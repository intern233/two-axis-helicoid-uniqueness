import TwoAxisHelicoid.PaperCountableSupportingContactGivesRegularPoint
import TwoAxisHelicoid.PaperBoundedAreaIsolatesActualLeaves
import TwoAxisHelicoid.PaperEveryNonzeroSingularityForcesPhysicalAreaConcentration
import TwoAxisHelicoid.PaperRegularPointsDenseInEveryPhysicalPlane
import TwoAxisHelicoid.PaperRawSingularSetCannotSupportTwoPlaneMaximumPrinciple
import TwoAxisHelicoid.PaperOneSidedLeafPlaneAccumulation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Even if the given first contact is singular, a genuine regular leaf
approaching a one-sided gap in physical area accumulates on the entire
supporting plane, including its singular points. -/
theorem raw_one_sided_area_gap_forces_entire_supporting_plane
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
    (touch : ∃ p ∈ closure (A.leaf x), p ≠ 0 ∧ inner ℝ n p = t)
    (gap : ∀ y : E3, t < inner ℝ n y → inner ℝ n y < inner ℝ n x →
      y ∉ areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ)) :
    {z : E3 | inner ℝ n z = t} ⊆ closure (A.leaf x) := by
  have onSide : closure (A.leaf x) ⊆ {y : E3 | t ≤ inner ℝ n y} :=
    closure_minimal (fun y hy => (above y hy).le)
      (isClosed_le continuous_const (innerSL ℝ n).continuous)
  have touchReg := A.exists_regular_supporting_contact_of_countable_slice xr above slice touch (by
    intro p _ pn pt
    have lt : inner ℝ n p < inner ℝ n x := pt.symm ▸ above x (A.mem_leaf_self x)
    have below : ∀ᶠ y in 𝓝 p, inner ℝ n y < inner ℝ n x :=
      (innerSL ℝ n).continuous.continuousAt.eventually_lt_const lt
    have avoid : ∀ᶠ y in 𝓝 p, y ≠ 0 := (isClosed_singleton (x := (0:E3))).isOpen_compl.mem_nhds pn
    filter_upwards [below,avoid] with y ltY live cy neq
    have noMass := gap y (lt_of_le_of_ne (onSide cy) (Ne.symm neq)) ltY
    have off : y ∉ S := by
      intro sy
      have full := raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks live (blowup y sy)
      exact noMass (fun V hV => (full V hV).mono_left finer)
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
#print axioms TwoAxisHelicoid.Paper.raw_one_sided_area_gap_forces_entire_supporting_plane
