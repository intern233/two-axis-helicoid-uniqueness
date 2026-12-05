import TwoAxisHelicoid.PaperEverySupportingPlaneContactOfAStrictlyOneSidedGenuineBlowdownLeafIsANonisolatedSpatialBoundaryPoint
import TwoAxisHelicoid.PaperNonflatSingleLeafFillsBoundary
import Mathlib.Topology.MetricSpace.Perfect

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A leaf relatively closed on its strict side has a perfect set of
contacts on the boundary plane. A single contact, even a singular one,
forces the entire plane into the same leaf closure when its singular
slice is countable. -/
theorem BlowdownRegularAtlas.a_strictly_one_sided_relatively_closed_leaf_accumulates_on_its_entire_affine_contact_plane_of_countable_singular_slice
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x n:E3} (reg:x∈L\S) (unit:‖n‖=1) {t:ℝ}
    (pos:∀y∈A.leaf x,t < inner ℝ y n)
    (closedSide:∀y∈closure (A.leaf x),t < inner ℝ y n → y∈A.leaf x)
    (count:({y:E3|inner ℝ y n=t}∩S).Countable)
    (contact:∃y∈closure (A.leaf x),inner ℝ y n=t) :
    {y:E3|inner ℝ y n=t} ⊆ closure (A.leaf x) := by
  let P := {y:E3|inner ℝ y n=t}
  let K := closure (A.leaf x)∩P
  have ck : IsClosed K := isClosed_closure.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have side : closure (A.leaf x) ⊆ {y:E3|t≤ inner ℝ y n} := closure_minimal
    (fun y hy=>(pos y hy).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have perfect : Perfect K := by
    refine ⟨ck,preperfect_iff_nhds.mpr ?_⟩
    intro p hp V vnh
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp vnh
    have ph : inner ℝ p n=t := hp.2
    obtain ⟨y,hy,ne,near,off⟩ := A.strictly_one_sided_leaf_contacts_have_other_spatial_boundary_points_arbitrarily_near
      reg unit (fun v hv=>ph ▸ pos v hv) hp.1 r rp
    have eq : inner ℝ y n=t := le_antisymm (not_lt.mp (fun h=>off (closedSide y hy h))) (side hy)
    exact ⟨y,⟨sub (mem_ball.mpr near),hy,eq⟩,ne⟩
  obtain ⟨p,pc,ph⟩ := contact
  have kne : K.Nonempty := ⟨p,pc,ph⟩
  have regularContact : ∃y∈closure (A.leaf x),y∉S ∧ inner ℝ y n=t := by
    by_contra! all
    have sub : K ⊆ P∩S := fun y hy=>⟨hy.2,by
      by_contra off
      exact all y hy.1 off hy.2⟩
    obtain ⟨f,inside,_,inj⟩ := perfect.exists_nat_bool_injection kne
    have bad : (f ⁻¹' (P∩S)).Countable := count.preimage inj
    have eq : f ⁻¹' (P∩S)=univ := eq_univ_of_forall fun w=>sub (inside (mem_range_self w))
    have cu : (univ : Set (ℕ→Bool)).Countable := eq ▸ bad
    obtain ⟨g,hg⟩ := cu.exists_eq_range univ_nonempty
    obtain ⟨i,hi⟩ : (fun j=> !(g j j))∈range g := hg ▸ mem_univ _
    have flip := congrFun hi i
    cases b : g i i <;> simp [b] at flip
  have regularPlane := A.one_sided_leaf_closure_contains_supporting_plane finer regular hits outside
    reg unit (fun v hv=>(pos v hv).le) count regularContact
  intro y yh
  let V := normalReferencePlane n
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=ℝ)
    (by rw [show Module.finrank ℝ V=2 from normalReferencePlane_finrank unit];decide)
  let F : V→E3 := fun v=>(v:E3)+y
  have cf : Continuous F := continuous_subtype_val.add continuous_const
  have fi : Injective F := fun v w h=>Subtype.ext (add_right_cancel h)
  have level (v:V) : inner ℝ (F v) n=t := by
    rw [show F v=(v:E3)+y from rfl,inner_add_left,(normalReferencePlane_mem n _).mp v.property,zero_add]
    exact yh
  have small : (F ⁻¹' (P∩S)).Countable := count.preimage fi
  have bad : (F ⁻¹' S).Countable := small.mono (by intro v hv;exact ⟨level v,hv⟩)
  have incl : (F ⁻¹' S)ᶜ ⊆ F ⁻¹' closure (A.leaf x) := fun v hv=>regularPlane ⟨level v,hv⟩
  have all := closure_minimal incl (isClosed_closure.preimage cf)
  have final := all ((bad.dense_compl ℝ) (0:V))
  simpa [F] using final

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_strictly_one_sided_relatively_closed_leaf_accumulates_on_its_entire_affine_contact_plane_of_countable_singular_slice
