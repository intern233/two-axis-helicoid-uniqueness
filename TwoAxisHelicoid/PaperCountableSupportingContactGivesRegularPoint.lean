import TwoAxisHelicoid.PaperRemovableIsolatedOneSidedLeafContact
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem countable_closed_contacts_have_isolated_points_in_open_sets
    {K U : Set E3} (closed : IsClosed K) (cnt : K.Countable) (op : IsOpen U)
    (meets : (K ∩ U).Nonempty) : ∃ p ∈ K ∩ U, ∀ᶠ y in 𝓝 p, y ∈ K → y = p := by
  let _ : Countable K := cnt
  let _ : CompleteSpace K := closed.completeSpace_coe
  have cover : (⋃ x : K, ({x} : Set K)) = univ := by ext; simp
  have dense := dense_iUnion_interior_of_closed (fun x : K => isClosed_singleton (x := x)) cover
  obtain ⟨z, zk, zu⟩ := meets
  obtain ⟨p, pin, pu⟩ := dense.exists_mem_open (op.preimage continuous_subtype_val)
    ⟨⟨z,zk⟩,zu⟩
  obtain ⟨q, pq⟩ := mem_iUnion.mp pin
  have eq : p = q := Set.mem_singleton_iff.mp (interior_subset pq)
  subst q
  obtain ⟨d,dp,only⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp pq)
  refine ⟨p,⟨p.property,pu⟩,?_⟩
  filter_upwards [ball_mem_nhds (p:E3) dp] with y yb yk
  exact congrArg Subtype.val (show (⟨y,yk⟩ : K) = p from only (show (⟨y,yk⟩ : K) ∈ ball p d from yb))

/-- A one-sided leaf that reaches a supporting plane away from the origin
must reach it at a regular point if its boundary is locally confined to
that plane and the singular slice is countable. -/
theorem BlowdownRegularAtlas.exists_regular_supporting_contact_of_countable_slice
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (xr : x ∈ L \ S) {t : ℝ}
    (above : ∀ y ∈ A.leaf x, t < inner ℝ n y)
    (slice : (S ∩ {z : E3 | inner ℝ n z = t}).Countable)
    (touch : ∃ p ∈ closure (A.leaf x), p ≠ 0 ∧ inner ℝ n p = t)
    (away : ∀ p ∈ closure (A.leaf x), p ≠ 0 → inner ℝ n p = t →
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
  obtain ⟨p,pc,pn,pt⟩ := touch
  obtain ⟨v,⟨vk,vn⟩,only⟩ := countable_closed_contacts_have_isolated_points_in_open_sets
    closed cnt ((isClosed_singleton (x := (0:E3))).isOpen_compl) ⟨p,⟨pc,pt⟩,pn⟩
  apply A.no_isolated_supporting_height_contact xr vk.1 n
  · intro y hy
    exact vk.2.symm ▸ above y hy
  · filter_upwards [only,away v vk.1 vn vk.2] with y iso belongs yc yn
    exact belongs yc (fun ht => yn (iso ⟨yc,ht⟩))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.exists_regular_supporting_contact_of_countable_slice
