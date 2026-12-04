import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

private def sameRealTail (r u v : ℝ) : Prop := (r≤u ∧ r≤v) ∨ (u≤ -r ∧ v≤ -r)

private theorem real_tail_intermediate {h : ℝ→ℝ} (ch : Continuous h) {r u v c : ℝ}
    (same : sameRealTail r u v) (lo : h u≤c) (hi : c≤h v) : ∃ t : ℝ,r≤|t| ∧ h t=c := by
  rcases same with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · obtain ⟨t,ht,eq⟩ := (isPreconnected_Ici (a:=r)).intermediate_value hu hv ch.continuousOn ⟨lo,hi⟩
    exact ⟨t,ht.trans (le_abs_self _),eq⟩
  · obtain ⟨t,ht,eq⟩ := (isPreconnected_Iic (a:=-r)).intermediate_value hu hv ch.continuousOn ⟨lo,hi⟩
    exact ⟨t,(by linarith [show t≤ -r from ht,neg_le_abs t]),eq⟩

/-- On a parameterized real boundary line, crossing all sufficiently large
positive and negative physical heights and having bounded intersections
with each individual level forces both ends to escape in height. Merely
surjecting onto the real axis is insufficient. -/
theorem proper_boundary_height_of_level_intersections {h : ℝ→ℝ} (ch : Continuous h)
    (above : ∀ L : ℝ,∃ t : ℝ,L<h t) (below : ∀ L : ℝ,∃ t : ℝ,h t<L)
    (levels : ∀ c : ℝ,∃ T : ℝ,∀ t : ℝ,T≤|t| → h t≠c) :
    ∀ B : ℝ, ∃ T : ℝ, ∀ t : ℝ, T≤|t| → B≤|h t| := by
  intro B
  let A := max B 1
  have ap : 0<A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨rp,ep⟩ := levels A
  obtain ⟨rn,en⟩ := levels (-A)
  let r := max 1 (max rp rn)
  have rt : 0<r := zero_lt_one.trans_le (le_max_left _ _)
  have pcut {t : ℝ} (ht : r≤|t|) := ep t (((le_max_left rp rn).trans (le_max_right _ _)).trans ht)
  have ncut {t : ℝ} (ht : r≤|t|) := en t (((le_max_right rp rn).trans (le_max_right _ _)).trans ht)
  obtain ⟨D,bd⟩ := (isCompact_Icc (a:= -r) (b:=r)).exists_bound_of_continuousOn ch.continuousOn
  obtain ⟨p,hp⟩ := above (max D A+1)
  obtain ⟨n,hn⟩ := below (-(max D A+1))
  have pp : A<h p := by linarith [le_max_right D A]
  have nn : h n< -A := by linarith [le_max_right D A]
  have pOutside : r < |p| := by
    by_contra! neg
    have e := bd p (abs_le.mp neg)
    rw [Real.norm_eq_abs] at e
    linarith [le_abs_self (h p),le_max_left D A]
  have nOutside : r < |n| := by
    by_contra! neg
    have e := bd n (abs_le.mp neg)
    rw [Real.norm_eq_abs] at e
    linarith [neg_le_abs (h n),le_max_left D A]
  have apart : ¬sameRealTail r n p := by
    intro hs
    obtain ⟨u,hu,eq⟩ := real_tail_intermediate ch hs (show h n≤A from by linarith) pp.le
    exact pcut hu eq
  refine ⟨r,?_⟩
  intro x hx
  have one : sameRealTail r x p ∨ sameRealTail r n x := by
    simp only [sameRealTail] at apart ⊢
    rcases le_abs.mp hx with a|a <;> rcases lt_abs.mp pOutside with b|b <;> rcases lt_abs.mp nOutside with c|c <;> grind
  apply le_trans (le_max_left B 1)
  rcases one with hs | hs
  · have pos : A<h x := by
      by_contra! neg
      obtain ⟨u,hu,eq⟩ := real_tail_intermediate ch hs neg pp.le
      exact pcut hu eq
    exact pos.le.trans (le_abs_self _)
  · have neg : h x< -A := by
      by_contra! no
      obtain ⟨u,hu,eq⟩ := real_tail_intermediate ch hs nn.le no
      exact ncut hu eq
    linarith [neg_le_abs (h x)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_boundary_height_of_level_intersections