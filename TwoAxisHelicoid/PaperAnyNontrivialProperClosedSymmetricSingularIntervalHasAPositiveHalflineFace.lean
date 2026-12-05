import TwoAxisHelicoid.PaperEveryMissingHeightBetweenSingularObstructionsIsInABoundedGap
import Mathlib.Topology.Order.Monotone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter

/-- A symmetric connected closed set of singular heights containing
zero is either the origin, the whole line, or has a complementary
upper half-line whose finite endpoint is strictly positive. -/
theorem real_closed_symmetric_interval_has_a_positive_terminal_face_or_is_trivial
    {J:Set ℝ}(closed:IsClosed J)(org:0∈J)(interval:OrdConnected J)(sym:∀t:ℝ,-t∈J↔t∈J):
    J={0} ∨ J=univ ∨ ∃c t:ℝ,0<c ∧ c∈J ∧ t∉J ∧ connectedComponentIn Jᶜ t=Ioi c:=by
  by_cases only:J={0}
  · exact Or.inl only
  right
  by_cases all:J=univ
  · exact Or.inl all
  right
  have pos:∃b∈J,0<b:=by
    by_contra! no
    apply only
    ext t;constructor
    · intro ht
      have neg:=no (-t) ((sym t).mpr ht)
      have non:=no t ht
      exact (show t=0 by linarith)
    · rintro rfl;exact org
  have bounded:BddAbove J:=by
    by_contra no
    apply all
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx,large⟩:=(not_bddAbove_iff.mp no) (|y|)
    exact interval.out ((sym x).mpr hx) hx ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
  let c:=sSup J
  have cc:c∈J:=closed.csSup_mem ⟨_,org⟩ bounded
  have top(y:ℝ)(hy:y∈J):y≤c:=le_csSup bounded hy
  obtain ⟨x,xj,xp⟩:=pos
  have cp:0<c:=xp.trans_le (top x xj)
  let t:=c+1
  have ct:c<t:=by dsimp [t];linarith
  have tj:t∉J:=fun bad=>ct.not_ge (top t bad)
  have dt:t∈connectedComponentIn Jᶜ t:=mem_connectedComponentIn tj
  refine ⟨c,t,cp,cc,tj,?_⟩
  ext y;constructor
  · intro yd
    by_contra! low
    have d:IsPreconnected (connectedComponentIn Jᶜ t):=isPreconnected_connectedComponentIn
    have cd:=d.Icc_subset yd dt (show c∈Icc y t from ⟨le_of_not_gt low,ct.le⟩)
    exact connectedComponentIn_subset _ _ cd cc
  · intro yc
    have subset:Ioi c⊆Jᶜ:=fun a ca=>fun aj=>ca.not_ge (top a aj)
    exact isPreconnected_Ioi.subset_connectedComponentIn ct subset yc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_closed_symmetric_interval_has_a_positive_terminal_face_or_is_trivial
