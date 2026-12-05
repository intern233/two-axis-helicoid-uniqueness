import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
/-- Local boundedness suffices to choose escaping near-records of the true radial
growth quotient. For points inside a record radius the same constants control
all samples, including points converging to the rescaled origin. -/
theorem unbounded_radial_ratio_has_escaping_records_with_inner_envelopes
    {Q:Type*}(r f:Q→ℝ)(nonneg:∀p,0≤r p)
    (bounded:∀C:ℝ,∃B:ℝ,∀p,r p≤C → |f p|≤ B)
    (unbounded:¬∃C:ℝ,∀p,|f p|≤ C*(1+r p)):
    ∃q:ℕ→Q,∀i:ℕ,(i:ℝ)+1<r (q i) ∧ (i:ℝ)+1 < |f (q i)|/(1+r (q i)) ∧
      ∀p,r p≤r (q i) → |f p|/(1+r p)≤2*(|f (q i)|/(1+r (q i))):=by
  classical
  let g(p:Q):=|f p|/(1+r p)
  have pos(p:Q):0<1+r p:=by linarith only [nonneg p]
  have ub(C:ℝ):∃p:Q,C<g p:=by
    by_contra! h
    apply unbounded ⟨C,fun p=>(div_le_iff₀ (pos p)).mp (h p)⟩
  have step(i:ℕ):∃q:Q,(i:ℝ)+1<r q ∧ (i:ℝ)+1<g q ∧ ∀p,r p≤r q → g p≤2*g q:=by
    obtain ⟨B,localCap⟩:=bounded ((i:ℝ)+1)
    let k:=max ((i:ℝ)+1) B
    obtain ⟨p,large⟩:=ub (2*k+1)
    let G:Set ℝ:=g '' {z:Q|r z≤r p}
    have member:g p∈G:=⟨p,show r p≤r p from le_rfl,rfl⟩
    have gb:∀q:Q,g q≤|f q|:=by
      intro q
      exact div_le_self (abs_nonneg _) (by linarith only [nonneg q])
    obtain ⟨D,hD⟩:=bounded (r p)
    have bd:BddAbove G:=⟨D,by rintro _ ⟨w,hw,rfl⟩;exact (gb w).trans (hD w hw)⟩
    have maxPos:k<sSup G/2:=by
      have h:=le_csSup bd member
      linarith only [large,h]
    have sq:0<sSup G:=by have h:0<k:=lt_of_lt_of_le (by positivity) (le_max_left _ _); linarith only [h,maxPos]
    obtain ⟨b,bb,half⟩:=exists_lt_of_lt_csSup ⟨g p,member⟩ (by linarith only [sq]:sSup G/2<sSup G)
    obtain ⟨q,qr,rfl⟩:=bb
    have high:k<g q:=maxPos.trans half
    have esc:(i:ℝ)+1<r q:=by
      by_contra! near
      exact (lt_of_le_of_lt (le_max_right _ _) high).not_ge ((gb q).trans (localCap q near))
    refine ⟨q,esc,(le_max_left _ _).trans_lt high,?_⟩
    intro w wr
    have est:=le_csSup bd (show g w∈G from ⟨w,wr.trans qr,rfl⟩)
    linarith only [est,half]
  choose q h using step
  exact ⟨q,h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unbounded_radial_ratio_has_escaping_records_with_inner_envelopes

