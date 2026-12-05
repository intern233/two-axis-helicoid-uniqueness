import TwoAxisHelicoid.PaperBothRealAxisGapEndpointsAreTrueSingularHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A local ability to continue toward a prescribed higher level at a terminal
singularity gives exact attainment. The interval may start at height zero at a
nonzero spatial point, where a nonzero maximizer must be chosen separately. -/
theorem local_singular_continuation_and_closed_heights_attain_a_higher_target_on_the_same_side
    {S:Set E3}{H:E3→ℝ}(hc:Continuous H)(h0:H 0=0)(closed:IsClosed (H '' S))
    {o:E3}(so:o∈S)(nz:o≠0){c:ℝ}(lo:H o<c)(side:0≤H o ∨ c≤0)
    (next:∀w∈S,w≠0→H w<c→(∀ᶠ z in 𝓝 w,z∈S→H z≤H w)→∃v∈S,H w<H v ∧ H v≤c):
    ∃w∈S,H w=c:=by
  let T:=(H '' S)∩Icc (H o) c
  have ct:IsCompact T:=isCompact_Icc.inter_left closed
  have non:T.Nonempty:=⟨H o,⟨⟨o,so,rfl⟩,le_rfl,lo.le⟩⟩
  obtain ⟨t,prop,largest⟩:=ct.exists_isMaxOn non (continuous_id.continuousOn (s:=T))
  have high:∀v∈T,v≤t:=fun v hv=>largest hv
  obtain ⟨existsW,tlo,thi⟩:=prop
  by_cases reached:t=c
  · exact reached ▸ existsW
  have tc:t<c:=lt_of_le_of_ne thi reached
  have realWitness:∃w∈S,H w=t ∧ w≠0:=by
    by_cases eq:H o=t
    · exact ⟨o,so,eq,nz⟩
    obtain ⟨w,ws,hw⟩:=existsW
    refine ⟨w,ws,hw,?_⟩
    intro wz
    have t0:t=0:=hw.symm.trans (wz ▸ h0)
    rcases side with pos|neg <;> rcases lt_or_eq_of_le tlo with lt|e <;> first | exact eq e | linarith
  obtain ⟨w,ws,atw,wn⟩:=realWitness
  have near:∀ᶠ z in 𝓝 w,H z<c:=hc.continuousAt.eventually_lt_const (atw.trans_lt tc)
  have terminal:∀ᶠ z in 𝓝 w,z∈S→H z≤H w:=by
    filter_upwards [near] with z zc zs
    rw [atw]
    by_contra! larger
    exact larger.not_ge (high (H z) ⟨⟨z,zs,rfl⟩,(tlo.trans larger.le),zc.le⟩)
  obtain ⟨v,vs,gain,upper⟩:=next w ws wn (atw.trans_lt tc) terminal
  rw [atw] at gain
  exact (gain.not_ge (high (H v) ⟨⟨v,vs,rfl⟩,(tlo.trans gain.le),upper⟩)).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_singular_continuation_and_closed_heights_attain_a_higher_target_on_the_same_side
