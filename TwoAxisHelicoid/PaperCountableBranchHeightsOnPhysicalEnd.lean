import TwoAxisHelicoid.PaperSignedHeightCriticalFiberCountability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Critical points of the actual complex end height are discrete away
from the compact core; distinct connected components of the complement
need no compatibility of the external charts with one another. -/
theorem countable_critical_heights_on_physical_end {M:Type*} [TopologicalSpace M] [SecondCountableTopology M]
    {K:Set M} {W:M→ℂ} {u:M→ℝ} (realPart:∀p,(W p).re=u p)
    (charts:∀q∉K,∃e:OpenPartialHomeomorph M ℂ,q∈e.source ∧ AnalyticAt ℂ (W ∘ e.symm) (e q) ∧
      ¬∀ᶠ z in 𝓝 (e q),W (e.symm z)=W q) :
    ∃ B:Set ℝ, B.Countable ∧ ∀p∉K,u p∉B →
      IsLocalHomeomorphOn (fun q=>(u q,(W q).im)) {p} := by
  classical
  let v := fun q => (W q).im
  have pair : intrinsicComplexHeightPair u v 1 = W := by
    funext q
    exact Complex.ext ((intrinsicComplexHeightPair_re _ _ _ _).trans (realPart q).symm)
      (by rw [intrinsicComplexHeightPair_im,one_mul])
  let bad := {p:M | p∉K ∧ ¬IsLocalHomeomorphOn (fun q=>(u q,v q)) {p}}
  have discrete : IsDiscrete bad := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p pb
    obtain ⟨e,sp,an,nc⟩ := charts p pb.1
    let f := W ∘ e.symm
    let c := e p
    have nz : ∀ᶠ z in 𝓝[≠] c, deriv f z≠0 := by
      rcases an.deriv.eventually_eq_zero_or_eventually_ne_zero with zero|ok
      · obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (zero.and an.eventually_analyticAt)
        obtain ⟨b,const⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
          (fun w hw => (sub hw).2.differentiableAt.differentiableWithinAt) (fun w hw => (sub hw).1)
        have fc : ∀ᶠ w in 𝓝 c, f w=f c := eventually_of_mem (ball_mem_nhds c rp)
          (fun w hw => (const w hw).trans (const c (mem_ball_self rp)).symm)
        exact (nc (by simpa only [f,c,Function.comp_apply,e.left_inv sp] using fc)).elim
      · exact ok
    have near : ∀ᶠ q in 𝓝 p, q ≠ p → IsLocalHomeomorphOn (fun q=>(u q,v q)) {q} := by
      filter_upwards [e.open_source.mem_nhds sp,(e.continuousAt sp).eventually (eventually_nhdsWithin_iff.mp nz),
        (e.continuousAt sp).eventually an.eventually_analyticAt] with q qs ne anq diff
      have eqp : e q≠c := fun eq => diff (e.injOn qs sp eq)
      apply nonramified_signed_height_pair_is_local_coordinate u v q e qs 1 (Or.inl rfl)
      · rwa [pair]
      · rw [pair]
        exact ne eqp
    obtain ⟨U,sub,ou,pin⟩ := _root_.mem_nhds_iff.mp near
    refine ⟨U,ou,?_⟩
    ext q
    constructor
    · rintro ⟨uq,bq⟩
      by_contra away
      exact bq.2 (sub uq away)
    · rintro rfl
      exact ⟨pin,pb⟩
  refine ⟨u '' bad,((HereditarilyLindelofSpace.isLindelof bad).countable_of_isDiscrete discrete).image u,?_⟩
  intro p outside pGood
  by_contra notCoord
  exact pGood ⟨p,⟨outside,notCoord⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.countable_critical_heights_on_physical_end
