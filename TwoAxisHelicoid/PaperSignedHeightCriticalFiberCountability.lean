import TwoAxisHelicoid.PaperRegularSignedHeightCoordinates
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology

/-- Critical points of the genuine signed height pair are isolated,
including near any added smooth end point. -/
theorem HasSignedHolomorphicHeightCharts.nonramified_off_center {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    {u v : M → ℝ} (data : HasSignedHolomorphicHeightCharts u v) (non : ∃ p q, u p≠u q) (p : M) :
    ∀ᶠ q in 𝓝 p, q ≠ p → IsLocalHomeomorphOn (fun q => (u q,v q)) {q} := by
  obtain ⟨e,s,ps,sign,an⟩ := data p
  let f := intrinsicComplexHeightPair u v s ∘ e.symm
  let c := e p
  have nz : ∀ᶠ z in 𝓝[≠] c, deriv f z ≠ 0 := by
    rcases an.deriv.eventually_eq_zero_or_eventually_ne_zero with zero|ok
    · obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (zero.and an.eventually_analyticAt)
      obtain ⟨k,const⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (fun w hw => (sub hw).2.differentiableAt.differentiableWithinAt) (fun w hw => (sub hw).1)
      have fc : ∀ᶠ w in 𝓝 c, f w=f c := eventually_of_mem (ball_mem_nhds c rp) (fun w hw => (const w hw).trans (const c (mem_ball_self rp)).symm)
      have seed : u =ᶠ[𝓝 p] fun _ => u p := by
        filter_upwards [(e.continuousAt ps).eventually fc,e.open_source.mem_nhds ps] with q same qs
        simpa only [f,Function.comp_apply,c,intrinsicComplexHeightPair_re,e.left_inv qs,e.left_inv ps] using congrArg re same
      obtain ⟨q,y,ne⟩ := non
      have all := data.continue_constant_height seed
      exact (ne ((all q).trans (all y).symm)).elim
    · exact ok
  filter_upwards [e.open_source.mem_nhds ps,(e.continuousAt ps).eventually (eventually_nhdsWithin_iff.mp nz),
    (e.continuousAt ps).eventually an.eventually_analyticAt] with q qs ne anq
  intro qp
  have eqp : e q ≠ c := fun eq => qp (e.injOn qs ps eq)
  exact nonramified_signed_height_pair_is_local_coordinate u v q e qs s sign anq (ne eqp)

theorem HasSignedHolomorphicHeightCharts.countable_critical_values {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    [SecondCountableTopology M] {u v : M → ℝ} (data : HasSignedHolomorphicHeightCharts u v)
    (non : ∃ p q, u p≠u q) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c∉B, ∀ p : M, u p=c → IsLocalHomeomorphOn (fun q => (u q,v q)) {p} := by
  classical
  let bad := {p | ¬ IsLocalHomeomorphOn (fun q => (u q,v q)) {p}}
  have discrete : IsDiscrete bad := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p pb
    obtain ⟨U,valid,op,mem⟩ := _root_.mem_nhds_iff.mp (data.nonramified_off_center non p)
    refine ⟨U,op,?_⟩
    ext q
    constructor
    · rintro ⟨qU,fail⟩
      by_contra away
      exact fail (valid qU away)
    · rintro rfl
      exact ⟨mem,pb⟩
  refine ⟨u '' bad,((HereditarilyLindelofSpace.isLindelof bad).countable_of_isDiscrete discrete).image u,?_⟩
  intro c outside p height
  by_contra fail
  exact outside ⟨p,fail,height⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSignedHolomorphicHeightCharts.countable_critical_values
