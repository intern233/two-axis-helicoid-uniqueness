import TwoAxisHelicoid.PaperTheHolomorphicReciprocalRootOnAPositiveHalfPlaneTendsToThePunctureInEveryDirectionAtInfinity
import TwoAxisHelicoid.ComplexEndOnePointCharts
import Mathlib.Analysis.Meromorphic.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- A single normalized pole coordinate and its inverse work both for
all sufficiently high material points and for an entire punctured disk
of possible root parameters. -/
theorem finite_physical_height_pole_coordinates_hold_on_a_full_root_disk_and_all_high_original_points
    {M:Type*}[TopologicalSpace M](E:PuncturedComplexEnd M)(h:M→ℝ)(ch:Continuous h)
    (F:ℂ→ℂ)(mer:MeromorphicAt F 0){n:ℕ}(hn:0<n)
    (order:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (realpart:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z)):
    ∃(f k:ℂ→ℂ)(B δ:ℝ),0<B ∧ 0<δ ∧ k 0=0 ∧ Tendsto k (𝓝[≠] 0) (𝓝[≠] 0) ∧
      (∀u:ℂ,0<‖u‖→‖u‖<δ→AnalyticAt ℂ k u ∧ k u∈E.coord.target ∧ f (k u)=u ∧ F (k u)=(u^n)⁻¹ ∧ (F (k u)).re=h (E.coord.symm (k u))) ∧
      ∀p:M,B<h p→p∈E.coord.source ∧ AnalyticAt ℂ f (E.coord p) ∧ AnalyticAt ℂ F (E.coord p) ∧
        F (E.coord p)=((f (E.coord p))^n)⁻¹ ∧ (F (E.coord p)).re=h p:=by
  obtain ⟨f,k,af,ak,f0,k0,right,_,power⟩:=meromorphic_pole_power_coordinate mer hn order
  have kn:Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(k0 ▸ ak.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u eq un
    intro zero
    exact un (eq.symm.trans ((congrArg f zero).trans f0))
  have target:∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)) self_mem_nhdsWithin
  have gates:∀ᶠ u in 𝓝[≠] (0:ℂ),AnalyticAt ℂ k u ∧ k u∈E.coord.target ∧ f (k u)=u ∧
      F (k u)=(u^n)⁻¹ ∧ (F (k u)).re=h (E.coord.symm (k u)):=by
    filter_upwards [ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,kn.eventually target,right.filter_mono nhdsWithin_le_nhds,
      kn.eventually power,kn.eventually realpart] with u ka gate inv eq real
    exact ⟨ka,gate,inv,by simpa only [inv] using eq,real⟩
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhdsWithin_iff.mp gates
  have src:∀ᶠ p in cocompact M,p∈E.coord.source:=by simpa using E.compact_core.compl_mem_cocompact
  have tending:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hx=>E.coord_ne_zero hx⟩
  have tail:∀ᶠ p in cocompact M,p∈E.coord.source ∧ AnalyticAt ℂ f (E.coord p) ∧ AnalyticAt ℂ F (E.coord p) ∧
      F (E.coord p)=((f (E.coord p))^n)⁻¹ ∧ (F (E.coord p)).re=h p:=by
    filter_upwards [src,tending.eventually (af.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
      tending.eventually mer.eventually_analyticAt,tending.eventually power,tending.eventually realpart] with p ps fa ha eq real
    exact ⟨ps,fa,ha,eq,by simpa only [E.coord.left_inv ps] using real⟩
  obtain ⟨K,compact,off⟩:=mem_cocompact.mp tail
  obtain ⟨b,bound⟩:=(compact.image ch).bddAbove
  refine ⟨f,k,max 1 b,δ,zero_lt_one.trans_le (le_max_left _ _),dp,k0,kn,?_,?_⟩
  · intro u up us
    exact small ⟨mem_ball_zero_iff.mpr us,norm_pos_iff.mp up⟩
  · intro p high
    exact off (fun pk=>(not_le_of_gt ((le_max_right 1 b).trans_lt high)) (bound (mem_image_of_mem h pk)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_physical_height_pole_coordinates_hold_on_a_full_root_disk_and_all_high_original_points
