import TwoAxisHelicoid.PaperOneFinitelyPartitionedRegularLevelOfAPuncturedHolomorphicHeightGivesMeromorphicExtension
import TwoAxisHelicoid.PaperSingleAffineFiberDetectsPoleDegree
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology

/-- A single connected generic high level of the original *real*
height forces both pole orders in the prescribed filled puncture chart.
The complex primitive is not assumed meromorphic or proper. -/
theorem one_connected_generic_level_of_an_unbounded_analytic_end_height_forces_both_pole_orders
    {M:Type*}[TopologicalSpace M][T2Space M](E:PuncturedComplexEnd M)
    (h:M→ℝ)(ch:Continuous h)(unbounded:∀c:ℝ,∃q:M,c<h q)
    (F:ℂ→ℂ){t:ℝ}(tp:0<t)(small:t≤E.radius)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (value:∀z:ℂ,0<‖z‖→‖z‖<t→(F z).re=h (E.coord.symm z)):
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→IsPreconnected (h ⁻¹' {c})→
      MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=((-1:ℤ):WithTop ℤ) ∧
        MeromorphicAt (deriv F) 0 ∧ meromorphicOrderAt (deriv F) 0=((-2:ℤ):WithTop ℤ):=by
  classical
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  have memO:Ω∈𝓝[≠] (0:ℂ):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) tp)] with z nz hz
    exact ⟨norm_pos_iff.mpr (show z≠0 from nz),mem_ball_zero_iff.mp hz⟩
  have target(z:ℂ)(hz:z∈Ω):z∈E.coord.target:=E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (hz.2.trans_le small)) (norm_pos_iff.mp hz.1)
  have src:E.coord.source∈cocompact M:=by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  let good:Set M:={q|q∈E.coord.source ∧ E.coord q∈Ω}
  have cofinal:good∈cocompact M:=inter_mem src (E.to_punctured_zero.eventually memO)
  obtain ⟨K,ck,out⟩:=mem_cocompact.mp cofinal
  obtain ⟨D,bound⟩:=ck.exists_bound_of_continuousOn ch.continuousOn
  have far(q:M)(hq:D < |h q|):q∈good:=out (fun bad=>hq.not_ge (by simpa only [Real.norm_eq_abs] using bound q bad))
  have realq(q:M)(hq:q∈good):(F (E.coord q)).re=h q:=(value _ hq.2.1 hq.2.2).trans (congrArg h (E.coord.left_inv hq.1))
  have high(b:ℝ):∃z:Ω,b<(F z).re:=by
    obtain ⟨q,hq⟩:=unbounded (max D b)
    have qg:=far q ((le_max_left D b).trans_lt hq |>.trans_le (le_abs_self _))
    exact ⟨⟨_,qg.2⟩,(realq q qg).symm ▸ (le_max_right D b).trans_lt hq⟩
  obtain ⟨a,_⟩:=high 0
  obtain ⟨b,ab⟩:=high (F a).re
  obtain ⟨B,count,regular⟩:=one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension tp F an ⟨a,b,ab.ne⟩
  refine ⟨B,count,D,?_⟩
  intro c large cb conn
  let L:=h ⁻¹' {c}
  have cg(p:L):p.val∈good:=far p.val (by rw [show h p.val=c from p.property];exact large)
  let θ:L→Ω:=fun p=>⟨E.coord p.val,(cg p).2⟩
  have cont:Continuous θ:=Continuous.subtype_mk (continuous_iff_continuousAt.mpr (fun p=>(E.coord.continuousAt (cg p).1).comp continuous_subtype_val.continuousAt)) _
  have image:range θ=(fun z:Ω=>(F z).re) ⁻¹' {c}:=by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact (realq p.val (cg p)).trans p.property
    · intro hz
      let p:L:=⟨E.coord.symm z,(value z z.property.1 z.property.2).symm.trans hz⟩
      exact ⟨p,Subtype.ext (E.coord.right_inv (target z z.property))⟩
  let _:PreconnectedSpace L:=isPreconnected_iff_preconnectedSpace.mp conn
  obtain ⟨mer,inject⟩:=(regular c cb).2 (image ▸ isPreconnected_range cont)
  have neg:meromorphicOrderAt F 0<0:=by
    by_contra! ge
    obtain ⟨v,tends⟩:=(tendsto_nhds_iff_meromorphicOrderAt_nonneg mer).mpr ge
    have upper:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re<v.re+1:=(continuous_re.continuousAt.tendsto.comp tends).eventually (gt_mem_nhds (lt_add_one _))
    have upperM:∀ᶠ q in cocompact M,h q<v.re+1:=by
      filter_upwards [cofinal,E.to_punctured_zero.eventually upper] with q qg bound
      exact realq q qg ▸ bound
    obtain ⟨A,cc,below⟩:=mem_cocompact.mp upperM
    obtain ⟨D',cap⟩:=cc.exists_bound_of_continuousOn ch.continuousOn
    obtain ⟨q,hq⟩:=unbounded (max D' (v.re+1))
    have qa:q∉A:=fun hit=>((le_max_left D' (v.re+1)).trans_lt hq).not_ge ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using cap q hit))
    exact ((le_max_right D' (v.re+1)).trans_lt hq).not_ge (below qa).le
  let W:=F ∘ E.coord
  have eq:W ∘ E.coord.symm=ᶠ[𝓝[≠] (0:ℂ)]F:=by
    filter_upwards [memO] with z hz
    exact congrArg F (E.coord.right_inv (target z hz))
  have inj:InjOn W {q:M|q∈good ∧ (W q).re=c}:=by
    intro x hx y hy same
    exact E.coord.injOn hx.1.1 hy.1.1 (inject ⟨hx.1.2,hx.2⟩ ⟨hy.1.2,hy.2⟩ same)
  obtain ⟨m,hm⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
  have mn:m<0:=WithTop.coe_lt_coe.mp (by rw [hm,WithTop.coe_zero];exact neg)
  have simple:meromorphicOrderAt F 0=((-1:ℤ):WithTop ℤ):=by
    cases m with
    | ofNat j=>exact ((Int.natCast_nonneg j).not_gt mn).elim
    | negSucc j=>
      have order:meromorphicOrderAt (W ∘ E.coord.symm) 0=((-(j.succ:ℤ):ℤ):WithTop ℤ):=(meromorphicOrderAt_congr eq).trans hm.symm
      have one:=complex_height_pole_degree_one_from_one_injective_level E (n:=j.succ) (Nat.succ_pos j) (mer.congr eq.symm) order cofinal c inj
      have j0:j=0:=Nat.succ.inj one
      subst j
      exact hm.symm
  exact ⟨mer,simple,mer.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) simple⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_connected_generic_level_of_an_unbounded_analytic_end_height_forces_both_pole_orders
