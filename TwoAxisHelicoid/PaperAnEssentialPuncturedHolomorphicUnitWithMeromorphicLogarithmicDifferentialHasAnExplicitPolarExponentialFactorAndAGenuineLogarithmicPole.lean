import TwoAxisHelicoid.PaperMeromorphicPrimitiveOrder
import TwoAxisHelicoid.PaperGaussMeromorphicAlternative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

theorem an_essential_punctured_holomorphic_unit_with_meromorphic_logarithmic_differential_has_a_polar_exponential_factor_and_a_logarithmic_pole_of_order_at_least_two
    {g:ℂ→ℂ}(reg:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ g z ∧ g z≠0)
    (essential:¬MeromorphicAt g 0)(mg:MeromorphicAt (logDeriv g) 0):
    ∃(n d:ℤ)(F:ℂ→ℂ),d<0 ∧ MeromorphicAt F 0 ∧ meromorphicOrderAt F 0=(d:WithTop ℤ) ∧
      meromorphicOrderAt (logDeriv g) 0=((d-1:ℤ):WithTop ℤ) ∧
      ∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt F (logDeriv g z-(n:ℂ)/z) z ∧ g z=z^n*exp (F z):=by
  obtain ⟨r,rp,small⟩:=Metric.mem_nhdsWithin_iff.mp reg
  obtain ⟨n,F,fac⟩:=punctured_holomorphic_unit_factor rp (fun z nz sm=>small (show z∈ball 0 r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr sm,norm_pos_iff.mp nz⟩))
  have ev:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt F (logDeriv g z-(n:ℂ)/z) z ∧ g z=z^n*exp (F z):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z nz sm
    exact fac z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp sm)
  let a:ℂ→ℂ:=fun _=>(n:ℂ)
  let Q:=a/(id:ℂ→ℂ)
  have ma:MeromorphicAt a 0:=analyticAt_const.meromorphicAt
  have mi:MeromorphicAt (id:ℂ→ℂ) 0:=analyticAt_id.meromorphicAt
  have mq:MeromorphicAt Q 0:=ma.div mi
  have der:deriv F =ᶠ[𝓝[≠](0:ℂ)] (logDeriv g-Q):=ev.mono fun _ h=>h.1.deriv
  have m:=meromorphic_primitive_of_meromorphic_derivative (ev.mono (fun _ h=>h.1.differentiableAt)) ((mg.sub mq).congr der.symm)
  have neg:meromorphicOrderAt F 0<0:=by
    by_contra! good
    have ae:=m.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp good
    let G:=fun z:ℂ=>z^n*exp (toMeromorphicNFAt F 0 z)
    have mm:MeromorphicAt G 0:=(mi.zpow n).mul ae.cexp'.meromorphicAt
    apply essential (mm.congr ?_)
    filter_upwards [ev,m.eq_nhdsNE_toMeromorphicNFAt] with z h eq
    exact (h.2.trans (congrArg (fun v=>z^n*exp v) eq)).symm
  obtain ⟨d,dd⟩:=WithTop.ne_top_iff_exists.mp neg.ne_top
  have dn:d<0:=WithTop.coe_lt_coe.mp (by rw [dd,WithTop.coe_zero];exact neg)
  have order:=meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=d) (by exact_mod_cast dn.ne : (d:ℂ)≠0) dd.symm
  have add:logDeriv g =ᶠ[𝓝[≠](0:ℂ)] (deriv F+Q):=by
    filter_upwards [ev] with z h
    change logDeriv g z=deriv F z+(n:ℂ)/z
    rw [h.1.deriv,sub_add_cancel]
  have lt:meromorphicOrderAt (deriv F) 0<meromorphicOrderAt Q 0:=by
    rw [order,show Q=a/(id:ℂ→ℂ) from rfl,meromorphicOrderAt_div ma mi,meromorphicOrderAt_id]
    dsimp only [a]
    rw [meromorphicOrderAt_const]
    split_ifs <;> norm_num
    · exact WithTop.coe_lt_top _
    · exact WithTop.coe_lt_coe.mpr (show d-1<(-1:ℤ) by omega)
  exact ⟨n,d,F,dn,m,dd.symm,(meromorphicOrderAt_congr add).trans ((meromorphicOrderAt_add_eq_left_of_lt mq lt).trans order),ev⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_punctured_holomorphic_unit_with_meromorphic_logarithmic_differential_has_a_polar_exponential_factor_and_a_logarithmic_pole_of_order_at_least_two
