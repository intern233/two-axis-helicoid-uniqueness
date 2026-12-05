import TwoAxisHelicoid.PaperPersistentMultiplicityAtAlmostEveryHeightGivesASharpLowerBoundOnTheAverageNumberOfGenuineCrossingsAlongEveryCofinalSequenceOfCompactPhysicalObservationSets
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology Bornology
open scoped Topology
/-- On the punctured horizontal plane the two strict conditions o(1/r) at zero and o(r) at infinity eliminate all nonconstant integral angular modes. -/
theorem a_holomorphic_function_on_the_punctured_horizontal_plane_with_sublinear_growth_at_both_opposite_ends_is_constant
    (g:ℂ→ℂ)(dg:∀q:ℂ,q≠0→DifferentiableAt ℂ g q)
    (inside:Tendsto (fun q:ℂ=>q*g q) (𝓝[≠](0:ℂ)) (𝓝 0))
    (outside:Tendsto (fun q:ℂ=>g q/q) (cocompact ℂ) (𝓝 0)):
    ∃a:ℂ,∀q:ℂ,q≠0 → g q=a:=by
  let F(q:ℂ):=q*g q
  have fin:ContinuousAt F 0:=continuousAt_iff_punctured_nhds.mpr (by simpa [F] using inside)
  have dF:Differentiable ℂ F:=by
    intro q
    by_cases zero:q=0
    · subst q
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ fin).differentiableAt
      exact eventually_nhdsWithin_of_forall (fun t tn=>differentiableAt_id.mul (dg t tn))
    · exact differentiableAt_id.mul (dg q zero)
  let H:=dslope F 0
  have dH:Differentiable ℂ H:=differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ∈𝓝 (0:ℂ))).mpr dF.differentiableOn)
  have agree(q:ℂ)(qn:q≠0):H q=g q:=by simp [H,dslope_of_ne F qn,slope,F,qn]
  let K:=dslope H 0
  have dK:Differentiable ℂ K:=differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ∈𝓝 (0:ℂ))).mpr dH.differentiableOn)
  have kn(q:ℂ)(qn:q≠0):K q=g q/q-(H 0)*q⁻¹:=by rw [show K q=slope H 0 q from dslope_of_ne H qn,slope,sub_zero,smul_eq_mul,agree q qn,vsub_eq_sub];ring
  have invd:Tendsto (fun q:ℂ=>q⁻¹) (cocompact ℂ) (𝓝 0):=by simpa only [←Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α:=ℂ))
  have nz:∀ᶠ q:ℂ in cocompact ℂ,q≠0:=isCompact_singleton.compl_mem_cocompact
  have tail:Tendsto K (cocompact ℂ) (𝓝 0):=by
    have t:=outside.sub ((tendsto_const_nhds (x:=H 0)).mul invd)
    simp only [mul_zero,sub_zero] at t
    exact t.congr' (nz.mono (fun q qn=>(kn q qn).symm))
  have zero:=dK.eq_const_of_tendsto_cocompact tail
  refine ⟨H 0,?_⟩
  intro q qn
  have kzero:K q=0:=congrFun zero q
  rw [kn q qn,div_eq_mul_inv,←sub_mul] at kzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp kzero).resolve_right (inv_ne_zero qn))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_function_on_the_punctured_horizontal_plane_with_sublinear_growth_at_both_opposite_ends_is_constant
