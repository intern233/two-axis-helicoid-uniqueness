import TwoAxisHelicoid.PuncturedDifferentialResidue
import TwoAxisHelicoid.DoublePoleResidueSymmetry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- A single-valued potential whose derivative times z² is holomorphic at
zero has at most a simple pole. Single-valuedness forces the logarithmic
term in its potential to vanish, including when the leading coefficient is zero. -/
theorem single_valued_potential_of_quadratically_bounded_derivative {P u : ℂ → ℂ}
    (au : AnalyticAt ℂ u 0)
    (dp : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt P (u z/z^2) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), P z = -(u 0)/z+G z := by
  let q := dslope (dslope u 0) 0
  have aq : AnalyticAt ℂ q 0 := analyticAt_dslope_center (analyticAt_dslope_center au)
  have e : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z/z^2 = u 0/z^2 + deriv u 0/z + q z := by
    filter_upwards [self_mem_nhdsWithin] with z hn
    have v := sub_smul_dslope u 0 z
    have w := sub_smul_dslope (dslope u 0) 0 z
    simp only [sub_zero,smul_eq_mul,dslope_same] at v w
    dsimp only [q]
    field_simp [show z ≠ 0 from hn]
    linear_combination -v - z*w
  obtain ⟨r,hr,rad⟩ := Metric.mem_nhds_iff.mp aq.eventually_analyticAt
  let B := ball (0:ℂ) r
  have dq : DifferentiableOn ℂ q B := fun z hz => (rad hz).differentiableAt.differentiableWithinAt
  let V := fun z : ℂ => wedgeIntegral 0 z q
  have dV {z : ℂ} (hz : z∈B) : HasDerivAt V (q z) z := dq.isConservativeOn.hasDerivAt_wedgeIntegral dq.continuousOn hz
  let f := fun z : ℂ => u z/z^2
  have p0 : HasPunctureResidue f 0 := ⟨P,by simpa only [f,zero_div,sub_zero] using dp⟩
  have p1 : HasPunctureResidue f (deriv u 0) := by
    refine ⟨fun z : ℂ => -(u 0)/z+V z,?_⟩
    filter_upwards [e,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin] with z eq hz hn
    have d : HasDerivAt (fun w : ℂ => -(u 0)/w) (u 0/z^2) z := by
      simpa only [zero_mul,mul_one,zero_sub,neg_neg,id_eq,Pi.div_def] using!
        (hasDerivAt_const z (-(u 0))).div (hasDerivAt_id z) (show z ≠ 0 from hn)
    convert d.add (dV hz) using 1
    change u z/z^2 - deriv u 0/z=_
    rw [eq]
    ring
  have zero := p1.unique p0
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt P (u 0/z^2 + q z) z := by
    filter_upwards [e,dp] with z v h
    simpa only [v,zero,zero_div,add_zero] using h
  obtain ⟨G,aG,eq⟩ := primitive_of_double_pole_expansion aq (by
    simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using data)
  exact ⟨G,aG,by simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using eq⟩

end TwoAxisHelicoid.Paper
