import TwoAxisHelicoid.PaperOmittedRealSegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Bornology
open scoped Topology
/-- A holomorphic punctured germ extends meromorphically whenever its
square does. The finite and infinite limits of the square each give
a concrete segment omitted by the original germ. -/
theorem a_holomorphic_puncture_with_meromorphic_square_is_meromorphic
    {f:ℂ→ℂ}(hol:∀ᶠ z in 𝓝[≠](0:ℂ),DifferentiableAt ℂ f z)
    (sq:MeromorphicAt (fun z=>f z^2) 0):MeromorphicAt f 0:=by
  by_cases neg:meromorphicOrderAt (fun z=>f z^2) 0<0
  · have inf:Tendsto (fun z=>‖f z^2‖) (𝓝[≠](0:ℂ)) atTop:=
      tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg neg)
    apply meromorphic_of_avoided_real_segment (a:=0) (b:=1) zero_lt_one hol
    filter_upwards [inf.eventually (eventually_gt_atTop (1:ℝ))] with z large a ha eq
    change 1<‖f z^2‖ at large
    rw [eq,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1] at large
    exact (not_lt_of_ge (by simpa using pow_le_pow_left₀ ha.1 ha.2 2)) large
  · obtain ⟨v,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg sq (le_of_not_gt neg)
    have small:∀ᶠ z in 𝓝[≠](0:ℂ),‖f z^2‖<‖v‖+1:=lim.norm.eventually (Iio_mem_nhds (by linarith))
    apply meromorphic_of_avoided_real_segment (a:=‖v‖+2) (b:=‖v‖+3) (by linarith) hol
    filter_upwards [small] with z hz a ha eq
    have av:‖v‖+2≤a:=ha.1
    have aa:0≤a:=by linarith only [av,norm_nonneg v]
    rw [eq,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg aa] at hz
    nlinarith [norm_nonneg v,sq_nonneg (a-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_puncture_with_meromorphic_square_is_meromorphic
