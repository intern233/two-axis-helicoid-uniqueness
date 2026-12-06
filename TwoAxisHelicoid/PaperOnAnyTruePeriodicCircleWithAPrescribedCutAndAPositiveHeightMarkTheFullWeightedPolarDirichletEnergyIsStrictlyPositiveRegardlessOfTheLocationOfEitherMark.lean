import TwoAxisHelicoid.PaperAQuarterPowerPositivePhysicalHeightTraceWithOneZeroOnEveryCircleCannotSupportPositiveEnergyForTheExactWeightedFluxIdentityOfItsSquaredPositivePart
import Mathlib.MeasureTheory.Measure.OpenPos
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory
open scoped Topology Interval

theorem a_nonconstant_periodic_circle_trace_having_a_true_zero_and_a_positive_mark_has_strictly_positive_full_weighted_polar_energy
    (v t r w:ℝ→ℝ){k:ℝ}(kp:0<k)(per:Periodic v k)(der:∀θ,HasDerivAt v (t θ) θ)
    (tc:Continuous t)(rc:ContinuousOn r (Icc 0 k))(wc:ContinuousOn w (Icc 0 k))
    (wp:∀θ∈Icc (0:ℝ) k,0<w θ)(cut:∃θ,v θ=0)(hot:∃θ,0<v θ):
    0<∫ θ in (0:ℝ)..k,w θ*((t θ)^2+(r θ)^2):=by
  let D:=fun θ=>w θ*((t θ)^2+(r θ)^2)
  have dc:ContinuousOn D (Icc 0 k):=wc.mul ((tc.continuousOn.pow 2).add (rc.pow 2))
  have di:IntervalIntegrable D volume 0 k:=dc.intervalIntegrable_of_Icc kp.le
  have nn(y:ℝ)(yk:y∈Icc 0 k):0≤D y:=mul_nonneg (wp y yk).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have nonneg:0≤∫ y in (0:ℝ)..k,D y:=intervalIntegral.integral_nonneg kp.le nn
  by_contra! small
  have ze:(∫ y in (0:ℝ)..k,D y)=0:=le_antisymm small nonneg
  have ae:D=ᵐ[volume.restrict (Ioc 0 k)] (fun _=>0):=(intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae kp.le ((ae_restrict_mem measurableSet_Ioc).mono fun y hy=>nn y (Ioc_subset_Icc_self hy)) di).mp ze
  have pts:=Measure.eqOn_Ioc_of_ae_eq volume ae (dc.mono Ioc_subset_Icc_self) continuousOn_const
  have zero(y:ℝ)(yk:y∈Ioc 0 k):t y=0:=by
    have eval:D y=0:=pts yk
    have both: (t y)^2+(r y)^2=0:=(mul_eq_zero.mp eval).resolve_left (wp y (Ioc_subset_Icc_self yk)).ne'
    nlinarith only [both,sq_nonneg (r y),sq_nonneg (t y)]
  have const(y:ℝ)(yk:y∈Icc 0 k):v y=v 0:=by
    rcases yk.1.eq_or_lt with eq|positive
    · rw [←eq]
    obtain ⟨s,ss,dd⟩:=exists_hasDerivAt_eq_slope v t positive (fun z _=>(der z).continuousAt.continuousWithinAt) (fun z _=>der z)
    have zz:=zero s ⟨ss.1,ss.2.le.trans yk.2⟩
    rw [zz] at dd
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp dd.symm).resolve_right (sub_ne_zero.mpr positive.ne'))
  have every(y:ℝ):v y=v 0:=by
    let j:=⌊y/k⌋
    have low:0≤y-(j:ℝ)*k:=sub_nonneg.mpr ((le_div_iff₀ kp).mp (Int.floor_le _))
    have high:y-(j:ℝ)*k≤k:=by have cmp: y<((j:ℝ)+1)*k:=(div_lt_iff₀ kp).mp (Int.lt_floor_add_one _);linarith only [cmp]
    exact (per.sub_int_mul_eq (x:=y) j).symm.trans (const _ ⟨low,high⟩)
  obtain ⟨a,va⟩:=cut
  obtain ⟨b,vb⟩:=hot
  linarith only [every a,every b,va,vb]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonconstant_periodic_circle_trace_having_a_true_zero_and_a_positive_mark_has_strictly_positive_full_weighted_polar_energy
