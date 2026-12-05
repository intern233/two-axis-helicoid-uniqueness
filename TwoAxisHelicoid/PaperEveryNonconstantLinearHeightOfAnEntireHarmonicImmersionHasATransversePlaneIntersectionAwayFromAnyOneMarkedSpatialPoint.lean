import TwoAxisHelicoid.PaperHarmonicCriticalZeroFiber
import TwoAxisHelicoid.PaperHalfspaceEntireLiouville
import TwoAxisHelicoid.PaperFilledParameterTestReduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex InnerProductSpace Function
open scoped Topology ContDiff RealInnerProductSpace

private theorem every_point_fiber_of_an_entire_harmonic_immersion_is_countable
    {Z:ℂ→E3}(harm:∀z,HarmonicAt Z z)(imm:∀z,Injective (fderiv ℝ Z z))(v:E3):
    {w:ℂ|Z w=v}.Countable:=by
  let T:={w:ℂ|Z w=v}
  have disc:IsDiscrete T:=by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    let D:=fderiv ℝ Z p
    obtain ⟨L,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (imm p))
    let P:=L.toContinuousLinearMap
    have iden:P.comp D=(ContinuousLinearEquiv.refl ℝ ℂ:ℂ→L[ℝ]ℂ):=by
      ext x;exact LinearMap.congr_fun left x
    have sm:=(harm p).1.hasStrictFDerivAt (by norm_num)
    have dx:=P.hasStrictFDerivAt.comp p sm
    change HasStrictFDerivAt (P ∘ Z) (P.comp D) p at dx
    rw [iden] at dx
    let e:=dx.toOpenPartialHomeomorph (P ∘ Z)
    have src:p∈e.source:=dx.mem_toOpenPartialHomeomorph_source
    refine ⟨e.source,e.open_source,?_⟩
    ext q
    constructor
    · rintro ⟨hq,qv⟩
      apply e.injOn hq src
      exact congrArg P ((show Z q=v from qv).trans (show Z p=v from hp).symm)
    · rintro rfl;exact ⟨src,hp⟩
  exact (HereditarilyLindelofSpace.isLindelof T).countable_of_isDiscrete disc

theorem every_nonconstant_linear_height_of_an_entire_harmonic_immersion_meets_its_zero_plane_transversely_away_from_the_spatial_origin
    {Z:ℂ→E3}(harm:∀z,HarmonicAt Z z)(imm:∀z,Injective (fderiv ℝ Z z))
    (L:E3→L[ℝ]ℝ)(non:∃p q,L (Z p)≠L (Z q)):
    ∃z,Z z≠0 ∧ L (Z z)=0 ∧ fderiv ℝ (L ∘ Z) z≠0:=by
  let h:=L ∘ Z
  have hh(z):HarmonicAt h z:=(harm z).comp_CLM L
  have cont:Continuous h:=continuous_iff_continuousAt.mpr (fun z=>(hh z).1.continuousAt)
  have pos:∃p,0<h p:=by
    by_contra! bad
    obtain ⟨p,q,ne⟩:=non
    apply ne (neg_injective (nonnegative_entire_harmonic_constant (fun z=>(hh z).neg) (fun z=>neg_nonneg.mpr (bad z)) p q))
  have neg:∃q,h q<0:=by
    by_contra! bad
    obtain ⟨p,q,ne⟩:=non
    exact ne (nonnegative_entire_harmonic_constant hh bad p q)
  obtain ⟨p,hp⟩:=pos
  obtain ⟨q,hq⟩:=neg
  let U:={w:ℂ|Z w=0}ᶜ
  have legal(w:ℂ)(ne:h w≠0):w∈U:=by
    intro zero;apply ne;change L (Z w)=0;rw [show Z w=0 from zero,map_zero]
  have count:=every_point_fiber_of_an_entire_harmonic_immersion_is_countable harm imm 0
  have rank:1<Module.rank ℝ ℂ:=Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex];decide)
  obtain ⟨z,uz,zero⟩:=(count.isPathConnected_compl_of_one_lt_rank rank).isConnected.isPreconnected.intermediate_value (legal q hq.ne) (legal p hp.ne') cont.continuousOn ⟨hq.le,hp.le⟩
  by_contra! bad
  have nz:Z z≠0:=uz
  obtain ⟨r,rp,apart⟩:=Metric.mem_nhds_iff.mp ((harm z).1.continuousAt.eventually_ne nz)
  have localZero:=harmonic_zero_on_disk_of_only_critical_zeros (fun w _=>hh w) (mem_ball_self rp) zero
    (fun w hw hw0=>bad w (apart hw) hw0)
  have nh:h=ᶠ[𝓝 z] (fun _=>0):=eventually_of_mem (ball_mem_nhds z rp) localZero
  have an:AnalyticOnNhd ℝ h univ:=fun w _=>_root_.HarmonicAt.analyticAt (hh w)
  have all:=an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℝ))) isPreconnected_univ (mem_univ z) nh
  exact hp.ne' (all (mem_univ p))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonconstant_linear_height_of_an_entire_harmonic_immersion_meets_its_zero_plane_transversely_away_from_the_spatial_origin
