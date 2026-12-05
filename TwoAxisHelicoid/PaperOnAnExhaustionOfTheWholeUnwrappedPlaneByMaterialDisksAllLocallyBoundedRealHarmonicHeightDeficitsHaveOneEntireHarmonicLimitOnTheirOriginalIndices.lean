import TwoAxisHelicoid.PaperLocalUniformLimitsOfActuallyBoundedRealHarmonicFieldsOnAnExhaustingDiskExistOnTheOriginalUltrafilterWithoutAnyImaginaryPrimitiveBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology
theorem a_locally_bounded_exhausting_family_of_actual_real_harmonic_observables_on_the_unwrapped_plane_has_one_entire_harmonic_locally_uniform_limit_on_the_same_ultrafilter
    {ι:Type*}(l:Ultrafilter ι)(u:ι→ℂ→ℝ)
    (good:∀r:ℝ,∃B:ℝ,∀ᶠ i in (l:Filter ι),HarmonicOnNhd (u i) (ball 0 r) ∧ ∀z∈ball 0 r,|u i z| ≤ B):
    ∃v:ℂ→ℝ,HarmonicOnNhd v univ ∧ ∀r:ℝ,TendstoLocallyUniformlyOn u v (l:Filter ι) (ball 0 r):=by
  let v(z:ℂ):=limUnder (l:Filter ι) (fun i=>u i z)
  have each(r:ℝ):HarmonicOnNhd v (ball 0 r) ∧ TendstoLocallyUniformlyOn u v (l:Filter ι) (ball 0 r):=by
    obtain ⟨B,hB⟩:=good r
    obtain ⟨f,lf,hf⟩:=genuinely_bounded_real_harmonic_observables_on_a_fixed_open_disk_have_a_harmonic_locally_uniform_limit_on_the_same_ultrafilter l u hB
    have eq:EqOn v f (ball 0 r):=fun z hz=>(lf.tendsto_at hz).limUnder_eq
    refine ⟨?_,lf.congr_right eq.symm⟩
    intro z hz
    have germ:v =ᶠ[𝓝 z] f:=by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using eq hw
    apply (harmonicAt_congr_nhds germ).mpr
    exact hf z hz
  refine ⟨v,fun z _=>(each (‖z‖+1)).1 z (mem_ball_zero_iff.mpr (by linarith)),fun r=>(each r).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_locally_bounded_exhausting_family_of_actual_real_harmonic_observables_on_the_unwrapped_plane_has_one_entire_harmonic_locally_uniform_limit_on_the_same_ultrafilter
