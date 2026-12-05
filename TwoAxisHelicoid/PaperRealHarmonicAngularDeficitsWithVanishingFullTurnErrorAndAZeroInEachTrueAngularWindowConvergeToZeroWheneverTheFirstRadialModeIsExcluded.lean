import TwoAxisHelicoid.PaperOnAnExhaustionOfTheWholeUnwrappedPlaneByMaterialDisksAllLocallyBoundedRealHarmonicHeightDeficitsHaveOneEntireHarmonicLimitOnTheirOriginalIndices
import Mathlib.Topology.UniformSpace.UniformApproximation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology
/-- Oscillation at a marked angle cannot survive the limit of almost periodic real harmonic deficits. A moving testing angle in each whole turn suffices. -/
theorem real_harmonic_angular_deficits_with_vanishing_turn_defect_and_a_moving_zero_on_each_angular_interval_vanish_at_every_fixed_logarithmic_position
    {ι:Type*}(l:Ultrafilter ι)(u:ι→ℂ→ℝ)
    (good:∀r:ℝ,∃B:ℝ,∀ᶠ i in (l:Filter ι),HarmonicOnNhd (u i) (ball 0 r) ∧ ∀z∈ball 0 r,|u i z| ≤ B)
    {B k:ℝ}(bp:0<B)(kp:0≤k)(small:k<1)
    (rate:∀z:ℂ,0≤z.im → z.im≤2*Real.pi → ∀ᶠ i in (l:Filter ι),|u i z| ≤ B*Real.exp (k*|z.re|))
    (shift:∀z:ℂ,Tendsto (fun i=>u i (z+2*Real.pi*I)-u i z) (l:Filter ι) (𝓝 0))
    (test:∀x:ℝ,∃t:ι→ℝ,(∀ᶠ i in (l:Filter ι),t i∈Icc 0 (2*Real.pi)) ∧ Tendsto (fun i=>u i ((x:ℂ)+(t i:ℂ)*I)) (l:Filter ι) (𝓝 0)):
    ∀z:ℂ,Tendsto (fun i=>u i z) (l:Filter ι) (𝓝 0):=by
  obtain ⟨v,hv,conv⟩:=a_locally_bounded_exhausting_family_of_actual_real_harmonic_observables_on_the_unwrapped_plane_has_one_entire_harmonic_locally_uniform_limit_on_the_same_ultrafilter l u good
  have pt(z:ℂ):Tendsto (fun i=>u i z) (l:Filter ι) (𝓝 (v z)):=(conv (‖z‖+1)).tendsto_at (mem_ball_zero_iff.mpr (by linarith))
  have per:Periodic v (2*Real.pi*I):=fun z=>sub_eq_zero.mp (tendsto_nhds_unique ((pt (z+2*Real.pi*I)).sub (pt z)) (shift z))
  have growth(z:ℂ):|v z| ≤ B*Real.exp (k*|z.re|):=by
    let p:ℝ:=2*Real.pi
    have pp:0<p:=by dsimp [p];positivity
    let n:ℤ:=⌊z.im/p⌋
    let w:ℂ:=z+((-n:ℤ):ℂ)*(2*Real.pi*I)
    have rim:w.im=z.im-(n:ℝ)*p:=by simp [w,p,Complex.mul_im,Complex.mul_re];ring
    have rre:w.re=z.re:=by simp [w,Complex.mul_re,Complex.mul_im]
    have val:v w=v z:=per.int_mul (-n) z
    have m:=le_of_tendsto (pt w).abs (rate w (rim ▸ Int.sub_floor_div_mul_nonneg z.im pp) ((rim ▸ Int.sub_floor_div_mul_lt z.im pp).le))
    simpa [val,rre] using m
  obtain ⟨a,b,form⟩:=an_entire_real_harmonic_full_turn_periodic_function_with_strictly_subunit_radial_growth_is_affine_in_the_logarithmic_radius v hv per bp kp small growth
  have allx(x:ℝ):a*x+b=0:=by
    obtain ⟨t,bounded,vanish⟩:=test x
    obtain ⟨q,_,h⟩:=isCompact_Icc.ultrafilter_le_nhds' (l.map t) bounded
    let w:ℂ:=(x:ℂ)+(q:ℂ)*I
    have hm:Tendsto (fun i=>(x:ℂ)+(t i:ℂ)*I) (l:Filter ι) (𝓝 w):=tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const _)
    have inner:w∈ball 0 (‖w‖+1):=mem_ball_zero_iff.mpr (by linarith)
    have lim: Tendsto (fun i=>u i ((x:ℂ)+(t i:ℂ)*I)) (l:Filter ι) (𝓝 (v w)):=(conv _).tendsto_comp ((hv w (mem_univ _)).1.continuousAt.continuousWithinAt) inner ((isOpen_ball.nhdsWithin_eq inner) ▸ hm)
    simpa [form,w] using tendsto_nhds_unique lim vanish
  intro z
  simpa [form,allx] using pt z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_harmonic_angular_deficits_with_vanishing_turn_defect_and_a_moving_zero_on_each_angular_interval_vanish_at_every_fixed_logarithmic_position
