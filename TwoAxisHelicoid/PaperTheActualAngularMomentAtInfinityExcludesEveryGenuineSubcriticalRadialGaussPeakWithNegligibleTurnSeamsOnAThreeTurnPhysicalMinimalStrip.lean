import TwoAxisHelicoid.PaperOnAThreeTurnWindowTheTrueCartesianSlopeOfMinimalSpiralsHasVanishingRelativeCircleOscillationAtSubcriticalRadialPeaksWithNegligibleMaterialTurnSeam
import TwoAxisHelicoid.PaperEveryTrueMinimalLogarithmicHalfStripWithSlopesVanishingAtInfinityHasAnActualMarkedInnerSlopeBoundByItsOwnCircleOscillationItsTurnSeamAndItsCubicTail
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

/-- The inner Stokes moment and the compact three-turn blow-up are computed on the very same
physical field. Neither a limiting conformal chart nor a moment bound is assumed. -/
theorem subcritical_forward_bounded_physical_gauss_peaks_are_impossible_on_true_minimal_logarithmic_half_strips_with_negligible_material_seam_and_vanishing_far_slopes
    {ι:Type*}(l:Ultrafilter ι)(h:ι→ℂ→ℝ)(a:ι→ℂ)(b S ρ:ι→ℝ)
    {B C β:ℝ}(bp:∀i,0<b i)(rp:∀i,0<ρ i)(scale:∀i,Complex.exp (a i)=(ρ i:ℂ))
    (Bp:0<B)(cp:0<C)(bn:0≤β)(sk:β<1)(decay:Tendsto b (l:Filter ι) (𝓝 0))
    (sp:∀i,0≤S i)(slow:Tendsto (fun i=>S i/b i) (l:Filter ι) (𝓝 0))
    {Ω:Set ℂ}(op:IsOpen Ω)(cv:Convex ℝ Ω):
    let k:=2*Real.pi
    let U:Set ℂ:={z|z.im∈Ioo (-k) (2*k)}
    let K:=Icc (0:ℝ) k
    let τ:ℂ:=(k:ℂ)*I
    let Z:=physicalSpiralLogPoint
    let p:=fun i z=>materialCartesianSlopeOfLogHeight (h i) 1 (z+a i)
    (∀ A>0,∀ᶠ i in (l:Filter ι),∀z∈U,‖z‖≤A→∀w∈ball (z+a i) 1,ContDiffAt ℝ ∞ (h i) w ∧ coordinateMeanCurvature (logarithmicGraph (h i)) w=0 ∧
       ‖materialCartesianSlopeOfLogHeight (h i) 1 w‖≤(B*Real.exp (β*|z.re|))*b i) →
    (∀z∈U,z+τ∈U→Tendsto (fun i=>‖p i (z+τ)-p i z‖/b i) (l:Filter ι) (𝓝 0)) →
    (∀ᶠ i in (l:Filter ι), (∀z∈Ω,∀w∈ball (z+a i) 1,ContDiffAt ℝ ∞ (h i) w ∧ coordinateMeanCurvature (logarithmicGraph (h i)) w=0 ∧
       ‖materialCartesianSlopeOfLogHeight (h i) 1 w‖≤1/3) ∧
       (∀x≥0,∀t∈K,Z x t∈Ω ∧ ‖p i (Z x t)‖≤C*b i) ∧
       (∀x≥0,‖p i (Z x k)-p i (Z x 0)‖≤S i*Real.exp (-(3/4)*x)) ∧
       (∀v>0,∃T≥0,∀t∈K,‖p i (Z T t)‖≤v) ∧
       (∃t∈K,b i≤2*‖p i (Z 0 t)‖)) → False:=by
  intro k U K τ Z p data seam trueData
  have osc:=subcritical_physical_log_slope_peaks_with_vanishing_true_turn_seam_have_vanishing_relative_cartesian_slope_oscillation_on_the_entire_central_circle l h a b bn sk Bp bp decay data seam
  have kp:0<k:=by dsimp [k];positivity
  have inK:0∈K:=⟨le_rfl,kp.le⟩
  let μ:ℝ:=1/100000
  have mp:0<μ:=by norm_num [μ]
  have es:Tendsto (fun i=>C*b i) (l:Filter ι) (𝓝 0):=by simpa using decay.const_mul C
  have cubes:Tendsto (fun i=>C^3*(b i)^2) (l:Filter ι) (𝓝 0):=by simpa using (decay.pow 2).const_mul (C^3)
  obtain ⟨i,oi,di,sm,ss,cs⟩:=( (osc μ mp).and (trueData.and (((tendsto_order.mp es).2 (1/16) (by norm_num)).and (((tendsto_order.mp slow).2 μ mp).and ((tendsto_order.mp cubes).2 μ mp)))) ).exists
  obtain ⟨charts,all,jump,flat,t,ht,peak⟩:=di
  have zi (s:ℝ):Z 0 s=(s:ℂ)*I:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have ang (s:ℝ)(hs:s∈K):‖p i (Z 0 s)-p i (Z 0 0)‖≤μ*b i:=by simpa only [zi] using oi s hs 0 inK
  have moment:=on_a_genuine_infinite_minimal_logarithmic_strip_with_vanishing_outer_slope_the_inner_mark_is_bounded_by_the_actual_inner_circle_oscillation_the_seam_and_the_cube_of_the_actual_tail_slope op cv (h i) (a i) (rp i) (scale i) (mul_nonneg cp.le (bp i).le) sm.le (sp i) (mul_nonneg mp.le (bp i).le) charts all jump ang flat
  have so: S i<μ*b i:=(div_lt_iff₀ (bp i)).mp ss
  have cubic:(C*b i)^3<μ*b i:=by
    calc
      (C*b i)^3=(C^3*(b i)^2)*b i:=by ring
      _<μ*b i:=mul_lt_mul_of_pos_right cs (bp i)
  have lower:‖p i (Z 0 t)‖-‖p i (Z 0 0)‖≤μ*b i:=(norm_sub_norm_le _ _).trans (ang t ht)
  change ‖p i (Z 0 0)‖≤6000*(S i+μ*b i+(C*b i)^3) at moment
  dsimp [μ] at moment so cubic lower
  linarith only [moment,so,cubic,lower,peak,bp i]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.subcritical_forward_bounded_physical_gauss_peaks_are_impossible_on_true_minimal_logarithmic_half_strips_with_negligible_material_seam_and_vanishing_far_slopes
