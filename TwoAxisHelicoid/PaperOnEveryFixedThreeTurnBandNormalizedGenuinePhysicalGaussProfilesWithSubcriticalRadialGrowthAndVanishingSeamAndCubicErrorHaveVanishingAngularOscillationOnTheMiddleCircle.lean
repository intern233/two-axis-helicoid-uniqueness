import TwoAxisHelicoid.PaperLocallyBoundedPhysicalGaussProfilesWithUniformLocalGradientBoundsHaveActualHolomorphicLimitsOnAFixedThreeTurnStripAndOnlyAConstantLimitIfTheirNormalizedFullTurnDefectsVanish
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff
/-- Convergence includes all marks simultaneously on the compact physical
circle. Only three turns are used in the compactness argument. -/
theorem subcritical_normalized_gauss_profiles_on_a_fixed_three_turn_strip_with_vanishing_true_seam_and_cauchy_riemann_errors_have_vanishing_oscillation_on_the_whole_middle_circle
    {ι:Type*}(l:Ultrafilter ι)(F:ι→ℂ→ℂ){β B:ℝ}(sk:β<1):
    let k:=2*Real.pi
    let U:Set ℂ:={z|z.im∈Ioo (-k) (2*k)}
    let τ:ℂ:=(k:ℂ)*I
    (∀z∈U,∀ᶠ i in (l:Filter ι),‖F i z‖≤B*Real.exp (β*|z.re|)) →
    (∀x∈U,∃r>0,ball x r⊆U ∧ ∃C:ℝ,∀ᶠ i in (l:Filter ι),∀y∈ball x r,
      ‖F i y‖≤C ∧ DifferentiableAt ℝ (F i) y ∧ ‖fderiv ℝ (F i) y‖≤C) →
    (∀K:Set ℂ,IsCompact K→K⊆U→∀ε>0,∀ᶠ i in (l:Filter ι),∀z∈K,ContDiffAt ℝ 1 (F i) z ∧ ‖I*fderiv ℝ (F i) z 1-fderiv ℝ (F i) z I‖≤ε) →
    (∀z∈U,z+τ∈U→Tendsto (fun i=>F i (z+τ)-F i z) (l:Filter ι) (𝓝 0)) →
    ∀ε>0,∀ᶠ i in (l:Filter ι),∀s∈Icc (0:ℝ) k,∀t∈Icc (0:ℝ) k,‖F i ((s:ℂ)*I)-F i ((t:ℂ)*I)‖≤ε:=by
  intro k U τ cap disks err seam
  have op:IsOpen U:=isOpen_Ioo.preimage Complex.continuous_im
  obtain ⟨g,conv,diff⟩:=a_family_of_physical_gauss_fields_with_local_bounds_on_its_differentials_and_vanishing_cauchy_riemann_errors_has_a_holomorphic_limit_on_its_actual_open_window l F op disks err
  obtain ⟨c,law⟩:=on_a_fixed_three_turn_strip_a_holomorphic_limit_of_physical_gauss_profiles_with_vanishing_full_turn_difference_and_subcritical_radial_growth_is_constant F g sk diff
    (fun z hz=>conv.tendsto_at hz) seam (fun z hz=>le_of_tendsto (conv.tendsto_at hz).norm (cap z hz))
  let Y:=fun s:ℝ=>(s:ℂ)*I
  let K:=Y '' Icc (0:ℝ) k
  have comp:IsCompact K:=isCompact_Icc.image (by dsimp [Y];fun_prop)
  have sub:K⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    change ((s:ℂ)*I).im∈Ioo (-k) (2*k)
    have kp:0<k:=by dsimp [k];positivity
    simp only [Complex.mul_I_im,Complex.ofReal_re,mem_Ioo]
    constructor <;> linarith only [hs.1,hs.2,kp]
  have near:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact comp).mp (conv.mono sub)
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp near (ε/2) (half_pos ep)] with i hi s hs t ht
  have get(v:ℝ)(hv:v∈Icc (0:ℝ) k):dist c (F i (Y v))<ε/2:=by
    have mem:Y v∈K:=⟨v,hv,rfl⟩
    simpa only [law _ (sub mem)] using hi _ mem
  have tri:=dist_triangle (F i (Y s)) c (F i (Y t))
  rw [dist_comm (F i (Y s)) c] at tri
  rw [←dist_eq_norm]
  exact tri.trans (by linarith only [get s hs,get t ht])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.subcritical_normalized_gauss_profiles_on_a_fixed_three_turn_strip_with_vanishing_true_seam_and_cauchy_riemann_errors_have_vanishing_oscillation_on_the_whole_middle_circle
