import TwoAxisHelicoid.PaperCutoffCauchyParametrix
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology MeasureTheory
open scoped ContDiff Topology

variable (K : Set ℂ) [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]

/-- The Cauchy integral of continuous data on an arbitrary compact source is
holomorphic on the whole complement. The source measure need only be finite. -/
theorem spinCompactCauchyIntegral_holomorphic (f : C(K,ℂ)) :
    AnalyticOnNhd ℂ (fun z : ℂ=>∫ w : K,(z-w.val)⁻¹*f w ∂μ) Kᶜ := by
  have Kc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  apply DifferentiableOn.analyticOnNhd _ Kc.isClosed.isOpen_compl
  intro z hz
  obtain ⟨r,rpos,rs⟩ := nhds_basis_closedBall.mem_iff.1 (Kc.isClosed.isOpen_compl.mem_nhds hz)
  let V := closedBall z r
  let F := fun (x : ℂ) (w : K) => (x-w.val)⁻¹*f w
  let D := fun (x : ℂ) (w : K) => -((x-w.val)^2)⁻¹*f w
  have nz (x : ℂ) (hx : x∈V) (w : K) : x-w.val≠0 := sub_ne_zero.mpr (fun eq=> (rs hx) (eq ▸ w.property))
  have zV : z∈V := mem_closedBall_self rpos.le
  have contF (x : ℂ) (hx : x∈V) : Continuous (F x) :=
    ((continuous_const.sub continuous_subtype_val).inv₀ (nz x hx)).mul f.continuous
  have contD (x : ℂ) (hx : x∈V) : Continuous (D x) :=
    (((continuous_const.sub continuous_subtype_val).pow 2).inv₀ (fun w=>pow_ne_zero _ (nz x hx w))).neg.mul f.continuous
  have cp : IsCompact (V ×ˢ (univ : Set K)) := (isCompact_closedBall z r).prod isCompact_univ
  have cd : ContinuousOn (fun xw : ℂ × K=> D xw.1 xw.2) (V ×ˢ (univ : Set K)) := by
    apply ContinuousOn.mul _ (f.continuous.comp continuous_snd).continuousOn
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀
    · exact (((continuous_fst.sub (continuous_subtype_val.comp continuous_snd)).pow 2)).continuousOn
    · exact fun xw hx=>pow_ne_zero _ (nz xw.1 hx.1 xw.2)
  obtain ⟨B,bound⟩ := cp.exists_bound_of_continuousOn cd
  have d (w : K) (x : ℂ) (hx : x∈V) : HasDerivAt (F · w) (D x w) x := by
    simpa [F,D,div_eq_mul_inv] using (((hasDerivAt_id x).sub_const w.val).inv (nz x hx w)).mul_const (f w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (μ:=μ)
    (closedBall_mem_nhds z rpos) ((show ∀ᶠ x in 𝓝 z,x∈V from closedBall_mem_nhds z rpos).mono
      (fun x hx=>(contF x hx).aestronglyMeasurable))
    ((contF z zV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (contD z zV).aestronglyMeasurable (ae_of_all _ (fun w x hx=>bound (x,w) ⟨hx,mem_univ _⟩))
    (integrable_const B) (ae_of_all _ d)).2.differentiableAt.differentiableWithinAt

/-- The commutator of the cutoff and the Cauchy transform sends continuous
data to a globally smooth function, independently of intersections with the source. -/
theorem spinCutoffCauchyError_smooth (f : C(K,ℂ)) (cut : ℂ → ℂ) (hc : ContDiff ℝ ∞ cut)
    (one : ∀ z∈K, cut =ᶠ[𝓝 z] (fun _=>1)) :
    ContDiff ℝ ∞ (fun z : ℂ=>spinDbar cut z * ((Real.pi:ℂ)⁻¹ * ∫ w : K,(z-w.val)⁻¹*f w ∂μ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : z∈K
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(one z h).eventually_nhds] with w hw
    change cut =ᶠ[𝓝 w] (fun _=>1) at hw
    have eq := hw.fderiv_eq (𝕜:=ℝ)
    unfold spinDbar
    simp [eq]
  · have sm : ContDiff ℝ ∞ (spinDbar cut) := by
      have ev (v : ℂ) := (hc.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
      exact ((ev 1).add (contDiff_const.mul (ev I))).div_const _
    have hol := spinCompactCauchyIntegral_holomorphic K μ f z h
    exact sm.contDiffAt.mul (contDiffAt_const.mul ((hol.contDiffAt).restrict_scalars ℝ))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactCauchyIntegral_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinCutoffCauchyError_smooth
