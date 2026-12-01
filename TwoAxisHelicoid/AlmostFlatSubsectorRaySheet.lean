import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetLevel

/-!
# CM I Cor II.1.23, step T9: the planar ray-sheet lemma (A8)

CM leave the last step of Cor II.1.23 ("which gives `Σ_d`") to the reader. This module
proves it as a surface-free planar statement.

Let `F` be smooth on a neighbourhood of the box `[t₀, t₁] × [s₀, s₁]` and preserve
orientation (`AlmostFlatRaySheetData`). Assume:
* every ray direction `∂_t F` is within `η ≤ 1/10` of `e^{iβ(s)}`, with `β` continuous;
* the base curve lies in the disk of radius `c`;
* `β` turns by at least `2πN + 2`;
* `0 < ρ₁`, `4c ≤ ρ₁ < ρ₂ ≤ (t₁ - t₀)(1 - η) - c`.

Then `almost_flat_ray_sheet_graph` gives a smooth injective `Ψ` on the log-polar region
`log ρ₁ < re w < log ρ₂`, `β(s₀) + 1 < im w < β(s₀) + 1 + 2πN` with `F (Ψ w) = e^w`.
So the sector contains an `N`-valued graph over the annulus `ρ₁ < |x| < ρ₂`, whose
sheets are distinct points of the parameter box.
It also gives the distance witness `(Ψ w).re - t₀ ≤ (e^{re w} + c)/(1 - η)` and the
reverse bound `e^{re w} ≤ (1 + η)((Ψ w).re - t₀) + c`.

Proof (monotone route, blueprint §3 A8):
* `L = log (F e^{-iβ}) + iβ` is a smooth logarithm of `F` on the outer box.
* Each level `‖F‖ = r` is a graph over `s`, and `im L` increases strictly along it
  (`AlmostFlatRaySheetData.level_curve`).
* The angle stays within `π/6` of `β`, so the intermediate value theorem gives a
  preimage of every `w` (`exists_preimage`).
* Monotonicity makes `L` injective on the sheet (`log_injOn`), so `Ψ` is the inverse of
  `L` there.
* `Ψ` is smooth because it agrees with the inverse-function-theorem inverse of `L`.

Injectivity of `F` itself is neither assumed nor claimed.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ContDiff Topology

namespace AlmostFlatRaySheetData

variable {F : ℂ → ℂ} {W : Set ℂ} {β : ℝ → ℝ} {t₀ t₁ s₀ s₁ η c : ℝ}

/-- The logarithm is injective on the sheet `ρ₁ < ‖F‖ < ρ₂` of the outer box. -/
theorem log_injOn (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {ρ₁ ρ₂ : ℝ}
    (inner : 4 * c ≤ ρ₁) (outer : ρ₂ ≤ (t₁ - t₀) * (1 - η) - c) :
    InjOn (almostFlatRaySheetLog F β)
      (almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∩ (fun z => ‖F z‖) ⁻¹' Ioo ρ₁ ρ₂) := by
  intro z hz z' hz' same
  have hre := congrArg Complex.re same
  rw [almost_flat_ray_sheet_log_re, almost_flat_ray_sheet_log_re] at hre
  have positive : ∀ y ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∩ (fun z => ‖F z‖) ⁻¹' Ioo ρ₁ ρ₂,
      ‖F y‖ ∈ Ioi (0 : ℝ) := by
    intro y hy
    have hc := data.c_nonneg
    have h := hy.2.1
    show 0 < ‖F y‖
    linarith
  have normEqual : ‖F z‖ = ‖F z'‖ := Real.log_injOn_pos (positive z hz) (positive z' hz') hre
  have comm : (t₁ - t₀) * (1 - η) = (1 - η) * (t₁ - t₀) := mul_comm _ _
  obtain ⟨h, -, unique, -, mono⟩ := data.level_curve (r := ‖F z‖)
    (by linarith [hz.2.1]) (by linarith [hz.2.2])
  have e₁ : h z.im = z := unique z hz.1 rfl
  have e₂ : h z'.im = z' := unique z' hz'.1 normEqual.symm
  have ims : z.im = z'.im := by
    apply mono.injOn ⟨hz.1.2.2.1, hz.1.2.2.2⟩ ⟨hz'.1.2.2.1, hz'.1.2.2.2⟩
    simp only [e₁, e₂]
    exact congrArg Complex.im same
  calc z = h z.im := e₁.symm
    _ = h z'.im := by rw [ims]
    _ = z' := e₂

/-- Every point of the log-polar window has a preimage under `L` on the sheet. -/
theorem exists_preimage (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {ρ₁ ρ₂ : ℝ}
    {N : ℕ} (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (positive : 0 < ρ₁)
    (inner : 4 * c ≤ ρ₁) (outer : ρ₂ ≤ (t₁ - t₀) * (1 - η) - c) (hρ : ρ₁ < ρ₂) {w : ℂ}
    (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N) :
    ∃ z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∩ (fun z => ‖F z‖) ⁻¹' Ioo ρ₁ ρ₂,
      almostFlatRaySheetLog F β z = w := by
  have radius := mem_almostFlatLogRegion_exp_re positive (positive.trans hρ) hw
  have comm : (t₁ - t₀) * (1 - η) = (1 - η) * (t₁ - t₀) := mul_comm _ _
  obtain ⟨h, mem, -, continuous, mono⟩ := data.level_curve (r := Real.exp w.re)
    (by linarith [radius.1]) (by linarith [radius.2])
  have piSmall : Real.pi / 6 < 1 := by linarith [Real.pi_le_four]
  have angleBound : ∀ s ∈ Ioo s₀ s₁,
      |(almostFlatRaySheetLog F β (h s)).im - β s| ≤ Real.pi / 6 := by
    intro s hs
    obtain ⟨hz, hnorm, him⟩ := mem s hs
    have bound := data.angle hz (by rw [hnorm]; linarith [radius.1])
    rwa [him] at bound
  have startTendsto : Tendsto β (𝓝[>] s₀) (𝓝 (β s₀)) := by
    have h₀ : Tendsto β (𝓝[Ioo s₀ s₁] s₀) (𝓝 (β s₀)) :=
      (data.continuousβ s₀ ⟨le_rfl, data.ordered.le⟩).mono
        (Ioo_subset_Icc_self (a := s₀) (b := s₁))
    rwa [nhdsWithin_Ioo_eq_nhdsGT data.ordered] at h₀
  have endTendsto : Tendsto β (𝓝[<] s₁) (𝓝 (β s₁)) := by
    have h₁ : Tendsto β (𝓝[Ioo s₀ s₁] s₁) (𝓝 (β s₁)) :=
      (data.continuousβ s₁ ⟨data.ordered.le, le_rfl⟩).mono
        (Ioo_subset_Icc_self (a := s₀) (b := s₁))
    rwa [nhdsWithin_Ioo_eq_nhdsLT data.ordered] at h₁
  obtain ⟨sa, hβa, hsa⟩ := ((startTendsto.eventually
    (gt_mem_nhds (show β s₀ < β s₀ + (1 - Real.pi / 6) by linarith))).and
      (Ioo_mem_nhdsGT data.ordered)).exists
  obtain ⟨sb, hβb, hsb⟩ := ((endTendsto.eventually
    (lt_mem_nhds (show β s₁ - (1 - Real.pi / 6) < β s₁ by linarith))).and
      (Ioo_mem_nhdsLT data.ordered)).exists
  have ga : (almostFlatRaySheetLog F β (h sa)).im < w.im := by
    have bound := (abs_le.mp (angleBound sa hsa)).2
    linarith [hw.2.2.1]
  have gb : w.im < (almostFlatRaySheetLog F β (h sb)).im := by
    have bound := (abs_le.mp (angleBound sb hsb)).1
    linarith [hw.2.2.2]
  have order : sa < sb := by
    by_contra hle
    push Not at hle
    have hmono : (almostFlatRaySheetLog F β (h sb)).im ≤ (almostFlatRaySheetLog F β (h sa)).im :=
      mono.monotoneOn hsb hsa hle
    linarith
  obtain ⟨s, hs, value⟩ := intermediate_value_Icc order.le
    (continuous.mono (Icc_subset_Ioo hsa.1 hsb.2)) ⟨ga.le, gb.le⟩
  have hsIoo : s ∈ Ioo s₀ s₁ := ⟨hsa.1.trans_le hs.1, hs.2.trans_lt hsb.2⟩
  obtain ⟨hz, hnorm, -⟩ := mem s hsIoo
  refine ⟨h s, ⟨hz, ?_⟩, ?_⟩
  · show ‖F (h s)‖ ∈ Ioo ρ₁ ρ₂
    rw [hnorm]
    exact radius
  · apply Complex.ext
    · rw [almost_flat_ray_sheet_log_re, hnorm, Real.log_exp]
    · exact value

end AlmostFlatRaySheetData

/-- **The planar ray-sheet lemma (CM I Cor II.1.23, step T9).** Almost straight rays
over a turning angular sector produce an `N`-valued graph over the annulus
`ρ₁ < |x| < ρ₂`: a smooth injective `Ψ` on the log-polar region with `F ∘ Ψ = exp`,
located in the box, with the two distance bounds along the rays. Injectivity means
that the `N` sheets are distinct points of the parameter box. -/
theorem almost_flat_ray_sheet_graph {F : ℂ → ℂ} {W : Set ℂ} {β : ℝ → ℝ}
    {t₀ t₁ s₀ s₁ η c ρ₁ ρ₂ : ℝ} {N : ℕ}
    (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c)
    (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (positive : 0 < ρ₁)
    (inner : 4 * c ≤ ρ₁) (outer : ρ₂ ≤ (t₁ - t₀) * (1 - η) - c) (hρ : ρ₁ < ρ₂) :
    ∃ Ψ : ℂ → ℂ, InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N) ∧
      ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N,
        Ψ w ∈ almostFlatBox t₀ t₁ s₀ s₁ ∧ F (Ψ w) = Complex.exp w ∧ ContDiffAt ℝ ∞ Ψ w ∧
          (Ψ w).re - t₀ ≤ (Real.exp w.re + c) / (1 - η) ∧
          Real.exp w.re ≤ (1 + η) * ((Ψ w).re - t₀) + c := by
  set S := almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∩ (fun z => ‖F z‖) ⁻¹' Ioo ρ₁ ρ₂
  have chooser : ∀ w, ∃ z, w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N →
      z ∈ S ∧ almostFlatRaySheetLog F β z = w := by
    intro w
    by_cases hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N
    · obtain ⟨z, hz, value⟩ := data.exists_preimage turning positive inner outer hρ hw
      exact ⟨z, fun _ => ⟨hz, value⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose Ψ hΨ using chooser
  have openS : IsOpen S := by
    apply ContinuousOn.isOpen_inter_preimage _ (isOpen_almostFlatBox _ _ _ _) isOpen_Ioo
    intro z hz
    exact (data.contDiffAt (data.outer_mem hz).2.2).continuousAt.norm.continuousWithinAt
  have injective := data.log_injOn inner outer
  refine ⟨Ψ, fun w hw w' hw' same => ?_, fun w hw => ?_⟩
  · rw [← (hΨ w hw).2, ← (hΨ w' hw').2, same]
  obtain ⟨hzS, value⟩ := hΨ w hw
  have hz := hzS.1
  have exponential : F (Ψ w) = Complex.exp w := by rw [← data.exp_log hz, value]
  have normValue : ‖F (Ψ w)‖ = Real.exp w.re := by rw [exponential, Complex.norm_exp]
  obtain ⟨-, -, upper, lower⟩ := data.outer_bounds hz
  have hη := data.small
  refine ⟨data.outer_subset_box hz, exponential, ?_, ?_, by rw [← normValue]; exact upper⟩
  · set z := Ψ w
    have smoothL := data.contDiffAt_log hz
    have radial := data.log_radial_pos hz
    have orient := data.log_orientation hz
    have conjIm : (starRingEnd ℂ (fderiv ℝ (almostFlatRaySheetLog F β) z 1) *
        fderiv ℝ (almostFlatRaySheetLog F β) z I).im =
        (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re *
            (fderiv ℝ (almostFlatRaySheetLog F β) z I).im -
          (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im *
            (fderiv ℝ (almostFlatRaySheetLog F β) z I).re := by
      simp only [mul_im, conj_re, conj_im]
      ring
    rw [conjIm] at orient
    have injectiveD : Function.Injective (fderiv ℝ (almostFlatRaySheetLog F β) z) := by
      rw [injective_iff_map_eq_zero]
      intro v zero
      rw [real_linear_complex_expansion (fderiv ℝ (almostFlatRaySheetLog F β) z) v] at zero
      have hre := congrArg Complex.re zero
      have him := congrArg Complex.im zero
      simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, zero_re,
        zero_im] at hre him
      have vim : v.im * ((fderiv ℝ (almostFlatRaySheetLog F β) z 1).re *
            (fderiv ℝ (almostFlatRaySheetLog F β) z I).im -
          (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im *
            (fderiv ℝ (almostFlatRaySheetLog F β) z I).re) = 0 := by
        linear_combination (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re * him -
          (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im * hre
      have vimZero : v.im = 0 := by
        rcases mul_eq_zero.mp vim with h0 | h0
        · exact h0
        · exact absurd h0 orient.ne'
      rw [vimZero, zero_mul, add_zero] at hre
      have vreZero : v.re = 0 := by
        rcases mul_eq_zero.mp hre with h0 | h0
        · exact h0
        · exact absurd h0 radial.ne'
      exact Complex.ext vreZero vimZero
    let B := almostFlatRaySheetEquiv (fderiv ℝ (almostFlatRaySheetLog F β) z) injectiveD
    have coeB : (B : ℂ →L[ℝ] ℂ) = fderiv ℝ (almostFlatRaySheetLog F β) z :=
      almost_flat_ray_sheet_equiv_coe _ injectiveD
    have derivB : HasFDerivAt (almostFlatRaySheetLog F β) (B : ℂ →L[ℝ] ℂ) z := by
      rw [coeB]
      exact (smoothL.differentiableAt (by simp)).hasFDerivAt
    have strict := smoothL.hasStrictFDerivAt' derivB (by simp)
    let φ := strict.localInverse (almostFlatRaySheetLog F β) B z
    have smoothφ : ContDiffAt ℝ ∞ φ (almostFlatRaySheetLog F β z) :=
      smoothL.to_localInverse derivB (by simp)
    have φinside : ∀ᶠ y in 𝓝 (almostFlatRaySheetLog F β z), φ y ∈ S := by
      have tends := strict.localInverse_continuousAt.tendsto
      rw [strict.localInverse_apply_image] at tends
      exact tends.eventually (openS.mem_nhds hzS)
    have regionNhds : almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N ∈
        𝓝 (almostFlatRaySheetLog F β z) :=
      (isOpen_almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N).mem_nhds (by rw [value]; exact hw)
    have locallyEqual : Ψ =ᶠ[𝓝 (almostFlatRaySheetLog F β z)] φ := by
      filter_upwards [φinside, strict.eventually_right_inverse, regionNhds]
        with y hφ hright hy
      obtain ⟨hΨS, hΨvalue⟩ := hΨ y hy
      exact injective hΨS hφ (hΨvalue.trans hright.symm)
    have smoothΨ : ContDiffAt ℝ ∞ Ψ (almostFlatRaySheetLog F β z) :=
      smoothφ.congr_of_eventuallyEq locallyEqual
    rwa [value] at smoothΨ
  · have positive' : 0 < 1 - η := by linarith
    have comm' : ((Ψ w).re - t₀) * (1 - η) = (1 - η) * ((Ψ w).re - t₀) := mul_comm _ _
    rw [le_div_iff₀ positive', ← normValue]
    linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.log_injOn
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.exists_preimage
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_graph
