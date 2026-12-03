import TwoAxisHelicoid.PaperHalfplanePole
import TwoAxisHelicoid.AlignedEndDoublePoles

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology

/-- If arbitrarily high real parts occur near the puncture and the logarithm is
univalent over one right half-plane, then the isolated singularity is a simple pole.
No pre-existing meromorphic extension or global properness of the logarithm is needed. -/
theorem simple_pole_of_one_univalent_halfplane {F : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hol : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → DifferentiableAt ℂ F z)
    (high : ∀ A : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), A < (F z).re)
    (inj : InjOn F {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R ∧ B < (F z).re}) :
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) := by
  let D := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R}
  have hDopen : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD : D ∈ 𝓝[≠] (0:ℂ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)] with z hz hr
    exact ⟨norm_pos_iff.mpr hz, mem_ball_zero_iff.mp hr⟩
  have hdiff : DifferentiableOn ℂ F D := fun z hz => (hol z hz.1 hz.2).differentiableWithinAt
  have hhol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z := by
    filter_upwards [hD] with z hz using hol z hz.1 hz.2
  obtain ⟨p, hbig, hp⟩ := ((high B).and_eventually hD).exists
  have hp' : 0 < ‖p‖ := hp.1
  let A := {z : ℂ | z ∈ D ∧ B < (F z).re ∧ ‖p‖/2 < ‖z‖}
  have hA : A ∈ 𝓝 p := by
    have hcont := continuous_re.continuousAt.comp (hol p hp.1 hp.2).continuousAt
    filter_upwards [hDopen.mem_nhds hp, hcont (lt_mem_nhds hbig),
      (isOpen_lt continuous_const continuous_norm).mem_nhds (half_lt_self hp')] with z hz hu hr
    exact ⟨hz, hu, hr⟩
  have notconst : ¬∀ᶠ z in 𝓝 p, F z = F p := by
    intro h
    have ev : ∀ᶠ z in 𝓝[≠] p, z ∈ A ∧ F z = F p ∧ z ≠ p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hA, h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with z hz he hn using ⟨hz, he, hn⟩
    obtain ⟨z, hz, hEq, hn⟩ := ev.exists
    exact hn (inj ⟨hz.1.1,hz.1.2,hz.2.1⟩ ⟨hp.1,hp.2,hbig⟩ hEq)
  have mp := (hdiff.analyticAt (hDopen.mem_nhds hp)).eventually_constant_or_nhds_le_map_nhds.resolve_left notconst
  have hout : F '' A ∈ 𝓝 (F p) := mp (image_mem_map hA)
  obtain ⟨δ,hδ,hcover⟩ := Metric.mem_nhds_iff.mp hout
  have miss : ∀ᶠ z in 𝓝[≠] (0:ℂ), δ ≤ ‖F z - F p‖ := by
    filter_upwards [hD, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (half_pos hp'))] with z hz hnear
    by_contra! hsmall
    obtain ⟨w, hw, eq⟩ := hcover (show F z ∈ ball (F p) δ from by rwa [mem_ball,dist_eq_norm])
    have hg : B < (F z).re := eq ▸ hw.2.1
    have same := inj ⟨hw.1.1,hw.1.2,hw.2.1⟩ ⟨hz.1,hz.2,hg⟩ eq
    exact (not_lt_of_ge (le_of_lt hw.2.2)) (same.symm ▸ mem_ball_zero_iff.mp hnear)
  have mer := meromorphic_puncture_of_omitted_disk hhol hδ miss
  have negative : meromorphicOrderAt F 0 < 0 := by
    by_contra! nonneg
    obtain ⟨a, lim⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg mer).mpr nonneg
    have ev : ∀ᶠ z in 𝓝[≠] (0:ℂ), (F z).re < a.re + 1 :=
      (continuous_re.continuousAt.tendsto.comp lim).eventually (gt_mem_nhds (lt_add_one _))
    exact ((high (a.re+1)).and_eventually ev).exists.elim fun _ ha => (not_lt_of_ge ha.1.le) ha.2
  exact ⟨mer, simple_pole_of_halfplane_injectivity mer negative hR inj⟩

/-- BB11a-style high-|g| geometry on one side of the end implies an actual
double pole of the logarithmic Gauss differential of the immersion. -/
theorem immersion_gauss_double_pole_of_univalent_log_halfplane
    (X : ℂ → Fin 3 → ℝ) (F : ℂ → ℂ) {R B : ℝ} (hR : 0 < R)
    (hol : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → DifferentiableAt ℂ F z)
    (gauss : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → immersionGaussMap X z = exp (F z))
    (largeGauss : ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K < ‖immersionGaussMap X z‖)
    (inj : InjOn F {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R ∧ B < (F z).re}) :
    MeromorphicAt (immersionGaussLogDerivative X) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative X) 0 = ((-2:ℤ):WithTop ℤ) := by
  let D := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R}
  have hDopen : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD : D ∈ 𝓝[≠] (0:ℂ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)] with z hz hr
    exact ⟨norm_pos_iff.mpr hz, mem_ball_zero_iff.mp hr⟩
  have high (t : ℝ) : ∃ᶠ z in 𝓝[≠] (0:ℂ), t < (F z).re := by
    apply ((largeGauss (Real.exp t)).and_eventually hD).mono
    intro z hz
    exact Real.exp_lt_exp.mp (by simpa only [gauss z hz.2.1 hz.2.2, Complex.norm_exp] using hz.1)
  obtain ⟨hm, ho⟩ := simple_pole_of_one_univalent_halfplane hR hol high inj
  have agrees : immersionGaussLogDerivative X =ᶠ[𝓝[≠] (0:ℂ)] deriv F := by
    filter_upwards [hD] with z hz
    have heq : immersionGaussMap X =ᶠ[𝓝 z] (fun q => exp (F q)) := by
      filter_upwards [hDopen.mem_nhds hz] with q hq using gauss q hq.1 hq.2
    have dF := (hol z hz.1 hz.2).hasDerivAt
    rw [immersionGaussLogDerivative, heq.deriv_eq, dF.cexp.deriv, heq.self_of_nhds]
    field_simp
  exact ⟨hm.deriv.congr agrees.symm, (meromorphicOrderAt_congr agrees).trans
    (meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (n := (-1:ℤ)) (by norm_num) ho)⟩

end TwoAxisHelicoid.Paper
