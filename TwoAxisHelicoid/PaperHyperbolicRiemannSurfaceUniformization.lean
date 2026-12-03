import TwoAxisHelicoid.PaperHyperbolicGreenPullback
import TwoAxisHelicoid.PaperSingleAccumulationDoublePlaneCover
import TwoAxisHelicoid.RemovableHarmonicPuncture
import TwoAxisHelicoid.EqualModulusHolomorphicGerms
import TwoAxisHelicoid.UnitaryGermContinuation
import TwoAxisHelicoid.UnivalentSurfaceCoordinate
import TwoAxisHelicoid.PlanarRealizationUniformization
import TwoAxisHelicoid.SimplyConnectedPlaneRiemannMap
import TwoAxisHelicoid.DiskMobiusDistance
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hyperbolic Uniformization of Simply Connected Noncompact Riemann Surfaces and Double-Leaf Planarity

Given a connected, noncompact, Hausdorff, simply connected Riemann surface `M` admitting a Perron
Green function (`HasPerronGreenFunction M p`), we construct a global holomorphic map `F : M → ℂ`
with `‖F x‖ = exp (-G_p(x))` using `simply_connected_glue_unitary_germs`, prove `Function.Injective F`
via the Möbius-symmetry Green inequality (requiring no properness assumption on `G_p` at infinity!),
apply `simply_connected_plane_disk_biholomorphism` and an explicit smooth diffeomorphism
`RiemannUnitDisk ≃∞ ℂ` to obtain a smooth diffeomorphism `ℂ ≃∞ M`, and deduce planarity of every
single-accumulation double blowdown leaf whose oriented double-cover component is hyperbolic.
-/

noncomputable section

namespace TwoAxisHelicoid.Paper

open Complex Set Metric Filter Topology Function InnerProductSpace
open scoped Topology ContDiff Manifold Classical RealInnerProductSpace

private theorem locallyPathConnectedSpace_of_chartedSpace_complex
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] :
    LocallyPathConnectedSpace M := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun x r => 0 < r ∧ ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (s := fun x r => (chartAt ℂ x).symm '' ball (chartAt ℂ x x) r) ?_ ?_
  · intro x
    let e := chartAt ℂ x
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    refine ⟨fun U => ⟨fun hU => ?_, fun ⟨r, ⟨hr, hsub⟩, hrU⟩ => ?_⟩⟩
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' interior U) :=
        e.isOpen_inter_preimage_symm isOpen_interior
      have hmem : e x ∈ e.target ∩ e.symm ⁻¹' interior U :=
        ⟨e.map_source hxs, by simp [e.left_inv hxs, mem_interior_iff_mem_nhds.mpr hU]⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
      refine ⟨r, ⟨hr, fun z hz => (hball hz).1⟩, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact interior_subset (hball hz).2
    · have hopen_img : IsOpen (e.symm '' ball (e x) r) := by
        have heq : e.symm '' ball (e x) r = e.source ∩ e ⁻¹' ball (e x) r := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            refine ⟨e.map_target (hsub hz), ?_⟩
            show e (e.symm z) ∈ ball (e x) r
            rwa [e.right_inv (hsub hz)]
          · rintro ⟨hys, hball⟩
            exact ⟨e y, hball, e.left_inv hys⟩
        rw [heq]
        exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
      have hx_mem : x ∈ e.symm '' ball (e x) r := ⟨e x, mem_ball_self hr, e.left_inv hxs⟩
      exact mem_of_superset (hopen_img.mem_nhds hx_mem) hrU
  · intro x r ⟨hr, hsub⟩
    exact (isPathConnected_ball (x := chartAt ℂ x x) hr).image'
      ((chartAt ℂ x).continuousOn_symm.mono hsub)

private theorem real_harmonic_germ_has_conjugate {h : ℂ → ℝ} {a : ℂ} (hh : HarmonicAt h a) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ ∀ᶠ w in 𝓝 a, (H w).re = h w := by
  obtain ⟨r, rp, sub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt h) a hh
  obtain ⟨H, an, eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := h) (z := a) (R := r) (fun _ hw => sub hw)
  refine ⟨H, an a (mem_ball_self rp), ?_⟩
  filter_upwards [ball_mem_nhds a rp] with w hw using eq hw

private theorem analyticAt_complex_log_of_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log w :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
    Complex.isOpen_slitPlane w hw

private theorem harmonicAt_log_norm_sub_at {a z : ℂ} (hz : z ≠ a) :
    HarmonicAt (fun w => Real.log ‖w - a‖) z := by
  have hne : z - a ≠ 0 := sub_ne_zero.mpr hz
  let c : ℂ := (z - a)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hne
  have hcz : c * (z - a) = 1 := inv_mul_cancel₀ hne
  have hslit : c * (z - a) ∈ Complex.slitPlane := by rw [hcz]; exact Complex.one_mem_slitPlane
  have han_lin : AnalyticAt ℂ (fun w => c * (w - a)) z :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have han : AnalyticAt ℂ (fun w => Complex.log (c * (w - a))) z :=
    AnalyticAt.comp (g := Complex.log) (f := fun w => c * (w - a)) (analyticAt_complex_log_of_slit hslit) han_lin
  have hharm : HarmonicAt (fun w => (Complex.log (c * (w - a))).re - Real.log ‖c‖) z :=
    han.harmonicAt_re.sub (harmonicAt_const (c := Real.log ‖c‖))
  refine (harmonicAt_congr_nhds ?_).mp hharm
  have hcont : ContinuousAt (fun w : ℂ => w - a) z := continuousAt_id.sub continuousAt_const
  filter_upwards [hcont.eventually (isOpen_ne.mem_nhds hne)] with w hw
  rw [Complex.log_re, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hw)]
  ring

private theorem surfaceHarmonicGerm_log_norm_of_holomorphic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {g : M → ℂ} (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) {x : M} (hx : g x ≠ 0) :
    SurfaceHarmonicGerm (fun y => Real.log ‖g y‖) x := by
  let c : ℂ := (g x)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hx
  have hcg : c * g x = 1 := inv_mul_cancel₀ hx
  have hslit : c * g x ∈ Complex.slitPlane := by rw [hcg]; exact Complex.one_mem_slitPlane
  have hlog : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => Complex.log w - ((Real.log ‖c‖ : ℝ) : ℂ)) (c * g x) :=
    ((analyticAt_complex_log_of_slit hslit).contDiffAt.contMDiffAt).sub contMDiffAt_const
  have hmul : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => c * g y) x := contMDiffAt_const.mul (hg x)
  refine ⟨fun y => Complex.log (c * g y) - ((Real.log ‖c‖ : ℝ) : ℂ), hlog.comp x hmul, ?_⟩
  filter_upwards [hg.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hx)] with y hy
  simp only [Complex.sub_re, Complex.log_re, Complex.ofReal_re, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hy)]
  ring

private theorem contMDiffAt_comp_chart_symm_analyticAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {g : M → ℂ} {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M)
    {z : ℂ} (hz : z ∈ e.target) (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g (e.symm z)) :
    AnalyticAt ℂ (g ∘ e.symm) z := by
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g ∘ e.symm) z :=
    hg.comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).analyticAt

private theorem surfaceHarmonicGerm_chart_harmonicAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {u : M → ℝ} {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M)
    {z : ℂ} (hz : z ∈ e.target) (hu : SurfaceHarmonicGerm u (e.symm z)) :
    HarmonicAt (u ∘ e.symm) z := by
  obtain ⟨F, hF, hFeq⟩ := hu
  have han : AnalyticAt ℂ (F ∘ e.symm) z := contMDiffAt_comp_chart_symm_analyticAt he hz hF
  refine (harmonicAt_congr_nhds ?_).mp han.harmonicAt_re
  exact ((e.symm.continuousAt hz).eventually hFeq).mono fun _ h => h.symm

/-- On any connected, noncompact, Hausdorff, simply connected Riemann surface with a Perron Green
function at `p`, there exists a global holomorphic map `F : M → ℂ` with `‖F x‖ = exp (-G_p(x))`
for `x ≠ p`, `F p = 0`, and nonvanishing derivative at `p`. -/
theorem holomorphic_green_map_of_simply_connected
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [SimplyConnectedSpace M] [NoncompactSpace M]
    (p : M) (hhyp : HasPerronGreenFunction M p) :
    ∃ F : M → ℂ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F ∧
      (∀ x, ‖F x‖ = if hx : x = p then 0 else Real.exp (-(perronGreenFn p ⟨x, hx⟩))) ∧
      deriv (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
  have _ : ConnectedSpace M := inferInstance
  have _ : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_chartedSpace_complex
  obtain ⟨hG_harm, _, hG_pole, _⟩ := perronGreenFn_properties p hhyp
  let ρ : M → ℝ := fun x => if hx : x = p then 0 else Real.exp (-(perronGreenFn p ⟨x, hx⟩))
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => by
    dsimp only [ρ]; split_ifs; exact le_refl 0; exact (Real.exp_pos _).le
  have hρ_zero : ∀ x, ρ x = 0 ↔ x = p := fun x => by
    dsimp only [ρ]; split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun heq => ((Real.exp_pos _).ne' heq).elim, fun heq => (h heq).elim⟩
  have hρ_harm : ∀ x ≠ p, HarmonicAt (fun z => Real.log (ρ ((chartAt ℂ x).symm z))) (chartAt ℂ x x) := by
    intro x hxp
    let e := chartAt ℂ x
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    have hG_at_x : SurfaceHarmonicGerm (openSetExtension (openSurfacePuncture p) (perronGreenFn p)) x :=
      (surface_harmonic_germ_open_subtype (openSurfacePuncture p) ⟨x, hxp⟩ _).mpr
        (by simpa only [openSetExtension_val] using hG_harm ⟨x, hxp⟩)
    have hharm_G : HarmonicAt (openSetExtension (openSurfacePuncture p) (perronGreenFn p) ∘ e.symm) (e x) :=
      surfaceHarmonicGerm_chart_harmonicAt
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x))
        (e.map_source hxs) (by rw [e.left_inv hxs]; exact hG_at_x)
    have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hxs] using (e.symm.continuousAt (e.map_source hxs)).tendsto
    refine (harmonicAt_congr_nhds ?_).mp hharm_G.neg
    filter_upwards [hback.eventually (isOpen_ne.mem_nhds hxp)] with z hz
    change -openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z) = Real.log (ρ (e.symm z))
    have hzne : e.symm z ≠ p := hz
    dsimp only [ρ]
    split_ifs with h
    · exact (hzne h).elim
    · rw [Real.log_exp, openSetExtension_val _ _ ⟨e.symm z, hzne⟩]
  have hρ_pole : ∃ h : ℂ → ℝ, HarmonicAt h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), ρ ((chartAt ℂ p).symm z) = ‖z - chartAt ℂ p p‖ * Real.exp (h z) := by
    let e := chartAt ℂ p
    have hps : p ∈ e.source := mem_chart_source ℂ p
    let a := e p
    let u : ℂ → ℝ := fun z =>
      -(openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z) + Real.log ‖z - a‖)
    obtain ⟨C, hC⟩ := hG_pole
    have hu_bd : ∀ᶠ z in 𝓝[≠] a, |u z| ≤ C := by
      filter_upwards [hC] with z hz
      have hrew : u z = -(openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z) -
          (-Real.log ‖z - a‖)) := by dsimp only [u]; ring
      rw [hrew, abs_neg]
      exact hz
    have hu_harm : ∀ᶠ z in 𝓝[≠] a, HarmonicAt u z := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hps))] with z hza hzt
      have hzne : e.symm z ≠ p := fun heq => hza (show z = a by rw [← e.right_inv hzt, heq])
      have hG_z : SurfaceHarmonicGerm (openSetExtension (openSurfacePuncture p) (perronGreenFn p)) (e.symm z) :=
        (surface_harmonic_germ_open_subtype (openSurfacePuncture p) ⟨e.symm z, hzne⟩ _).mpr
          (by simpa only [openSetExtension_val] using hG_harm ⟨e.symm z, hzne⟩)
      have h1 : HarmonicAt (openSetExtension (openSurfacePuncture p) (perronGreenFn p) ∘ e.symm) z :=
        surfaceHarmonicGerm_chart_harmonicAt
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := p)) hzt hG_z
      have h2 : HarmonicAt (fun w => Real.log ‖w - a‖) z := harmonicAt_log_norm_sub_at hza
      exact (h1.add h2).neg
    obtain ⟨v, hv_harm, huv⟩ := bounded_harmonic_puncture_removable hu_harm hu_bd
    refine ⟨v, hv_harm, ?_⟩
    obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp huv
    filter_upwards [hW_nhds, e.open_target.mem_nhds (e.map_source hps)] with z hzW hzt
    by_cases hza : z = a
    · subst hza
      change ρ (e.symm (e p)) = ‖e p - e p‖ * Real.exp (v (e p))
      rw [e.left_inv hps, sub_self, norm_zero, zero_mul]
      simp [ρ]
    · have hzne : e.symm z ≠ p := fun heq => hza (by rw [← e.right_inv hzt, heq])
      have huvz : u z = v z := hW_sub ⟨hzW, hza⟩
      dsimp only [ρ]
      split_ifs with h
      · exact (hzne h).elim
      · have hnorm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
        have hGeq : -(perronGreenFn p ⟨e.symm z, hzne⟩) = Real.log ‖z - a‖ + v z := by
          rw [← huvz, ← openSetExtension_val (openSurfacePuncture p) (perronGreenFn p) ⟨e.symm z, hzne⟩]
          dsimp only [u]; ring
        rw [hGeq, Real.exp_add, Real.exp_log hnorm_pos]
  have local_analytic : ∀ x : M, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x), ‖g z‖ = ρ ((chartAt ℂ x).symm z)) ∧
      (x = p → deriv g (chartAt ℂ x x) ≠ 0) := by
    intro x
    by_cases hxp : x = p
    · subst x
      let a := chartAt ℂ p p
      obtain ⟨u, hu, form⟩ := hρ_pole
      obtain ⟨H, an, realPart⟩ := real_harmonic_germ_has_conjugate hu
      let g := fun z => (z - a) * Complex.exp (H z)
      refine ⟨g, (analyticAt_id.sub analyticAt_const).mul an.cexp, ?_, ?_⟩
      · filter_upwards [form, realPart] with z hz reH
        simp only [g, norm_mul, Complex.norm_exp, reH, hz, a]
      · intro _
        have d := ((hasDerivAt_id a).sub_const a).mul an.differentiableAt.hasDerivAt.cexp
        change HasDerivAt g (1 * Complex.exp (H a) + (a - a) * (Complex.exp (H a) * deriv H a)) a at d
        have eq : deriv g a = Complex.exp (H a) := by simpa using d.deriv
        rw [eq]
        exact Complex.exp_ne_zero _
    · let e := chartAt ℂ x
      have xs : x ∈ e.source := mem_chart_source ℂ x
      obtain ⟨H, an, reH⟩ := real_harmonic_germ_has_conjugate (hρ_harm x hxp)
      have back : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa only [e.left_inv xs] using (e.symm.continuousAt (e.map_source xs)).tendsto
      refine ⟨fun z => Complex.exp (H z), an.cexp, ?_, fun eq => (hxp eq).elim⟩
      filter_upwards [reH, back.eventually (isOpen_ne.mem_nhds hxp)] with z hz ne
      rw [Complex.norm_exp, hz, Real.exp_log (lt_of_le_of_ne (hρ_nn _) (Ne.symm (mt (hρ_zero _).mp ne)))]
  choose g ag modG reg using local_analytic
  let f := fun x => g x ∘ chartAt ℂ x
  have near (x : M) : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f x) y ∧ ‖f x y‖ = ρ y := by
    let e := chartAt ℂ x
    have xs : x ∈ e.source := mem_chart_source ℂ x
    filter_upwards [e.open_source.mem_nhds xs, (e.continuousAt xs).eventually (ag x).eventually_analyticAt,
      (e.continuousAt xs).eventually (modG x)] with y ys an m
    refine ⟨an.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)) ys), ?_⟩
    change ‖g x (e y)‖ = ρ y
    rw [m, e.left_inv ys]
  choose U hU using fun x => mem_nhds_iff.mp (near x)
  have op (x : M) : IsOpen (U x) := (hU x).2.1
  have atX (x : M) : x ∈ U x := (hU x).2.2
  have valid (x : M) {y : M} (hy : y ∈ U x) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f x) y ∧ ‖f x y‖ = ρ y :=
    (hU x).1 hy
  have non (x y : M) (hy : y ∈ U x) : ¬ f x =ᶠ[𝓝 y] 0 := by
    intro zero
    have hzero_ρ : ∀ᶠ w in 𝓝 y, ρ w = 0 := by
      filter_upwards [zero, (op x).mem_nhds hy] with w hw hwu
      have h1 := (valid x hwu).2
      have hw0 : f x w = 0 := hw
      rw [hw0, norm_zero] at h1
      exact h1.symm
    have heq_p : ∀ᶠ w in 𝓝 y, w = p := by
      filter_upwards [hzero_ρ] with w hw using (hρ_zero w).mp hw
    let e := chartAt ℂ y
    have hys : y ∈ e.source := mem_chart_source ℂ y
    have hback : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hys] using (e.symm.continuousAt (e.map_source hys)).tendsto
    have hball_eq : ∀ᶠ z in 𝓝 (e y), e.symm z = p := hback.eventually heq_p
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hball_eq.and (e.open_target.mem_nhds (e.map_source hys)))
    let z₁ := e y + ((r / 2 : ℝ) : ℂ)
    have hz₁_ball : z₁ ∈ ball (e y) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hz₀_ball : e y ∈ ball (e y) r := mem_ball_self hr
    have heq1 : e.symm z₁ = e.symm (e y) := (hsub hz₁_ball).1.trans (hsub hz₀_ball).1.symm
    have hz_eq : z₁ = e y := by
      rw [← e.right_inv (hsub hz₁_ball).2, heq1, e.right_inv (hsub hz₀_ball).2]
    have hzero_r : ((r / 2 : ℝ) : ℂ) = 0 := by
      have := congrArg (· - e y) hz_eq
      simpa [z₁] using this
    have : r / 2 = 0 := Complex.ofReal_eq_zero.mp hzero_r
    linarith
  obtain ⟨F, germ⟩ := simply_connected_glue_unitary_germs p U op id atX f (fun i j x hx =>
    equal_modulus_holomorphic_surface_germs (valid i hx.1).1 (valid j hx.2).1 (by
      filter_upwards [(op i).mem_nhds hx.1, (op j).mem_nhds hx.2] with w wi wj using
        (valid i wi).2.trans (valid j wj).2.symm) (non j x hx.2))
  have normF (x : M) : ‖F x‖ = ρ x := by
    obtain ⟨c, eq⟩ := germ x x (atX x)
    rw [eq.self_of_nhds, norm_mul, Circle.norm_coe, one_mul, (valid x (atX x)).2]
  have hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F := by
    intro x
    obtain ⟨c, eq⟩ := germ x x (atX x)
    exact (contMDiffAt_const.mul (valid x (atX x)).1).congr_of_eventuallyEq eq
  have regular : deriv (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
    let e := chartAt ℂ p
    have ps : p ∈ e.source := mem_chart_source ℂ p
    obtain ⟨c, eq⟩ := germ p p (atX p)
    have back : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      simpa only [e.left_inv ps] using (e.symm.continuousAt (e.map_source ps)).tendsto
    have locally : (F ∘ e.symm) =ᶠ[𝓝 (e p)] fun z => (c : ℂ) * g p z := by
      filter_upwards [back.eventually eq, e.open_target.mem_nhds (e.map_source ps)] with z hz ht
      change F (e.symm z) = (c : ℂ) * g p z
      change F (e.symm z) = (c : ℂ) * g p (e (e.symm z)) at hz
      rwa [e.right_inv ht] at hz
    rw [locally.deriv_eq, deriv_const_mul _ (ag p).differentiableAt]
    exact mul_ne_zero c.coe_ne_zero (reg p rfl)
  exact ⟨F, hol, normF, regular⟩

/-- Identity-theorem discreteness of the zero set of a non-identically-zero holomorphic function
on a connected Riemann surface. -/
private theorem holomorphic_zeros_discrete
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [ConnectedSpace M] {g : M → ℂ} (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    {p₀ : M} (hp₀ : g p₀ ≠ 0) :
    IsClosed {x : M | g x = 0} ∧
    ∀ q ∈ {x : M | g x = 0}, ∃ U ∈ 𝓝 q, U ∩ {x : M | g x = 0} = {q} := by
  have hclosed : IsClosed {x : M | g x = 0} := isClosed_eq hg.continuous continuous_const
  let S : Set M := {x : M | g =ᶠ[𝓝 x] 0}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp hx
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy => eventually_nhds_iff.mpr ⟨U, hU, hUo, hy⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    let e := chartAt ℂ x
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    have han : AnalyticAt ℂ (g ∘ e.symm) (e x) :=
      contMDiffAt_comp_chart_symm_analyticAt
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x))
        (e.map_source hxs) (by rw [e.left_inv hxs]; exact hg x)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · show g =ᶠ[𝓝 x] 0
      filter_upwards [(e.continuousAt hxs).eventually hzero, e.open_source.mem_nhds hxs] with y hy hys
      simpa [e.left_inv hys] using hy
    · exfalso
      obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
      obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := _root_.mem_nhds_iff.mp hW_nhds
      have hU₀_open : IsOpen (e.source ∩ e ⁻¹' W₀) :=
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hW₀_open
      have hxU₀ : x ∈ e.source ∩ e ⁻¹' W₀ := ⟨hxs, hxW₀⟩
      obtain ⟨y₀, hy₀U, hy₀S⟩ := mem_closure_iff_nhds.mp hx _ (hU₀_open.mem_nhds hxU₀)
      have hne_open : IsOpen (S ∩ (e.source ∩ e ⁻¹' W₀)) := hS_open.inter hU₀_open
      have hy₀_mem : y₀ ∈ S ∩ (e.source ∩ e ⁻¹' W₀) := ⟨hy₀S, hy₀U⟩
      have himg_open : IsOpen (e.target ∩ e.symm ⁻¹' (S ∩ (e.source ∩ e ⁻¹' W₀))) :=
        e.isOpen_inter_preimage_symm hne_open
      have hey₀_mem : e y₀ ∈ e.target ∩ e.symm ⁻¹' (S ∩ (e.source ∩ e ⁻¹' W₀)) :=
        ⟨e.map_source hy₀U.1, by simp only [mem_preimage, e.left_inv hy₀U.1]; exact hy₀_mem⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_open (e y₀) hey₀_mem
      let z₁ : ℂ := if e y₀ = e x then e x + ((r / 2 : ℝ) : ℂ) else e y₀
      have hz₁_ne : z₁ ≠ e x := by
        dsimp only [z₁]; split_ifs with h
        · intro heq
          have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using congrArg (· - e x) heq
          linarith [Complex.ofReal_eq_zero.mp this]
        · exact h
      have hz₁_ball : z₁ ∈ ball (e y₀) r := by
        dsimp only [z₁]; split_ifs with h
        · rw [h, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          linarith
        · exact mem_ball_self hr
      have hz₁_mem := hball hz₁_ball
      have hz₁_W : z₁ ∈ W := hW₀_sub (by simpa [e.right_inv hz₁_mem.1] using hz₁_mem.2.2.2)
      have hgz₁_ne : g (e.symm z₁) ≠ 0 := hW_sub ⟨hz₁_W, hz₁_ne⟩
      have hgz₁_zero : g (e.symm z₁) = 0 := hz₁_mem.2.1.self_of_nhds
      exact hgz₁_ne hgz₁_zero
  have hS_empty : S = ∅ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h
    · exact h
    · exfalso
      have hpS : p₀ ∈ S := by rw [h]; exact mem_univ p₀
      exact hp₀ hpS.self_of_nhds
  refine ⟨hclosed, fun q hq => ?_⟩
  let e := chartAt ℂ q
  have hqs : q ∈ e.source := mem_chart_source ℂ q
  have han : AnalyticAt ℂ (g ∘ e.symm) (e q) :=
    contMDiffAt_comp_chart_symm_analyticAt
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q))
      (e.map_source hqs) (by rw [e.left_inv hqs]; exact hg q)
  rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hqS : q ∈ S := by
      show g =ᶠ[𝓝 q] 0
      filter_upwards [(e.continuousAt hqs).eventually hzero, e.open_source.mem_nhds hqs] with y hy hys
      simpa [e.left_inv hys] using hy
    rw [hS_empty] at hqS
    exact hqS
  · obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
    refine ⟨e.source ∩ e ⁻¹' W,
      Filter.inter_mem (e.open_source.mem_nhds hqs) ((e.continuousAt hqs).preimage_mem_nhds hW_nhds), ?_⟩
    ext y
    constructor
    · rintro ⟨⟨hys, hyW⟩, hgy⟩
      by_contra hyq
      have hey_ne : e y ≠ e q := fun heq => hyq ((e.left_inv hys).symm.trans (congrArg e.symm heq |>.trans (e.left_inv hqs)))
      have hne0 : g (e.symm (e y)) ≠ 0 := hW_sub ⟨hyW, hey_ne⟩
      rw [e.left_inv hys] at hne0
      exact hne0 hgy
    · rintro rfl
      exact ⟨⟨hqs, mem_of_mem_nhds ((e.continuousAt hqs).preimage_mem_nhds hW_nhds)⟩, hq⟩

/-- Fundamental Green-Möbius inequality: for any global holomorphic map `F` with `‖F x‖ = exp (-G_p(x))`
and any `q₀ ≠ p`, the Möbius-shifted map `M_fn x = diskMobius (F q₀) (F x)` satisfies
`G_{q₀}(x) ≤ -log ‖M_fn x‖` everywhere outside the discrete zero set of `M_fn`. -/
private theorem perronGreenFn_le_neg_log_mobius
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p q₀ : M} (hq₀p : q₀ ≠ p)
    (hhyp_p : HasPerronGreenFunction M p)
    {F : M → ℂ} (hF_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F)
    (hF_norm : ∀ x, ‖F x‖ = if hx : x = p then 0 else Real.exp (-(perronGreenFn p ⟨x, hx⟩))) :
    let M_fn : M → ℂ := fun x => diskMobius (F q₀) (F x)
    ∀ x : M, M_fn x ≠ 0 → ∀ (hxq : x ≠ q₀),
      perronGreenFn q₀ ⟨x, hxq⟩ ≤ -Real.log ‖M_fn x‖ := by
  intro M_fn
  obtain ⟨_, hGp_pos, _, _⟩ := perronGreenFn_properties p hhyp_p
  have hF_ball : ∀ x, F x ∈ complexUnitDisk := fun x => by
    rw [mem_ball_zero_iff, hF_norm x]
    split_ifs with hx
    · exact zero_lt_one
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hGp_pos ⟨x, hx⟩))
  have hM_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω M_fn := fun x =>
    ((diskMobius_analyticAt (hF_ball q₀) (hF_ball x)).contDiffAt.contMDiffAt).comp x (hF_hol x)
  have hM_lt1 : ∀ x, ‖M_fn x‖ < 1 := fun x => by
    simpa [mem_ball_zero_iff] using diskMobius_mapsTo (hF_ball q₀) (hF_ball x)
  have hM_q0 : M_fn q₀ = 0 := by simp [M_fn, diskMobius]
  have hFp : F p = 0 := norm_eq_zero.mp (by rw [hF_norm p]; simp)
  have hFq0_ne : F q₀ ≠ 0 := by
    intro h0
    have := hF_norm q₀
    rw [h0, norm_zero] at this
    simp [hq₀p] at this
    exact (Real.exp_pos _).ne this
  have hM_p_ne : M_fn p ≠ 0 := by
    have hMp : M_fn p = -F q₀ := by simp [M_fn, diskMobius, hFp]
    rw [hMp]
    exact neg_ne_zero.mpr hFq0_ne
  let Z : Set M := {x : M | M_fn x = 0}
  obtain ⟨hZ_closed, hZ_disc⟩ := holomorphic_zeros_discrete hM_hol hM_p_ne
  intro x hxM hxq
  change sSup (Set.range fun u : PerronGreenClass M q₀ => u.1 ⟨x, hxq⟩) ≤ -Real.log ‖M_fn x‖
  refine csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨⟨_, perronGreenClass_zero q₀⟩⟩) ?_
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  let uExt : M → ℝ := openSetExtension (openSurfacePuncture q₀) u
  obtain ⟨K, hK, hK_outer⟩ := hu.2.1
  let w : M → ℝ := fun y => if y ∈ Z then 0 else uExt y + Real.log ‖M_fn y‖
  have huExt_sub : ∀ y : M, ∀ (hyq : y ≠ q₀), SurfaceSubharmonicAt uExt y := fun y hyq => by
    have hsub := hu.1 ⟨y, hyq⟩
    refine ⟨?_, ?_⟩
    · rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
      intro s hs
      have hval : uExt y = u ⟨y, hyq⟩ := openSetExtension_val _ _ ⟨y, hyq⟩
      rw [hval] at hs
      have h1 : ∀ᶠ z : openSurfacePuncture q₀ in 𝓝 ⟨y, hyq⟩, u z ∈ s := hsub.1.eventually hs
      have h2 := (eventually_open_subtype_val (openSurfacePuncture q₀) ⟨y, hyq⟩ (fun z => uExt z ∈ s)).mpr
        (h1.mono fun z hz => by dsimp only [uExt]; rwa [openSetExtension_val])
      exact h2
    · intro h hh hmax
      have hh_sub : SurfaceHarmonicGerm (fun z : openSurfacePuncture q₀ => h z.1) ⟨y, hyq⟩ :=
        (surface_harmonic_germ_open_subtype (openSurfacePuncture q₀) ⟨y, hyq⟩ h).mp hh
      have hmax_sub : IsLocalMax (fun z : openSurfacePuncture q₀ => u z - h z.1) ⟨y, hyq⟩ := by
        have h1 : ∀ᶠ z : openSurfacePuncture q₀ in 𝓝 ⟨y, hyq⟩, uExt z.1 - h z.1 ≤ uExt y - h y :=
          (eventually_open_subtype_val (openSurfacePuncture q₀) ⟨y, hyq⟩ _).mp hmax
        exact h1.mono fun z hz => by
          dsimp only [uExt] at hz
          simpa only [openSetExtension_val (openSurfacePuncture q₀) u z,
            openSetExtension_val (openSurfacePuncture q₀) u ⟨y, hyq⟩] using hz
      have hconst := hsub.2 (fun z => h z.1) hh_sub hmax_sub
      exact (eventually_open_subtype_val (openSurfacePuncture q₀) ⟨y, hyq⟩
        (fun z => uExt z - h z = uExt y - h y)).mpr
        (hconst.mono fun z hz => by
          dsimp only [uExt]
          simpa only [openSetExtension_val (openSurfacePuncture q₀) u z,
            openSetExtension_val (openSurfacePuncture q₀) u ⟨y, hyq⟩] using hz)
  have hw_le : ∀ y ∉ Z, w y ≤ 0 := by
    refine subharmonic_nonpos_of_compact_support_and_discrete_poles hZ_closed hZ_disc ?_ hK ?_ ?_
    · intro y hyZ
      have hyM : M_fn y ≠ 0 := hyZ
      have hyq : y ≠ q₀ := fun heq => hyZ (heq ▸ hM_q0)
      have hlog_neg : SurfaceHarmonicGerm (fun z => -Real.log ‖M_fn z‖) y := by
        obtain ⟨G, hG, hGeq⟩ := surfaceHarmonicGerm_log_norm_of_holomorphic hM_hol hyM
        refine ⟨fun z => -G z, hG.neg, ?_⟩
        filter_upwards [hGeq] with z hz
        simp [hz]
      have hsub_sum : SurfaceSubharmonicAt (fun z => uExt z - (-Real.log ‖M_fn z‖)) y :=
        surface_subharmonic_sub_harmonic (huExt_sub y hyq) hlog_neg
      refine surface_subharmonic_congr_nhds ?_ hsub_sum
      filter_upwards [hZ_closed.isOpen_compl.mem_nhds hyZ] with z hzZ
      dsimp only [w]
      rw [ite_eq_right (fun h => (hzZ h).elim)]; ring
    · intro y hyK hyZ
      dsimp only [w]
      rw [ite_eq_right (fun h => (hyZ h).elim)]
      have hyq : y ≠ q₀ := fun heq => hyZ (heq ▸ hM_q0)
      have hu_le : uExt y ≤ 0 := by
        dsimp only [uExt]
        rw [openSetExtension_val (openSurfacePuncture q₀) u ⟨y, hyq⟩]
        exact hK_outer ⟨y, hyq⟩ hyK
      have hlog_le : Real.log ‖M_fn y‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg _) (hM_lt1 y).le
      linarith
    · intro q hqZ
      by_cases hqq0 : q = q₀
      · subst q
        obtain ⟨Cu, hCu⟩ := hu.2.2
        let e := chartAt ℂ q₀
        have hqs : q₀ ∈ e.source := mem_chart_source ℂ q₀
        have hdiff : DifferentiableAt ℂ (M_fn ∘ e.symm) (e q₀) :=
          (contMDiffAt_comp_chart_symm_analyticAt
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q₀))
            (e.map_source hqs) (by rw [e.left_inv hqs]; exact hM_hol q₀)).differentiableAt
        have hbigO := hdiff.hasFDerivAt.isBigO_sub
        obtain ⟨C₁, hC₁_ev⟩ := hbigO.bound
        let C₂ : ℝ := max C₁ 1
        have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine ⟨Cu + Real.log C₂, ?_⟩
        have hcont_e : Tendsto e (𝓝[≠] q₀) (𝓝[≠] (e q₀)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((e.continuousAt hqs).tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hqs)] with y hy hys
          intro heq
          exact hy ((e.left_inv hys).symm.trans (congrArg e.symm heq |>.trans (e.left_inv hqs)))
        have hnear_Z : ∀ᶠ y in 𝓝[≠] q₀, y ∉ Z := by
          obtain ⟨U, hU_nhds, hUZ⟩ := hZ_disc q₀ hM_q0
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU_nhds] with y hyq hyU hyZ
          have : y ∈ U ∩ Z := ⟨hyU, hyZ⟩
          rw [hUZ] at this
          exact hyq this
        filter_upwards [hcont_e.eventually hCu,
          hcont_e.eventually (mem_nhdsWithin_of_mem_nhds hC₁_ev),
          mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hqs),
          hnear_Z, self_mem_nhdsWithin] with y hyCu hyC₁ hys hyZ hyq
        have hey_ne : e y ≠ e q₀ := fun heq => hyq ((e.left_inv hys).symm.trans (congrArg e.symm heq |>.trans (e.left_inv hqs)))
        dsimp only [w]
        rw [ite_eq_right (fun h => (hyZ h).elim)]
        rw [e.left_inv hys] at hyCu
        have hM_bd : ‖M_fn y‖ ≤ C₂ * ‖e y - e q₀‖ := by
          have h1 : ‖(M_fn ∘ e.symm) (e y) - (M_fn ∘ e.symm) (e q₀)‖ ≤ C₁ * ‖e y - e q₀‖ := hyC₁
          simp only [Function.comp_apply, e.left_inv hys, e.left_inv hqs, hM_q0, sub_zero] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        have hlog_bd : Real.log ‖M_fn y‖ ≤ Real.log C₂ + Real.log ‖e y - e q₀‖ := by
          have hpos : 0 < ‖M_fn y‖ := norm_pos_iff.mpr hyZ
          have h1 := Real.log_le_log hpos hM_bd
          rwa [Real.log_mul hC₂_pos.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hey_ne))] at h1
        linarith
      · have hu_cont : ContinuousAt uExt q := (huExt_sub q hqq0).1
        refine ⟨max (uExt q + 1) 0, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (hu_cont.eventually (Iio_mem_nhds (lt_add_one (uExt q))))] with y hy
        dsimp only [w]
        split_ifs with hyZ
        · exact le_max_right _ _
        · have hlog_le : Real.log ‖M_fn y‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (hM_lt1 y).le
          exact le_trans (by linarith) (le_max_left _ _)
  have hxZ : x ∉ Z := hxM
  have := hw_le x hxZ
  dsimp only [w, uExt] at this
  rw [ite_eq_right (fun h => (hxZ h).elim), openSetExtension_val (openSurfacePuncture q₀) u ⟨x, hxq⟩] at this
  linarith

/-- Any global holomorphic map `F : M → ℂ` realizing the Perron Green modulus `‖F x‖ = exp (-G_p(x))`
on a connected, noncompact, Hausdorff Riemann surface is automatically injective, with no boundary
or properness assumption at infinity! -/
theorem holomorphic_green_map_injective
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [SimplyConnectedSpace M] [NoncompactSpace M]
    (p : M) (hhyp : HasPerronGreenFunction M p)
    {F : M → ℂ} (hF_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F)
    (hF_norm : ∀ x, ‖F x‖ = if hx : x = p then 0 else Real.exp (-(perronGreenFn p ⟨x, hx⟩))) :
    Function.Injective F := by
  have _ : ConnectedSpace M := inferInstance
  obtain ⟨_, hGp_pos, _, _⟩ := perronGreenFn_properties p hhyp
  have hF_zero : ∀ x, F x = 0 ↔ x = p := fun x => by
    rw [← norm_eq_zero, hF_norm x]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun heq => ((Real.exp_pos _).ne' heq).elim, fun heq => (h heq).elim⟩
  have hF_ball : ∀ x, F x ∈ complexUnitDisk := fun x => by
    rw [mem_ball_zero_iff, hF_norm x]
    split_ifs with hx
    · exact zero_lt_one
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hGp_pos ⟨x, hx⟩))
  intro q₁ q₀ hFq
  by_cases hq₀p : q₀ = p
  · subst q₀
    exact (hF_zero q₁).mp (hFq.trans ((hF_zero p).mpr rfl))
  · by_contra hne
    have hhyp_q₀ : HasPerronGreenFunction M q₀ := hasPerronGreenFunction_point_indep hhyp q₀
    obtain ⟨F₂, hF₂_hol, hF₂_norm, _⟩ := holomorphic_green_map_of_simply_connected q₀ hhyp_q₀
    let M_fn : M → ℂ := fun x => diskMobius (F q₀) (F x)
    have hM_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω M_fn := fun x =>
      ((diskMobius_analyticAt (hF_ball q₀) (hF_ball x)).contDiffAt.contMDiffAt).comp x (hF_hol x)
    have hM_q0 : M_fn q₀ = 0 := by simp [M_fn, diskMobius]
    have hM_q1 : M_fn q₁ = 0 := by simp [M_fn, hFq, diskMobius]
    have hFp : F p = 0 := (hF_zero p).mpr rfl
    have hMp : M_fn p = -F q₀ := by simp [M_fn, diskMobius, hFp]
    have hMp_ne : M_fn p ≠ 0 := by rw [hMp]; exact neg_ne_zero.mpr (mt (hF_zero q₀).mp hq₀p)
    have hle1 : ∀ x : M, M_fn x ≠ 0 → ∀ (hxq : x ≠ q₀),
        perronGreenFn q₀ ⟨x, hxq⟩ ≤ -Real.log ‖M_fn x‖ :=
      perronGreenFn_le_neg_log_mobius hq₀p hhyp hF_hol hF_norm
    have hpq₀ : p ≠ q₀ := Ne.symm hq₀p
    have hsym1 : perronGreenFn q₀ ⟨p, hpq₀⟩ ≤ perronGreenFn p ⟨q₀, hq₀p⟩ := by
      have h1 := hle1 p hMp_ne hpq₀
      rw [hMp, norm_neg, hF_norm q₀, dite_eq_right (fun h => (hq₀p h).elim), Real.log_exp, neg_neg] at h1
      exact h1
    have hsym2 : perronGreenFn p ⟨q₀, hq₀p⟩ ≤ perronGreenFn q₀ ⟨p, hpq₀⟩ := by
      let M₂ : M → ℂ := fun x => diskMobius (F₂ p) (F₂ x)
      have hF₂q₀ : F₂ q₀ = 0 := norm_eq_zero.mp (by rw [hF₂_norm q₀]; simp)
      have hM₂q₀ : M₂ q₀ = -F₂ p := by simp [M₂, diskMobius, hF₂q₀]
      have hF₂p_ne : F₂ p ≠ 0 := by
        intro h0
        have := hF₂_norm p
        rw [h0, norm_zero, dite_eq_right (fun h => (hpq₀ h).elim)] at this
        exact (Real.exp_pos _).ne this
      have hM₂q₀_ne : M₂ q₀ ≠ 0 := by rw [hM₂q₀]; exact neg_ne_zero.mpr hF₂p_ne
      have h2 : perronGreenFn p ⟨q₀, hq₀p⟩ ≤ -Real.log ‖M₂ q₀‖ :=
        perronGreenFn_le_neg_log_mobius hpq₀ hhyp_q₀ hF₂_hol hF₂_norm q₀ hM₂q₀_ne hq₀p
      rw [hM₂q₀, norm_neg, hF₂_norm p, dite_eq_right (fun h => (hpq₀ h).elim), Real.log_exp, neg_neg] at h2
      exact h2
    have heq_p : perronGreenFn q₀ ⟨p, hpq₀⟩ = -Real.log ‖M_fn p‖ := by
      have h1 : -Real.log ‖M_fn p‖ = perronGreenFn p ⟨q₀, hq₀p⟩ := by
        rw [hMp, norm_neg, hF_norm q₀, dite_eq_right (fun h => (hq₀p h).elim), Real.log_exp, neg_neg]
      rw [h1]; exact le_antisymm hsym1 hsym2
    let Z : Set M := {x : M | M_fn x = 0}
    obtain ⟨hZ_closed, hZ_disc⟩ := holomorphic_zeros_discrete hM_hol hMp_ne
    let U_Z : TopologicalSpace.Opens M := ⟨Zᶜ, hZ_closed.isOpen_compl⟩
    have _ : ConnectedSpace U_Z := isConnected_iff_connectedSpace.mp (compl_closed_discrete_isConnected hZ_closed hZ_disc)
    obtain ⟨hGq₀_harm, _, _, _⟩ := perronGreenFn_properties q₀ hhyp_q₀
    let h_diff : U_Z → ℝ := fun y =>
      perronGreenFn q₀ ⟨y.1, fun h => y.2 (h ▸ hM_q0)⟩ + Real.log ‖M_fn y.1‖
    have hh_harm : ∀ y : U_Z, SurfaceHarmonicGerm h_diff y := by
      intro y
      have hyq : y.1 ≠ q₀ := fun h => y.2 (h ▸ hM_q0)
      have h1 : SurfaceHarmonicGerm (openSetExtension (openSurfacePuncture q₀) (perronGreenFn q₀)) y.1 :=
        (surface_harmonic_germ_open_subtype (openSurfacePuncture q₀) ⟨y.1, hyq⟩ _).mpr
          (by simpa only [openSetExtension_val] using hGq₀_harm ⟨y.1, hyq⟩)
      have h2 : SurfaceHarmonicGerm (fun z => Real.log ‖M_fn z‖) y.1 :=
        surfaceHarmonicGerm_log_norm_of_holomorphic hM_hol y.2
      obtain ⟨F₁, hF₁, hF₁eq⟩ := h1
      obtain ⟨F₃, hF₃, hF₃eq⟩ := h2
      refine ⟨fun w => F₁ w.1 + F₃ w.1,
        (hF₁.comp y (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := U_Z)).contMDiffAt).add
        (hF₃.comp y (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := U_Z)).contMDiffAt), ?_⟩
      filter_upwards [(eventually_open_subtype_val U_Z y _).mp (hF₁eq.and hF₃eq)] with w ⟨hw1, hw3⟩
      have hwq : w.1 ≠ q₀ := fun h => w.2 (h ▸ hM_q0)
      have h1w : (F₁ w.1).re = perronGreenFn q₀ ⟨w.1, hwq⟩ := by
        rw [← hw1, openSetExtension_val (openSurfacePuncture q₀) (perronGreenFn q₀) ⟨w.1, hwq⟩]
      simp only [Complex.add_re, h1w, hw3, h_diff]
    have hh_le : ∀ y : U_Z, h_diff y ≤ 0 := fun y => by
      have hyq : y.1 ≠ q₀ := fun h => y.2 (h ▸ hM_q0)
      linarith [hle1 y.1 y.2 hyq]
    have hh_zero : ∀ y : U_Z, h_diff y = 0 := fun y => by
      by_contra hy0
      have hlt : h_diff y < 0 := lt_of_le_of_ne (hh_le y) hy0
      have hp_lt := harmonic_negative_of_one_negative hh_harm hh_le ⟨y, hlt⟩ ⟨p, hMp_ne⟩
      have hp_eq : h_diff ⟨p, hMp_ne⟩ = 0 := by dsimp only [h_diff]; linarith [heq_p]
      linarith
    have hGq₀_cont : ContinuousAt (perronGreenFn q₀) ⟨q₁, hne⟩ :=
      (hGq₀_harm ⟨q₁, hne⟩).subharmonicAt.1
    let B : ℝ := perronGreenFn q₀ ⟨q₁, hne⟩ + 1
    have hG_bd : ∀ᶠ y in 𝓝 q₁, ∀ (hyq : y ≠ q₀), perronGreenFn q₀ ⟨y, hyq⟩ < B :=
      (eventually_open_subtype_val (openSurfacePuncture q₀) ⟨q₁, hne⟩
        (fun y => ∀ (hyq : y ≠ q₀), perronGreenFn q₀ ⟨y, hyq⟩ < B)).mpr
        (by
          filter_upwards [hGq₀_cont.eventually (Iio_mem_nhds (lt_add_one _))] with w hw _
          exact hw)
    let δ : ℝ := Real.exp (-(B + 1))
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hM_small : ∀ᶠ y in 𝓝 q₁, ‖M_fn y‖ < δ := by
      have hcont : ContinuousAt (fun y => ‖M_fn y‖) q₁ := hM_hol.continuous.continuousAt.norm
      have : ‖M_fn q₁‖ = 0 := by rw [hM_q1, norm_zero]
      exact hcont.eventually (Iio_mem_nhds (show ‖M_fn q₁‖ < δ by rw [this]; exact hδ_pos))
    obtain ⟨U, hU_nhds, hUZ⟩ := hZ_disc q₁ hM_q1
    have hcomb := (hG_bd.and hM_small).and (Filter.inter_mem hU_nhds (isOpen_ne.mem_nhds hne))
    let e := chartAt ℂ q₁
    have hqs : q₁ ∈ e.source := mem_chart_source ℂ q₁
    have hback : Tendsto e.symm (𝓝 (e q₁)) (𝓝 q₁) := by
      simpa only [e.left_inv hqs] using (e.symm.continuousAt (e.map_source hqs)).tendsto
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((hback.eventually hcomb).and (e.open_target.mem_nhds (e.map_source hqs)))
    let z₁ := e q₁ + ((r / 2 : ℝ) : ℂ)
    have hz₁_ball : z₁ ∈ ball (e q₁) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨⟨⟨hyG, hyM_lt⟩, ⟨hyU, hyq0⟩⟩, hz₁t⟩ := hball hz₁_ball
    let y := e.symm z₁
    have hy_ne_q₁ : y ≠ q₁ := by
      intro heq
      have hz_eq : z₁ = e q₁ := by rw [← e.right_inv hz₁t]; exact congrArg e heq
      have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [z₁] using congrArg (· - e q₁) hz_eq
      linarith [Complex.ofReal_eq_zero.mp this]
    have hy_not_Z : y ∉ Z := fun hyZ => hy_ne_q₁ (by
      have : y ∈ U ∩ Z := ⟨hyU, hyZ⟩
      rwa [hUZ] at this)
    have heq_y : perronGreenFn q₀ ⟨y, hyq0⟩ = -Real.log ‖M_fn y‖ := by
      have := hh_zero ⟨y, hy_not_Z⟩
      dsimp only [h_diff] at this
      linarith
    have hM_pos : 0 < ‖M_fn y‖ := norm_pos_iff.mpr hy_not_Z
    have hlog_lt : Real.log ‖M_fn y‖ < -(B + 1) := by
      have := Real.log_lt_log hM_pos hyM_lt
      rwa [Real.log_exp] at this
    linarith [hyG hyq0]

/-- Explicit smooth diffeomorphism between the open unit disk `RiemannUnitDisk` and the complex
plane `ℂ`: `z ↦ (1 - ‖z‖²)⁻¹ • z` with inverse `w ↦ (2 / (1 + √(1 + 4 ‖w‖²))) • w`. -/
def riemannUnitDisk_diffeomorph_plane :
    Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RiemannUnitDisk ℂ ∞ where
  toFun z := (1 - ‖z.1‖ ^ 2)⁻¹ • z.1
  invFun w := ⟨(2 / (1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2))) • w, by
    change (2 / (1 + Real.sqrt (1 + 4 * ‖w‖ ^ 2))) • w ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_smul]
    set s := Real.sqrt (1 + 4 * ‖w‖ ^ 2)
    have hs_ge1 : 1 ≤ s := by
      have h1 : (1 : ℝ) ≤ 1 + 4 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt h1
    have hs_sq : s ^ 2 = 1 + 4 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 1 + s := by linarith
    have hα_pos : 0 < 2 / (1 + s) := by positivity
    rw [Real.norm_of_nonneg hα_pos.le]
    have hsq_lt : (2 / (1 + s) * ‖w‖) ^ 2 < 1 := by
      have h4 : 4 * ‖w‖ ^ 2 = (s - 1) * (s + 1) := by nlinarith [hs_sq]
      have hcalc : (2 / (1 + s) * ‖w‖) ^ 2 = (s - 1) / (1 + s) := by
        field_simp [hden_pos.ne']
        nlinarith [h4]
      rw [hcalc, div_lt_one hden_pos]
      linarith
    nlinarith [mul_nonneg hα_pos.le (norm_nonneg w)]⟩
  left_inv z := by
    ext
    have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have h1r : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
    have hnorm : ‖(1 - ‖z.1‖ ^ 2)⁻¹ • z.1‖ = (1 - ‖z.1‖ ^ 2)⁻¹ * ‖z.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    have hsq : 1 + 4 * ‖(1 - ‖z.1‖ ^ 2)⁻¹ • z.1‖ ^ 2 = ((1 + ‖z.1‖ ^ 2) / (1 - ‖z.1‖ ^ 2)) ^ 2 := by
      rw [hnorm]; field_simp [h1r.ne']; ring
    have hsqrt : Real.sqrt (1 + 4 * ‖(1 - ‖z.1‖ ^ 2)⁻¹ • z.1‖ ^ 2) = (1 + ‖z.1‖ ^ 2) / (1 - ‖z.1‖ ^ 2) := by
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hfac : 2 / (1 + Real.sqrt (1 + 4 * ‖(1 - ‖z.1‖ ^ 2)⁻¹ • z.1‖ ^ 2)) = 1 - ‖z.1‖ ^ 2 := by
      rw [hsqrt]; field_simp [h1r.ne']; ring
    change (2 / (1 + Real.sqrt (1 + 4 * ‖(1 - ‖z.1‖ ^ 2)⁻¹ • z.1‖ ^ 2))) • ((1 - ‖z.1‖ ^ 2)⁻¹ • z.1) = z.1
    rw [hfac, smul_smul, mul_inv_cancel₀ h1r.ne', one_smul]
  right_inv w := by
    set s := Real.sqrt (1 + 4 * ‖w‖ ^ 2)
    have hs_ge1 : 1 ≤ s := by
      have h1 : (1 : ℝ) ≤ 1 + 4 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt h1
    have hs_sq : s ^ 2 = 1 + 4 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 1 + s := by linarith
    have hα_pos : 0 < 2 / (1 + s) := by positivity
    have hnorm : ‖(2 / (1 + s)) • w‖ ^ 2 = (s - 1) / (1 + s) := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      field_simp [hden_pos.ne']
      nlinarith [hs_sq]
    have h1m : 1 - ‖(2 / (1 + s)) • w‖ ^ 2 = 2 / (1 + s) := by
      rw [hnorm]; field_simp [hden_pos.ne']; ring
    change (1 - ‖(2 / (1 + s)) • w‖ ^ 2)⁻¹ • ((2 / (1 + s)) • w) = w
    rw [h1m, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
  contMDiff_toFun := by
    intro z
    have hsq : ContDiffAt ℝ ∞ (fun u : ℂ => 1 - (u.re ^ 2 + u.im ^ 2)) z.1 :=
      contDiffAt_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
    have hne : 1 - (z.1.re ^ 2 + z.1.im ^ 2) ≠ 0 := by
      have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
      have hns : z.1.re ^ 2 + z.1.im ^ 2 = ‖z.1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hns]; nlinarith [norm_nonneg z.1]
    have hcd : ContDiffAt ℝ ∞ (fun u : ℂ => (1 - (u.re ^ 2 + u.im ^ 2))⁻¹ • u) z.1 :=
      (hsq.inv hne).smul contDiffAt_id
    have heq : (fun u : ℂ => (1 - ‖u‖ ^ 2)⁻¹ • u) = (fun u : ℂ => (1 - (u.re ^ 2 + u.im ^ 2))⁻¹ • u) := by
      ext u
      have hns : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hns]
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u : ℂ => (1 - ‖u‖ ^ 2)⁻¹ • u) z.1 := by
      rw [heq]; exact hcd.contMDiffAt
    exact h1.comp z (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (U := unitDiskOpen)).contMDiffAt
  contMDiff_invFun := by
    have hval_all : ContDiff ℝ ∞ (fun u : ℂ => (2 / (1 + Real.sqrt (1 + 4 * ‖u‖ ^ 2))) • u) := by
      have heq : (fun u : ℂ => 1 + 4 * ‖u‖ ^ 2) = (fun u : ℂ => 1 + 4 * (u.re ^ 2 + u.im ^ 2)) := by
        ext u
        have hns : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]
      have hinner : ContDiff ℝ ∞ (fun u : ℂ => 1 + 4 * ‖u‖ ^ 2) := by
        rw [heq]
        exact contDiff_const.add (contDiff_const.mul
          ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))
      have hsqrt : ContDiff ℝ ∞ (fun u : ℂ => Real.sqrt (1 + 4 * ‖u‖ ^ 2)) :=
        hinner.sqrt (fun u => by positivity)
      have hden_ne : ∀ u : ℂ, 1 + Real.sqrt (1 + 4 * ‖u‖ ^ 2) ≠ 0 := fun u => by
        have := Real.sqrt_nonneg (1 + 4 * ‖u‖ ^ 2); linarith
      exact (contDiff_const.div (contDiff_const.add hsqrt) hden_ne).smul contDiff_id
    intro w
    rw [contMDiffAt_iff_target]
    refine ⟨(hval_all.continuous.subtype_mk _).continuousAt, ?_⟩
    exact (hval_all.contMDiff w).contMDiffWithinAt

/-- Every simply connected, noncompact, Hausdorff Riemann surface with a Perron Green function
is smoothly diffeomorphic to `ℂ`. -/
theorem simply_connected_hyperbolic_plane_diffeomorph
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [SimplyConnectedSpace M] [NoncompactSpace M]
    (p : M) (hhyp : HasPerronGreenFunction M p) :
    Nonempty (Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ M ∞) := by
  obtain ⟨F, hF_hol, hF_norm, _⟩ := holomorphic_green_map_of_simply_connected p hhyp
  have hF_inj : Function.Injective F := holomorphic_green_map_injective p hhyp hF_hol hF_norm
  have hF_ld : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F :=
    univalent_surface_local_biholomorphism hF_hol hF_inj
  obtain ⟨S, D, hD⟩ := biholomorphic_coordinate_range hF_inj hF_ld
  have hS_sc : IsSimplyConnected (S : Set ℂ) := D.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hS_proper : (S : Set ℂ) ≠ univ := by
    intro huniv
    have h1 : (1 : ℂ) ∈ (S : Set ℂ) := by rw [huniv]; exact mem_univ 1
    let x := D.symm ⟨1, h1⟩
    have hFx : F x = 1 := by
      have := hD x
      simpa [x] using this.symm
    obtain ⟨_, hGp_pos, _, _⟩ := perronGreenFn_properties p hhyp
    have hlt : ‖F x‖ < 1 := by
      rw [hF_norm x]; split_ifs with h
      · exact zero_lt_one
      · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hGp_pos ⟨x, h⟩))
    rw [hFx, norm_one] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨H, _⟩ := simply_connected_plane_disk_biholomorphism S hS_sc hS_proper (D p)
  let G_hol : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) RiemannUnitDisk M ω := (D.trans H).symm
  have hto_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G_hol := fun z => by
    rw [contMDiffAt_iff]
    have h0 := contMDiffAt_iff.mp (G_hol.contMDiff z)
    refine ⟨h0.1, ?_⟩
    exact (h0.2.restrict_scalars ℝ).of_le le_top
  have hinv_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G_hol.symm := fun x => by
    rw [contMDiffAt_iff]
    have h0 := contMDiffAt_iff.mp (G_hol.symm.contMDiff x)
    refine ⟨h0.1, ?_⟩
    exact (h0.2.restrict_scalars ℝ).of_le le_top
  let G_real : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) RiemannUnitDisk M ∞ :=
    { toEquiv := G_hol.toEquiv
      contMDiff_toFun := hto_real
      contMDiff_invFun := hinv_real }
  exact ⟨riemannUnitDisk_diffeomorph_plane.symm.trans G_real⟩

private theorem sigma_eq_of_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (h₁ : a₁ = a₂) (h₂ : h₁ ▸ b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst h₁; exact congrArg (Sigma.mk _) h₂

/-- Composition of covering maps when the lower covering map has finite fibers (such as an oriented
double cover). -/
theorem isCoveringMap_comp_finite_fiber
    {E₁ E₂ B : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B]
    {p₁ : E₁ → B} {p₂ : E₂ → E₁}
    (hp₁ : IsCoveringMap p₁) (hp₂ : IsCoveringMap p₂)
    (hfin : ∀ b : B, Finite (p₁ ⁻¹' {b})) :
    IsCoveringMap (p₁ ∘ p₂) := by
  intro b
  obtain ⟨_, U₁, hbU₁, hU₁_open, _, t₁, ht₁_proj⟩ := hp₁ b
  have _ : Finite (p₁ ⁻¹' {b}) := hfin b
  have _ : Fintype (p₁ ⁻¹' {b}) := Fintype.ofFinite _
  let s : (p₁ ⁻¹' {b}) → U₁ → E₁ := fun q u => (t₁.symm (u, q)).1
  have hs_cont (q : p₁ ⁻¹' {b}) : Continuous (s q) :=
    continuous_subtype_val.comp (t₁.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hs_proj (q : p₁ ⁻¹' {b}) (u : U₁) : p₁ (s q u) = u.1 := by
    have h := ht₁_proj (t₁.symm (u, q))
    rw [t₁.apply_symm_apply] at h
    exact h.symm
  have hq_base (q : p₁ ⁻¹' {b}) : ∃ (W : Set E₁), s q ⟨b, hbU₁⟩ ∈ W ∧ IsOpen W ∧
      IsOpen (p₂ ⁻¹' W) ∧
      ∃ (H : (p₂ ⁻¹' W) ≃ₜ W × (p₂ ⁻¹' {s q ⟨b, hbU₁⟩})), ∀ w, (H w).1.1 = p₂ w.1 := by
    obtain ⟨_, W, hqW, hW_open, hpre_open, H, hHproj⟩ := hp₂ (s q ⟨b, hbU₁⟩)
    exact ⟨W, hqW, hW_open, hpre_open, H, hHproj⟩
  choose W hqW hW_open hW_pre H hHproj using hq_base
  let V : Set B := U₁ ∩ ⋂ q : p₁ ⁻¹' {b}, {x : B | ∃ hx : x ∈ U₁, s q ⟨x, hx⟩ ∈ W q}
  have hbV : b ∈ V := ⟨hbU₁, mem_iInter.mpr fun q => ⟨hbU₁, hqW q⟩⟩
  have hV_open : IsOpen V := by
    have hV_eq : V = Subtype.val '' (⋂ q : p₁ ⁻¹' {b}, (s q) ⁻¹' (W q)) := by
      ext x
      constructor
      · rintro ⟨hxU, hxI⟩
        refine ⟨⟨x, hxU⟩, mem_iInter.mpr fun q => ?_, rfl⟩
        obtain ⟨_, hmem⟩ := mem_iInter.mp hxI q
        exact hmem
      · rintro ⟨⟨x, hxU⟩, hxI, rfl⟩
        exact ⟨hxU, mem_iInter.mpr fun q => ⟨hxU, mem_iInter.mp hxI q⟩⟩
    rw [hV_eq]
    exact hU₁_open.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun q => (hW_open q).preimage (hs_cont q))
  have hVU₁ : V ⊆ U₁ := inter_subset_left
  have hs_mem_W (q : p₁ ⁻¹' {b}) (v : V) : s q ⟨v.1, hVU₁ v.2⟩ ∈ W q := by
    obtain ⟨_, hmem⟩ := mem_iInter.mp v.2.2 q
    exact hmem
  let F_tot := Σ q : p₁ ⁻¹' {b}, (p₂ ⁻¹' {s q ⟨b, hbU₁⟩})
  have _ : DiscreteTopology F_tot := by
    have _ : ∀ q, DiscreteTopology (p₂ ⁻¹' {s q ⟨b, hbU₁⟩}) := fun q => (hp₂ (s q ⟨b, hbU₁⟩)).1
    infer_instance
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F_tot)
  refine ⟨inferInstance, V, hbV, hV_open,
    hV_open.preimage (hp₁.continuous.comp hp₂.continuous), ?_, ?_⟩
  · have hlift_mem (w : (p₁ ∘ p₂) ⁻¹' V) :
        let u : p₁ ⁻¹' U₁ := ⟨p₂ w.1, hVU₁ w.2⟩
        let q := (t₁ u).2
        p₂ w.1 ∈ W q := by
      intro u q
      have hu1 : (t₁ u).1 = ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩ := Subtype.ext (ht₁_proj u)
      have hpair : t₁ u = (⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩, q) := Prod.ext hu1 rfl
      have hseq : s q ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩ = p₂ w.1 := by
        dsimp only [s]; rw [← hpair, t₁.symm_apply_apply]
      rw [← hseq]
      exact hs_mem_W q ⟨(p₁ ∘ p₂) w.1, w.2⟩
    refine
      { toFun := fun w =>
          let u : p₁ ⁻¹' U₁ := ⟨p₂ w.1, hVU₁ w.2⟩
          let q := (t₁ u).2
          (⟨(p₁ ∘ p₂) w.1, w.2⟩, ⟨q, (H q ⟨w.1, hlift_mem w⟩).2⟩)
        invFun := fun ⟨v, ⟨q, f⟩⟩ =>
          ⟨((H q).symm (⟨s q ⟨v.1, hVU₁ v.2⟩, hs_mem_W q v⟩, f)).1, by
            have hp2 := hHproj q ((H q).symm (⟨s q ⟨v.1, hVU₁ v.2⟩, hs_mem_W q v⟩, f))
            rw [(H q).apply_symm_apply] at hp2
            change p₁ (p₂ _) ∈ V
            rw [← hp2, hs_proj]
            exact v.2⟩
        left_inv := fun w => by
          ext
          dsimp only
          set u : p₁ ⁻¹' U₁ := ⟨p₂ w.1, hVU₁ w.2⟩
          set q := (t₁ u).2
          have hu1 : (t₁ u).1 = ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩ := Subtype.ext (ht₁_proj u)
          have hpair : t₁ u = (⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩, q) := Prod.ext hu1 rfl
          have hseq : s q ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩ = p₂ w.1 := by
            dsimp only [s]; rw [← hpair, t₁.symm_apply_apply]
          have hH1 : (H q ⟨w.1, hlift_mem w⟩).1 = ⟨s q ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩, hs_mem_W q ⟨(p₁ ∘ p₂) w.1, w.2⟩⟩ :=
            Subtype.ext ((hHproj q ⟨w.1, hlift_mem w⟩).trans hseq.symm)
          have hpair2 : (⟨s q ⟨(p₁ ∘ p₂) w.1, hVU₁ w.2⟩, hs_mem_W q ⟨(p₁ ∘ p₂) w.1, w.2⟩⟩,
              (H q ⟨w.1, hlift_mem w⟩).2) = H q ⟨w.1, hlift_mem w⟩ := Prod.ext hH1.symm rfl
          rw [hpair2, (H q).symm_apply_apply]
        right_inv := fun ⟨v, ⟨q, f⟩⟩ => by
          ext1
          · ext
            dsimp only
            have hp2 := hHproj q ((H q).symm (⟨s q ⟨v.1, hVU₁ v.2⟩, hs_mem_W q v⟩, f))
            rw [(H q).apply_symm_apply] at hp2
            change p₁ (p₂ _) = v.1
            rw [← hp2, hs_proj]
          · dsimp only
            set w₀ := ((H q).symm (⟨s q ⟨v.1, hVU₁ v.2⟩, hs_mem_W q v⟩, f)).1
            have hp2 : p₂ w₀ = s q ⟨v.1, hVU₁ v.2⟩ := by
              have h := hHproj q ((H q).symm (⟨s q ⟨v.1, hVU₁ v.2⟩, hs_mem_W q v⟩, f))
              rw [(H q).apply_symm_apply] at h
              exact h.symm
            have hq_eq : (t₁ ⟨p₂ w₀, hVU₁ (by rw [hp2, hs_proj]; exact v.2)⟩).2 = q := by
              have h1 : (⟨p₂ w₀, hVU₁ (by rw [hp2, hs_proj]; exact v.2)⟩ : p₁ ⁻¹' U₁) =
                  t₁.symm (⟨v.1, hVU₁ v.2⟩, q) := Subtype.ext hp2
              rw [h1, t₁.apply_symm_apply]
            have hgen : ∀ (q' : p₁ ⁻¹' {b}) (hq' : q' = q) (hw' : p₂ w₀ ∈ W q'),
                (⟨q', (H q' ⟨w₀, hw'⟩).2⟩ : F_tot) = ⟨q, f⟩ := by
              rintro q' hq' hw'
              subst hq'
              have hsub : (⟨w₀, hw'⟩ : p₂ ⁻¹' W q') =
                  (H q').symm (⟨s q' ⟨v.1, hVU₁ v.2⟩, hs_mem_W q' v⟩, f) := Subtype.ext rfl
              rw [hsub, (H q').apply_symm_apply]
            exact hgen _ hq_eq _
        continuous_toFun := by
          refine Continuous.prodMk
            (((hp₁.continuous.comp hp₂.continuous).comp continuous_subtype_val).subtype_mk _) ?_
          rw [continuous_iff_continuousAt]
          intro w
          let u : p₁ ⁻¹' U₁ := ⟨p₂ w.1, hVU₁ w.2⟩
          let q := (t₁ u).2
          have hq_open : IsOpen {w' : (p₁ ∘ p₂) ⁻¹' V |
              (t₁ ⟨p₂ w'.1, hVU₁ w'.2⟩).2 = q} := by
            have hcont_q : Continuous (fun w' : (p₁ ∘ p₂) ⁻¹' V => (t₁ ⟨p₂ w'.1, hVU₁ w'.2⟩).2) :=
              continuous_snd.comp (t₁.continuous.comp ((hp₂.continuous.comp continuous_subtype_val).subtype_mk _))
            have _ : DiscreteTopology (p₁ ⁻¹' {b}) := (hp₁ b).1
            exact (isOpen_discrete ({q} : Set (p₁ ⁻¹' {b}))).preimage hcont_q
          have _ : DiscreteTopology (p₂ ⁻¹' {s q ⟨b, hbU₁⟩}) := (hp₂ (s q ⟨b, hbU₁⟩)).1
          let f₀ := (H q ⟨w.1, hlift_mem w⟩).2
          let O : Set ((p₁ ∘ p₂) ⁻¹' V) :=
            {w' | (t₁ ⟨p₂ w'.1, hVU₁ w'.2⟩).2 = q} ∩
            {w' | ∃ hw' : p₂ w'.1 ∈ W q, (H q ⟨w'.1, hw'⟩).2 = f₀}
          have hwO : w ∈ O := ⟨rfl, ⟨hlift_mem w, rfl⟩⟩
          have hO_open : IsOpen O := by
            refine hq_open.inter ?_
            have heq : {w' : (p₁ ∘ p₂) ⁻¹' V | ∃ hw' : p₂ w'.1 ∈ W q, (H q ⟨w'.1, hw'⟩).2 = f₀} =
                (Subtype.val : (p₁ ∘ p₂) ⁻¹' V → E₂) ⁻¹'
                  (Subtype.val '' ((fun z : p₂ ⁻¹' W q => (H q z).2) ⁻¹' {f₀})) := by
              ext w'; simp only [mem_ofPred_eq, mem_preimage, mem_image, mem_singleton_iff]
              constructor
              · rintro ⟨hw', hf⟩; exact ⟨⟨w'.1, hw'⟩, hf, rfl⟩
              · rintro ⟨⟨e, he⟩, hf, rfl⟩; exact ⟨he, hf⟩
            rw [heq]
            exact ((hW_pre q).isOpenMap_subtype_val _
              ((isOpen_discrete ({f₀} : Set _)).preimage (continuous_snd.comp (H q).continuous))).preimage
              continuous_subtype_val
          have hev_const : (fun w' : (p₁ ∘ p₂) ⁻¹' V =>
              (⟨(t₁ ⟨p₂ w'.1, hVU₁ w'.2⟩).2, (H _ ⟨w'.1, hlift_mem w'⟩).2⟩ : F_tot)) =ᶠ[𝓝 w]
              fun _ => (⟨q, f₀⟩ : F_tot) := by
            filter_upwards [hO_open.mem_nhds hwO] with w' ⟨hq', hw'W, hf'⟩
            have hgen : ∀ (q' : p₁ ⁻¹' {b}) (hq : q' = q) (hw'' : p₂ w'.1 ∈ W q'),
                (⟨q', (H q' ⟨w'.1, hw''⟩).2⟩ : F_tot) = ⟨q, f₀⟩ := by
              rintro _ rfl hw''
              exact congrArg (Sigma.mk q) hf'
            exact hgen _ hq' _
          exact continuousAt_const.congr hev_const.symm
        continuous_invFun := by
          rw [continuous_prod_of_discrete_right]
          rintro ⟨q, f⟩
          exact (continuous_subtype_val.comp ((H q).symm.continuous.comp
            (((hs_cont q).comp (continuous_subtype_val.subtype_mk (fun v => hVU₁ v.2))).subtype_mk _
              |>.prodMk continuous_const))).subtype_mk _ }
  · intro w; rfl

/-- If the universal cover of the connected oriented double-cover component of a regular
single-accumulation double blowdown leaf is hyperbolic (admits a Perron Green function), then
the leaf is an affine plane. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_universalCover_hyperbolic
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    (o : E3) (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    (hhyp_U : letI := LeafOrientedDoubleCover.topology A reg
              letI := LeafOrientedComponent.topology A reg
              letI := LeafOrientedComponent.t2Space A reg
              letI := LeafOrientedComponent.chartedSpace A reg
              letI := LeafOrientedComponent.isManifold_complex A reg
              let base₀ : LeafOrientedComponent A reg :=
                ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩
              letI := UniversalCoverSpace.topology base₀
              letI := UniversalCoverSpace.t2Space base₀
              letI := UniversalCoverSpace.chartedSpace base₀
              HasPerronGreenFunction (UniversalCoverSpace (LeafOrientedComponent A reg) base₀)
                (UniversalCoverSpace.base base₀)) :
    ∃ (n : Fin 3 → ℝ) (b : ℝ), n ⬝ᵥ n = 1 ∧ ∀ y ∈ A.leaf x, n ⬝ᵥ WithLp.ofLp y = b := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let _ := LeafOrientedComponent.t2Space A reg
  let _ := LeafOrientedComponent.connectedSpace A reg
  let _ := LeafOrientedComponent.pathConnectedSpace A reg
  have _ : NoncompactSpace (LeafOrientedComponent A reg) :=
    LeafOrientedComponent.noncompactSpace A reg (A.intrinsicLeaf_noncompact reg)
  let base₀ : LeafOrientedComponent A reg :=
    ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩
  let _ := UniversalCoverSpace.topology base₀
  let _ := UniversalCoverSpace.chartedSpace base₀
  let _ := UniversalCoverSpace.isManifold_complex base₀
  let _ := UniversalCoverSpace.t2Space base₀
  let _ := UniversalCoverSpace.simplyConnectedSpace base₀
  let _ := UniversalCoverSpace.noncompactSpace base₀
  obtain ⟨Ψ⟩ := simply_connected_hyperbolic_plane_diffeomorph (UniversalCoverSpace.base base₀) hhyp_U
  let π_U : UniversalCoverSpace (LeafOrientedComponent A reg) base₀ → LeafOrientedComponent A reg :=
    UniversalCoverSpace.proj
  let π_L : LeafOrientedComponent A reg → IntrinsicBlowdownLeaf A x := LeafOrientedComponent.proj A reg
  let F : ℂ → IntrinsicBlowdownLeaf A x := π_L ∘ π_U ∘ Ψ
  have hloc_U_real : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π_U := by
    intro u
    obtain ⟨L, hLu, hLeq⟩ := UniversalCoverSpace.isLocalDiffeomorph_proj base₀ u
    refine ⟨{ toPartialEquiv := L.toPartialEquiv
              open_source := L.open_source
              open_target := L.open_target
              contMDiffOn_toFun := fun z hz => by
                have h0 := contMDiffWithinAt_iff.mp (L.contMDiffOn_toFun z hz)
                rw [contMDiffWithinAt_iff]
                exact ⟨h0.1, (h0.2.restrict_scalars ℝ).of_le (by simp)⟩
              contMDiffOn_invFun := fun z hz => by
                have h0 := contMDiffWithinAt_iff.mp (L.contMDiffOn_invFun z hz)
                rw [contMDiffWithinAt_iff]
                exact ⟨h0.1, (h0.2.restrict_scalars ℝ).of_le (by simp)⟩ }, hLu, hLeq⟩
  have hloc_F : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := by
    intro z
    obtain ⟨L₁, hz₁, hEq₁⟩ := Ψ.isLocalDiffeomorph z
    obtain ⟨L₂, hz₂, hEq₂⟩ := hloc_U_real (Ψ z)
    obtain ⟨L₃, hz₃, hEq₃⟩ := LeafOrientedComponent.isLocalDiffeomorph_proj A reg (π_U (Ψ z))
    let L₁₂ := L₁.trans L₂
    let L := L₁₂.trans L₃
    have hz₁₂ : z ∈ L₁₂.source := ⟨hz₁, by change L₁ z ∈ L₂.source; rw [← hEq₁ hz₁]; exact hz₂⟩
    have hzL : z ∈ L.source := ⟨hz₁₂, by
      change L₂ (L₁ z) ∈ L₃.source
      rw [← hEq₁ hz₁, ← hEq₂ hz₂]
      exact hz₃⟩
    refine ⟨L, hzL, fun w hw => ?_⟩
    have hw₁ : w ∈ L₁.source := hw.1.1
    have hw₂ : L₁ w ∈ L₂.source := hw.1.2
    have hw₃ : L₂ (L₁ w) ∈ L₃.source := hw.2
    change π_L (π_U (Ψ w)) = L₃ (L₂ (L₁ w))
    rw [hEq₁ hw₁, hEq₂ hw₂]; exact hEq₃ hw₃
  have hcov_UΨ : IsCoveringMap (π_U ∘ Ψ) := by
    intro y
    obtain ⟨hdisc, V, hyV, hV_open, _, H, hHproj⟩ := UniversalCoverSpace.isCoveringMap_proj base₀ y
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := π_U ⁻¹' {y})
    refine ⟨hdisc, V, hyV, hV_open, hV_open.preimage ((UniversalCoverSpace.isCoveringMap_proj base₀).continuous.comp Ψ.continuous), ?_, ?_⟩
    · exact
        { toFun := fun z => H ⟨Ψ z.1, z.2⟩
          invFun := fun vf => ⟨Ψ.symm (H.symm vf).1, by
            change π_U (Ψ (Ψ.symm (H.symm vf).1)) ∈ V
            rw [Ψ.apply_symm_apply]
            exact (H.symm vf).2⟩
          left_inv := fun z => by ext; dsimp only; rw [H.symm_apply_apply, Ψ.symm_apply_apply]
          right_inv := fun vf => by
            dsimp only
            convert H.apply_symm_apply vf using 2
            exact Subtype.ext (Ψ.apply_symm_apply _)
          continuous_toFun := H.continuous.comp ((Ψ.continuous.comp continuous_subtype_val).subtype_mk _)
          continuous_invFun := (Ψ.symm.continuous.comp (continuous_subtype_val.comp H.symm.continuous)).subtype_mk
            (fun vf => by
              change π_U (Ψ (Ψ.symm (H.symm vf).1)) ∈ V
              rw [Ψ.apply_symm_apply]
              exact (H.symm vf).2) }
    · intro z
      exact hHproj ⟨Ψ z.1, z.2⟩
  have hfin_L : ∀ q : IntrinsicBlowdownLeaf A x, Finite (π_L ⁻¹' {q}) := by
    intro q
    let n₀ := harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)
    let f : (π_L ⁻¹' {q}) → Bool := fun r => decide (r.1.1.normal = n₀)
    refine Finite.of_injective f ?_
    intro r₁ r₂ hfeq
    apply Subtype.ext
    apply Subtype.ext
    have hp₁ : r₁.1.1.point = q := r₁.2
    have hp₂ : r₂.1.1.point = q := r₂.2
    refine LeafOrientedDoubleCover.ext (hp₁.trans hp₂.symm) ?_
    rcases r₁.1.1.mem with h1 | h1 <;> rcases r₂.1.1.mem with h2 | h2
    · rw [hp₁] at h1; rw [hp₂] at h2; exact h1.trans h2.symm
    · rw [hp₁] at h1; rw [hp₂] at h2
      by_cases hneg : -n₀ = n₀
      · rw [h1, h2, hneg]
      · have h1t : f r₁ = true := by simp [f, h1, n₀]
        have h2f : f r₂ = false := by
          change decide (r₂.1.1.normal = n₀) = false
          rw [h2]; exact decide_eq_false hneg
        rw [hfeq, h2f] at h1t; exact Bool.noConfusion h1t
    · rw [hp₁] at h1; rw [hp₂] at h2
      by_cases hneg : -n₀ = n₀
      · rw [h1, h2, hneg]
      · have h1f : f r₁ = false := by
          change decide (r₁.1.1.normal = n₀) = false
          rw [h1]; exact decide_eq_false hneg
        have h2t : f r₂ = true := by simp [f, h2, n₀]
        rw [hfeq, h2t] at h1f; exact Bool.noConfusion h1f
    · rw [hp₁] at h1; rw [hp₂] at h2; exact h1.trans h2.symm
  have hcov_F : IsCoveringMap F :=
    isCoveringMap_comp_finite_fiber (LeafOrientedComponent.isCoveringMap_proj A reg) hcov_UΨ hfin_L
  exact A.single_accumulation_double_leaf_planar_of_plane_cover hN_cont hN_unit hN_perp hfiner
    regular hits outside reg p double o absent only F hloc_F hcov_F

/-- If the connected oriented double-cover component of a regular single-accumulation double
blowdown leaf is hyperbolic (admits a Perron Green function), then the leaf is an affine plane. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_hyperbolic
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    (o : E3) (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    (hhyp : letI := LeafOrientedDoubleCover.topology A reg
            letI := LeafOrientedComponent.topology A reg
            letI := LeafOrientedComponent.t2Space A reg
            letI := LeafOrientedComponent.chartedSpace A reg
            HasPerronGreenFunction (LeafOrientedComponent A reg)
              (⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩ : LeafOrientedComponent A reg)) :
    ∃ (n : Fin 3 → ℝ) (b : ℝ), n ⬝ᵥ n = 1 ∧ ∀ y ∈ A.leaf x, n ⬝ᵥ WithLp.ofLp y = b := by
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.t2Space A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let _ := LeafOrientedComponent.connectedSpace A reg
  let _ := LeafOrientedComponent.pathConnectedSpace A reg
  have _ : NoncompactSpace (LeafOrientedComponent A reg) :=
    LeafOrientedComponent.noncompactSpace A reg (A.intrinsicLeaf_noncompact reg)
  let base₀ : LeafOrientedComponent A reg :=
    ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩
  exact A.single_accumulation_double_leaf_planar_of_universalCover_hyperbolic
    hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o absent only
    (hasPerronGreenFunction_universalCover base₀ hhyp)

end TwoAxisHelicoid.Paper
