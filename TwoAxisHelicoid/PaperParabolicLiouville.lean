import TwoAxisHelicoid.PaperHyperbolicRiemannSurfaceUniformization
import TwoAxisHelicoid.SurfaceHarmonicSandwich
import TwoAxisHelicoid.HarmonicPerronEnvelope

/-!
# Parabolic Liouville Theorem, Disk-Complement Hyperbolicity, and Unconditional Halfspace Double-Leaf Planarity

On any connected, noncompact, Hausdorff Riemann surface `M`:
1. `surface_subharmonic_add_global`: the sum of two globally subharmonic functions is subharmonic
   (via `harmonic_replacement_on_chart_disk`).
2. `parabolic_point_indep`: parabolicity `IsParabolicSurface M p` is independent of the pole `p`.
3. `compl_closed_chart_ball_connected`: removing a closed chart ball leaves a connected noncompact open set.
4. `hasPerronGreenFunction_compl_closedDisk`: removing any small closed chart disk `D̄_r(q)`
   disjoint from `p` ALWAYS yields a hyperbolic surface `M \ D̄_r(q)` (`HasPerronGreenFunction`),
   whether `M` itself is parabolic or hyperbolic.
5. `parabolic_harmonic_measure_eq_one`: when `IsParabolicSurface M p`, the Perron harmonic measure
   on `M \ D̄_r(p)` is identically `1`.
6. `parabolic_subharmonic_bounded_above_const` and `parabolic_superharmonic_bounded_below_const`:
   on any parabolic Riemann surface, every bounded-above subharmonic function is constant.
7. `BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_halfspace`: combining the
   hyperbolic universal-cover uniformization (`PaperHyperbolicRiemannSurfaceUniformization`) with
   the parabolic Liouville theorem gives **unconditional** planarity of every single-accumulation
   double blowdown leaf contained in a closed halfspace, with no auxiliary metric, covering map,
   or area-comparison parameters.
-/

noncomputable section

namespace TwoAxisHelicoid.Paper

open Complex Set Metric Filter Topology Function InnerProductSpace
open scoped Topology ContDiff Manifold Classical RealInnerProductSpace

private theorem harmonicAt_comp_conj_par {f : ℂ → ℝ} {z₀ : ℂ} (hf : HarmonicAt f (star z₀)) :
    HarmonicAt (fun z => f (star z)) z₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (star z₀) hf
  obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := f) (z := star z₀) (R := r) (fun _ hw => hsub hw)
  let G : ℂ → ℂ := fun z => star (F (star z))
  have hG_diff : DifferentiableOn ℂ G (ball z₀ r) := by
    intro z hz
    have hsz : star z ∈ ball (star z₀) r := by
      rw [mem_ball, dist_eq_norm, ← star_sub, norm_star]
      simpa [dist_eq_norm] using mem_ball.mp hz
    have hdF : HasDerivAt F (deriv F (star z)) (star z) := (hF_an (star z) hsz).differentiableAt.hasDerivAt
    have hlo : (fun w => F (star z + w) - F (star z) - w • deriv F (star z)) =o[𝓝 0] id :=
      hasDerivAt_iff_isLittleO_nhds_zero.mp hdF
    have hlo_conj : (fun w : ℂ => G (z + w) - G z - w • star (deriv F (star z))) =o[𝓝 0] id := by
      have htend : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
        have h1 : ContinuousAt (star : ℂ → ℂ) 0 := Complex.conjCLE.continuous.continuousAt
        simpa [ContinuousAt] using h1
      have hcomp := hlo.comp_tendsto htend
      refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
      filter_upwards [hcomp.bound hc] with w hw
      have h1 : G (z + w) - G z - w • star (deriv F (star z)) =
          star (F (star z + star w) - F (star z) - star w • deriv F (star z)) := by
        simp only [G, star_add, smul_eq_mul, star_sub, star_mul, star_star]; ring
      rw [h1, norm_star]
      simpa only [Function.comp_def, id_eq, norm_star] using hw
    exact (hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo_conj).differentiableAt.differentiableWithinAt
  have hG_an : AnalyticAt ℂ G z₀ := (hG_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hr)
  refine (harmonicAt_congr_nhds ?_).mp hG_an.harmonicAt_re
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  have hsz : star z ∈ ball (star z₀) r := by
    rw [mem_ball, dist_eq_norm, ← star_sub, norm_star]
    simpa [dist_eq_norm] using mem_ball.mp hz
  change (star (F (star z))).re = f (star z)
  rw [Complex.star_def, Complex.conj_re]
  exact hF_re hsz

/-- Maximum principle on a closed complex disk `closedBall c r` for a function continuous on the
closed disk and harmonic on the open disk. -/
private theorem harmonic_closedBall_le_of_sphere_le
    {w : ℂ → ℝ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hw_cont : ContinuousOn w (closedBall c r))
    (hw_harm : HarmonicOnNhd w (ball c r))
    (hw_edge : ∀ z ∈ sphere c r, w z ≤ B) :
    ∀ z ∈ closedBall c r, w z ≤ B := by
  intro z hz
  by_contra hgt
  push Not at hgt
  obtain ⟨zm, hzm_c, hzm_max⟩ := (isCompact_closedBall c r).exists_isMaxOn ⟨z, hz⟩ hw_cont
  have hzm_gt : B < w zm := lt_of_lt_of_le hgt (hzm_max hz)
  have hzm_ball : zm ∈ ball c r := by
    have hne : dist zm c ≠ r := fun heq => not_le.mpr hzm_gt (hw_edge zm (mem_sphere.mpr heq))
    exact lt_of_le_of_ne (mem_closedBall.mp hzm_c) hne
  let B_op : TopologicalSpace.Opens ℂ := ⟨ball c r, isOpen_ball⟩
  have _ : ConnectedSpace B_op :=
    isConnected_iff_connectedSpace.mp ⟨⟨c, mem_ball_self hr⟩, (convex_ball c r).isPreconnected⟩
  have hharm_B : ∀ y : B_op, SurfaceHarmonicGerm (fun q : B_op => w q.1 - w zm) y := fun y => by
    have hyh : HarmonicAt (fun q => w q - w zm) y.1 := (hw_harm y.1 y.2).sub (harmonicAt_const (c := w zm))
    obtain ⟨ry, hry, hsuby⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) y.1 hyh
    obtain ⟨G, hGan, hGre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := fun q => w q - w zm) (z := y.1) (R := ry) (fun _ hq => hsuby hq)
    refine ⟨fun q => G q.1,
      (hGan y.1 (mem_ball_self hry)).contDiffAt.contMDiffAt.comp y
        (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := B_op)).contMDiffAt, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (ball_mem_nhds y.1 hry)] with q hq
    exact (hGre hq).symm
  have hconst : ∀ t ∈ ball c r, w t = w zm := fun t ht => by
    by_contra hne0
    have hlt : w t - w zm < 0 :=
      lt_of_le_of_ne (sub_nonpos.mpr (hzm_max (ball_subset_closedBall ht))) (sub_ne_zero.mpr hne0)
    have hlt_m := harmonic_negative_of_one_negative hharm_B
      (fun y => sub_nonpos.mpr (hzm_max (ball_subset_closedBall y.2))) ⟨⟨t, ht⟩, hlt⟩ ⟨zm, hzm_ball⟩
    simp at hlt_m
  -- Approach boundary point `c + r` from inside the open disk along `t ↦ c + (t : ℂ)` as `t → r⁻`!
  let z_bd : ℂ := c + (r : ℂ)
  have hz_bd_sph : z_bd ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hcont_line : Continuous (fun t : ℝ => c + (t : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have htend_z : Tendsto (fun t : ℝ => c + (t : ℂ)) (𝓝[<] r) (𝓝[closedBall c r] z_bd) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont_line.continuousAt (x := r)).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with t ⟨ht0, htr⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact htr.le
  have hlim1 : Tendsto (fun t : ℝ => w (c + (t : ℂ))) (𝓝[<] r) (𝓝 (w z_bd)) :=
    (hw_cont z_bd (sphere_subset_closedBall hz_bd_sph)).tendsto.comp htend_z
  have hlim2 : Tendsto (fun t : ℝ => w (c + (t : ℂ))) (𝓝[<] r) (𝓝 (w zm)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with t ⟨ht0, htr⟩
    have hmem : c + (t : ℂ) ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact htr
    exact (hconst _ hmem).symm
  have _ : NeBot (𝓝[<] r) := nhdsLT_neBot r
  have heq_bd : w zm = w z_bd := tendsto_nhds_unique hlim2 hlim1
  linarith [hw_edge z_bd hz_bd_sph]

/-- On any connected, noncompact, Hausdorff Riemann surface, the sum of two globally subharmonic
functions is subharmonic. -/
theorem surface_subharmonic_add_global
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {u v : M → ℝ} (hu : ∀ x, SurfaceSubharmonicAt u x) (hv : ∀ x, SurfaceSubharmonicAt v x) :
    ∀ x, SurfaceSubharmonicAt (fun y => u y + v y) x := by
  intro x
  refine ⟨(hu x).1.add (hv x).1, fun h hh hmax => ?_⟩
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hh_orig : SurfaceHarmonicGerm h x := hh
  obtain ⟨F, hF, hFeq⟩ := hh
  have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxs] using (e.symm.continuousAt (e.map_source hxs)).tendsto
  have hcomb : ∀ᶠ z in 𝓝 (e x),
      z ∈ e.target ∧
      u (e.symm z) + v (e.symm z) - h (e.symm z) ≤ u x + v x - h x ∧
      h (e.symm z) = (F (e.symm z)).re ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F (e.symm z) := by
    have hF_ev : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F y :=
      (contMDiffAt_iff_contMDiffAt_nhds (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (by simp : (ω : WithTop ℕ∞) ≠ ∞)).mp hF
    filter_upwards [e.open_target.mem_nhds (e.map_source hxs),
      hback.eventually hmax, hback.eventually hFeq, hback.eventually hF_ev] with z hzt hzm hzeq hzF
    exact ⟨hzt, hzm, hzeq, hzF⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hcomb
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall (e x) r ⊆ ball (e x) r₀ := closedBall_subset_ball (half_lt_self hr₀)
  have hcb_t : closedBall (e x) r ⊆ e.target := fun z hz => (hball₀ (hcb_sub hz)).1
  have hchart_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)
  obtain ⟨u', hu'_sub, hu_le, hu'_eq, hu'_harm⟩ :=
    harmonic_replacement_on_chart_disk hchart_max hr hcb_t hu
  obtain ⟨v', hv'_sub, hv_le, hv'_eq, hv'_harm⟩ :=
    harmonic_replacement_on_chart_disk hchart_max hr hcb_t hv
  let w : ℂ → ℝ := fun z => u' (e.symm z) + v' (e.symm z) - h (e.symm z)
  have hw_cont : ContinuousOn w (closedBall (e x) r) := by
    intro z hz
    have hzt := hcb_t hz
    have hcu : ContinuousAt (u' ∘ e.symm) z := (hu'_sub (e.symm z)).1.comp (e.symm.continuousAt hzt)
    have hcv : ContinuousAt (v' ∘ e.symm) z := (hv'_sub (e.symm z)).1.comp (e.symm.continuousAt hzt)
    have hch : ContinuousAt (h ∘ e.symm) z := by
      have hcz := hball₀ (hcb_sub hz)
      have hcF : ContinuousAt (fun t => (F (e.symm t)).re) z :=
        Complex.continuous_re.continuousAt.comp (hcz.2.2.2.continuousAt.comp (e.symm.continuousAt hzt))
      refine hcF.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (hcb_sub hz)] with t ht
      exact (hball₀ ht).2.2.1.symm
    exact ((hcu.add hcv).sub hch).continuousWithinAt
  have hw_harm : HarmonicOnNhd w (ball (e x) r) := by
    intro z hz
    have hzt : z ∈ e.target := hcb_t (ball_subset_closedBall hz)
    have hh_z : HarmonicAt (h ∘ e.symm) z := by
      have hF_z : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F (e.symm z) := (hball₀ (hcb_sub (ball_subset_closedBall hz))).2.2.2
      have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (F ∘ e.symm) z :=
        hF_z.comp z (contMDiffAt_symm_of_mem_maximalAtlas hchart_max hzt)
      have han : AnalyticAt ℂ (F ∘ e.symm) z := (contMDiffAt_iff_contDiffAt.mp hcomp).analyticAt
      refine (harmonicAt_congr_nhds ?_).mp han.harmonicAt_re
      filter_upwards [isOpen_ball.mem_nhds (hcb_sub (ball_subset_closedBall hz))] with t ht
      exact (hball₀ ht).2.2.1.symm
    exact ((hu'_harm z hz).add (hv'_harm z hz)).sub hh_z
  have hw_edge : ∀ z ∈ sphere (e x) r, w z ≤ u x + v x - h x := by
    intro z hz
    have hzc : z ∈ closedBall (e x) r := sphere_subset_closedBall hz
    have hnot_ball : e.symm z ∉ e.symm '' ball (e x) r := by
      rintro ⟨z', hz', heq⟩
      have hzz' : z = z' := by
        rw [← e.right_inv (hcb_t hzc), ← heq, e.right_inv (hcb_t (ball_subset_closedBall hz'))]
      rw [← hzz', mem_ball] at hz'
      rw [mem_sphere] at hz
      linarith
    have hequ : u' (e.symm z) = u (e.symm z) := hu'_eq hnot_ball
    have heqv : v' (e.symm z) = v (e.symm z) := hv'_eq hnot_ball
    dsimp only [w]
    rw [hequ, heqv]
    exact (hball₀ (hcb_sub hzc)).2.1
  have hw_le : ∀ z ∈ closedBall (e x) r, w z ≤ u x + v x - h x :=
    harmonic_closedBall_le_of_sphere_le hr hw_cont hw_harm hw_edge
  have hw_ex : w (e x) ≤ u x + v x - h x := hw_le (e x) (mem_closedBall_self hr.le)
  have hu_at_x : u' x = u x := by
    have h1 : w (e x) = u' x + v' x - h x := by dsimp only [w]; rw [e.left_inv hxs]
    linarith [hu_le x, hv_le x]
  have hv_at_x : v' x = v x := by
    have h1 : w (e x) = u' x + v' x - h x := by dsimp only [w]; rw [e.left_inv hxs]
    linarith [hu_le x, hv_le x]
  have hu'_germ : SurfaceHarmonicGerm u' x := by
    obtain ⟨ru, hru, hsub_u⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) (e x) (hu'_harm (e x) (mem_ball_self hr))
    obtain ⟨Gu, hGu_an, hGu_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := u' ∘ e.symm) (z := e x) (R := ru) (fun _ hz => hsub_u hz)
    refine ⟨fun y => Gu (e y),
      (hGu_an (e x) (mem_ball_self hru)).contDiffAt.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas hchart_max hxs), ?_⟩
    filter_upwards [e.open_source.mem_nhds hxs, (e.continuousAt hxs).eventually (ball_mem_nhds (e x) hru)] with y hys hyb
    simpa [e.left_inv hys] using (hGu_re hyb).symm
  have hv'_germ : SurfaceHarmonicGerm v' x := by
    obtain ⟨rv, hrv, hsub_v⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) (e x) (hv'_harm (e x) (mem_ball_self hr))
    obtain ⟨Gv, hGv_an, hGv_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := v' ∘ e.symm) (z := e x) (R := rv) (fun _ hz => hsub_v hz)
    refine ⟨fun y => Gv (e y),
      (hGv_an (e x) (mem_ball_self hrv)).contDiffAt.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas hchart_max hxs), ?_⟩
    filter_upwards [e.open_source.mem_nhds hxs, (e.continuousAt hxs).eventually (ball_mem_nhds (e x) hrv)] with y hys hyb
    simpa [e.left_inv hys] using (hGv_re hyb).symm
  have hu_eq_u' : (fun y => u y - u' y) =ᶠ[𝓝 x] fun _ => u x - u' x :=
    (hu x).2 u' hu'_germ (Filter.Eventually.of_forall fun y => by linarith [hu_le y, hu_at_x])
  have hv_eq_v' : (fun y => v y - v' y) =ᶠ[𝓝 x] fun _ => v x - v' x :=
    (hv x).2 v' hv'_germ (Filter.Eventually.of_forall fun y => by linarith [hv_le y, hv_at_x])
  have hw_eq_const : (fun y => u' y + v' y - h y) =ᶠ[𝓝 x] fun _ => u x + v x - h x := by
    have hsum_harm : SurfaceHarmonicGerm (fun y => u' y + v' y) x := by
      obtain ⟨G₁, hG₁, hG₁eq⟩ := hu'_germ
      obtain ⟨G₂, hG₂, hG₂eq⟩ := hv'_germ
      refine ⟨fun y => G₁ y + G₂ y, hG₁.add hG₂, ?_⟩
      filter_upwards [hG₁eq, hG₂eq] with y h1 h2
      simp [Complex.add_re, h1, h2]
    have hmax_uv : IsLocalMax (fun y => (u' y + v' y) - h y) x := by
      filter_upwards [e.open_source.mem_nhds hxs, (e.continuousAt hxs).eventually (ball_mem_nhds (e x) hr)] with y hys hyb
      have h1 := hw_le (e y) (ball_subset_closedBall hyb)
      dsimp only [w] at h1
      rw [e.left_inv hys] at h1
      linarith [hu_at_x, hv_at_x]
    filter_upwards [hsum_harm.subharmonicAt.2 h hh_orig hmax_uv] with y hy
    linarith [hu_at_x, hv_at_x]
  filter_upwards [hu_eq_u', hv_eq_v', hw_eq_const] with y hyu hyv hyw
  linarith [hu_at_x, hv_at_x]

/-- Parabolicity of a connected, noncompact, Hausdorff Riemann surface is independent of the
chosen base pole `p`. -/
theorem parabolic_point_indep
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (hpar : IsParabolicSurface M p) (q : M) :
    IsParabolicSurface M q := by
  rcases perron_green_dichotomy q with hhyp_q | hpar_q
  · exfalso
    have hhyp_p : HasPerronGreenFunction M p := hasPerronGreenFunction_point_indep hhyp_q p
    obtain ⟨w⟩ : Nonempty (openSurfacePuncture p) := by
      have hne : ({p}ᶜ : Set M).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        have hcomp : IsCompact (univ : Set M) := by rw [← hempty]; exact isCompact_singleton
        exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcomp)
      exact ⟨⟨hne.some, hne.some_mem⟩⟩
    obtain ⟨B, hB⟩ := hhyp_p w
    obtain ⟨u, hu, hgt⟩ := hpar w B
    have hle : u w ≤ B := hB ⟨⟨u, hu⟩, mem_univ _, rfl⟩
    linarith
  · exact hpar_q

/-- Removing a closed chart ball `e.symm '' closedBall (e q) r` (with `closedBall (e q) (2*r) ⊆ e.target`)
from a connected Hausdorff noncompact Riemann surface leaves a connected, noncompact open subset. -/
theorem compl_closed_chart_ball_connected
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (q : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ q q) (2 * r) ⊆ (chartAt ℂ q).target) :
    let e := chartAt ℂ q
    let D : Set M := e.symm '' closedBall (e q) r
    IsClosed D ∧ IsCompact D ∧ IsConnected (Dᶜ : Set M) ∧
    NoncompactSpace (⟨Dᶜ, ((isCompact_closedBall (e q) r).image_of_continuousOn
      (e.continuousOn_symm.mono ((closedBall_subset_closedBall (by linarith)).trans hsub))).isClosed.isOpen_compl⟩ :
      TopologicalSpace.Opens M) := by
  let e := chartAt ℂ q
  let D : Set M := e.symm '' closedBall (e q) r
  have hsub1 : closedBall (e q) r ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hD_comp : IsCompact D :=
    (isCompact_closedBall (e q) r).image_of_continuousOn (e.continuousOn_symm.mono hsub1)
  have hD_closed : IsClosed D := hD_comp.isClosed
  have hD_compl_ne : (Dᶜ : Set M).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have : IsCompact (univ : Set M) := by rw [← hempty]; exact hD_comp
    exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp this)
  have hconn : IsConnected (Dᶜ : Set M) := by
    refine ⟨hD_compl_ne, ?_⟩
    let A_c : Set ℂ := ball (e q) (2 * r) \ closedBall (e q) r
    have hAc_conn : IsPreconnected A_c := by
      let Φ : ℝ × ℝ → ℂ := fun p => e q + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
      have hΦ_cont : Continuous Φ :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
      have hdom_conn : IsPreconnected (Ioo r (2 * r) ×ˢ (univ : Set ℝ)) :=
        (convex_Ioo r (2 * r)).isPreconnected.prod isPreconnected_univ
      have himg : Φ '' (Ioo r (2 * r) ×ˢ (univ : Set ℝ)) = A_c := by
        ext z
        constructor
        · rintro ⟨⟨t, θ⟩, ⟨⟨ht1, ht2⟩, _⟩, rfl⟩
          have hnorm : ‖Φ (t, θ) - e q‖ = t := by
            simp only [Φ, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Complex.norm_exp_I_mul_ofReal, mul_one]
          exact ⟨by rw [mem_ball, dist_eq_norm, hnorm]; exact ht2,
            by rw [mem_closedBall, dist_eq_norm, hnorm]; linarith⟩
        · rintro ⟨hball, hnot⟩
          rw [mem_ball, dist_eq_norm] at hball
          rw [mem_closedBall, dist_eq_norm, not_le] at hnot
          let w := z - e q
          refine ⟨(‖w‖, Complex.arg w), ⟨⟨hnot, hball⟩, trivial⟩, ?_⟩
          dsimp only [Φ]
          have hpol := Complex.norm_mul_exp_arg_mul_I w
          rw [mul_comm Complex.I, hpol]
          ring
      rw [← himg]
      exact hdom_conn.image Φ hΦ_cont.continuousOn
    have hAc_sub_t : A_c ⊆ e.target := sdiff_subset.trans (ball_subset_closedBall.trans hsub)
    let A : Set M := e.symm '' A_c
    have hA_conn : IsPreconnected A := hAc_conn.image e.symm (e.continuousOn_symm.mono hAc_sub_t)
    have hA_sub_compl : A ⊆ Dᶜ := by
      rintro y ⟨z, ⟨hzb, hzn⟩, rfl⟩ ⟨z', hz'c, heq⟩
      have hzz' : z = z' := by
        rw [← e.right_inv (hAc_sub_t ⟨hzb, hzn⟩), ← heq, e.right_inv (hsub1 hz'c)]
      exact hzn (hzz' ▸ hz'c)
    intro U V hUo hVo hcov hU_ne hV_ne
    by_cases hAUV : (A ∩ (U ∩ V)).Nonempty
    · obtain ⟨y, hyA, hyUV⟩ := hAUV
      exact ⟨y, hA_sub_compl hyA, hyUV⟩
    · have hA_either : A ⊆ U ∨ A ⊆ V := by
        by_contra hnot
        have h1 : ¬ A ⊆ U := fun h => hnot (Or.inl h)
        have h2 : ¬ A ⊆ V := fun h => hnot (Or.inr h)
        rw [Set.not_subset] at h1 h2
        obtain ⟨y₁, hy₁A, hy₁nU⟩ := h1
        obtain ⟨y₂, hy₂A, hy₂nV⟩ := h2
        have hy₁V : y₁ ∈ V := (hcov (hA_sub_compl hy₁A)).resolve_left hy₁nU
        have hy₂U : y₂ ∈ U := (hcov (hA_sub_compl hy₂A)).resolve_right hy₂nV
        exact hAUV (hA_conn U V hUo hVo (hA_sub_compl.trans hcov) ⟨y₂, hy₂A, hy₂U⟩ ⟨y₁, hy₁A, hy₁V⟩)
      have hW_open : IsOpen (e.symm '' ball (e q) (2 * r)) := by
        have hsub2 : ball (e q) (2 * r) ⊆ e.target := ball_subset_closedBall.trans hsub
        have heq : e.symm '' ball (e q) (2 * r) = e.source ∩ e ⁻¹' ball (e q) (2 * r) := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            refine ⟨e.map_target (hsub2 hz), ?_⟩
            show e (e.symm z) ∈ ball (e q) (2 * r)
            rwa [e.right_inv (hsub2 hz)]
          · rintro ⟨hys, hball⟩
            exact ⟨e y, hball, e.left_inv hys⟩
        rw [heq]
        exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
      have hD_sub_W : D ⊆ e.symm '' ball (e q) (2 * r) :=
        image_mono (closedBall_subset_ball (by linarith))
      have hWA : (e.symm '' ball (e q) (2 * r)) \ D ⊆ A := by
        rintro y ⟨⟨z, hz, rfl⟩, hynD⟩
        refine ⟨z, ⟨hz, fun hzc => hynD ⟨z, hzc, rfl⟩⟩, rfl⟩
      rcases hA_either with hAU | hAV
      · let U' : Set M := U ∪ e.symm '' ball (e q) (2 * r)
        let V' : Set M := V ∩ Dᶜ
        have hU'_open : IsOpen U' := hUo.union hW_open
        have hV'_open : IsOpen V' := hVo.inter hD_closed.isOpen_compl
        have hcov' : (univ : Set M) ⊆ U' ∪ V' := by
          intro y _
          by_cases hyD : y ∈ D
          · exact Or.inl (Or.inr (hD_sub_W hyD))
          · rcases hcov hyD with hyU | hyV
            · exact Or.inl (Or.inl hyU)
            · exact Or.inr ⟨hyV, hyD⟩
        obtain ⟨y, _, hyU', hyV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov'
          (by obtain ⟨u, _, huU⟩ := hU_ne; exact ⟨u, trivial, Or.inl huU⟩)
          (by obtain ⟨v, hvD, hvV⟩ := hV_ne; exact ⟨v, trivial, hvV, hvD⟩)
        rcases hyU' with hyU | hyW
        · exact ⟨y, hyV'.2, hyU, hyV'.1⟩
        · exact ⟨y, hyV'.2, hAU (hWA ⟨hyW, hyV'.2⟩), hyV'.1⟩
      · let U' : Set M := U ∩ Dᶜ
        let V' : Set M := V ∪ e.symm '' ball (e q) (2 * r)
        have hU'_open : IsOpen U' := hUo.inter hD_closed.isOpen_compl
        have hV'_open : IsOpen V' := hVo.union hW_open
        have hcov' : (univ : Set M) ⊆ U' ∪ V' := by
          intro y _
          by_cases hyD : y ∈ D
          · exact Or.inr (Or.inr (hD_sub_W hyD))
          · rcases hcov hyD with hyU | hyV
            · exact Or.inl ⟨hyU, hyD⟩
            · exact Or.inr (Or.inl hyV)
        obtain ⟨y, _, hyU', hyV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov'
          (by obtain ⟨u, huD, huU⟩ := hU_ne; exact ⟨u, trivial, huU, huD⟩)
          (by obtain ⟨v, _, hvV⟩ := hV_ne; exact ⟨v, trivial, Or.inl hvV⟩)
        rcases hyV' with hyV | hyW
        · exact ⟨y, hyU'.2, hyU'.1, hyV⟩
        · exact ⟨y, hyU'.2, hyU'.1, hAV (hWA ⟨hyW, hyU'.2⟩)⟩
  have hnc : NoncompactSpace (⟨Dᶜ, hD_closed.isOpen_compl⟩ : TopologicalSpace.Opens M) := by
    rw [← not_compactSpace_iff]
    intro hcomp
    have hDc_comp : IsCompact (Dᶜ : Set M) := by
      have h1 : IsCompact (univ : Set (⟨Dᶜ, hD_closed.isOpen_compl⟩ : TopologicalSpace.Opens M)) := isCompact_univ
      have h2 := h1.image continuous_subtype_val
      convert h2 using 1
      ext y; simp
    have huniv_comp : IsCompact (univ : Set M) := by
      rw [← union_compl_self D]
      exact hD_comp.union hDc_comp
    exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp huniv_comp)
  exact ⟨hD_closed, hD_comp, hconn, hnc⟩

private theorem subharmonic_nonpos_on_compl_disk
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target)
    {v : (⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
      (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩ : TopologicalSpace.Opens M) → ℝ}
    (hv_sub : ∀ x, SurfaceSubharmonicAt v x)
    {K : Set M} (hK : IsCompact K)
    (houter : ∀ x, x.1 ∉ K → v x ≤ 0)
    (hbdry : ∀ q ∈ (chartAt ℂ p).symm '' sphere (chartAt ℂ p p) r,
      ∀ ε > 0, ∀ᶠ y in 𝓝 q, ∀ (hy : y ∈ (((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ : Set M)),
        v ⟨y, hy⟩ ≤ ε) :
    ∀ x, v x ≤ 0 := by
  let e := chartAt ℂ p
  let D : Set M := e.symm '' closedBall (e p) r
  obtain ⟨hD_closed, hD_comp, hΩ_conn, hΩ_nc⟩ := compl_closed_chart_ball_connected p hr hsub
  let Ω : TopologicalSpace.Opens M := ⟨Dᶜ, hD_closed.isOpen_compl⟩
  have _ : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ_conn
  have _ : NoncompactSpace Ω := hΩ_nc
  intro x₀
  by_contra hpos; push Not at hpos
  let ε : ℝ := v x₀ / 2
  have hε_pos : 0 < ε := half_pos hpos
  have hsub1 : closedBall (e p) r ⊆ e.target := (closedBall_subset_closedBall (by linarith)).trans hsub
  have hW_cov : ∀ q ∈ e.symm '' sphere (e p) r,
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∀ y ∈ U, ∀ (hy : y ∈ (Ω : Set M)), v ⟨y, hy⟩ ≤ ε := by
    intro q hq
    obtain ⟨U, hU_sub, hU_open, hqU⟩ := _root_.mem_nhds_iff.mp (hbdry q hq ε hε_pos)
    exact ⟨U, hU_open, hqU, fun y hy hyΩ => hU_sub hy hyΩ⟩
  choose U hU_open hqU hU_le using hW_cov
  let S_bd : Set M := e.symm '' sphere (e p) r
  have hS_comp : IsCompact S_bd :=
    (isCompact_sphere (e p) r).image_of_continuousOn (e.continuousOn_symm.mono (sphere_subset_closedBall.trans hsub1))
  have hS_open_nhds : ∃ W : Set M, IsOpen W ∧ S_bd ⊆ W ∧ ∀ y ∈ W, ∀ (hy : y ∈ (Ω : Set M)), v ⟨y, hy⟩ ≤ ε := by
    have hcov2 : S_bd ⊆ ⋃ (q : S_bd), U q.1 q.2 := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqU q hq⟩
    obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover (fun q : S_bd => U q.1 q.2) (fun q => hU_open q.1 q.2) hcov2
    refine ⟨⋃ q ∈ F, U q.1 q.2, isOpen_biUnion fun q _ => hU_open q.1 q.2, hF, fun y hy hyΩ => ?_⟩
    obtain ⟨q, _, hyq⟩ := mem_iUnion₂.mp hy
    exact hU_le q.1 q.2 y hyq hyΩ
  obtain ⟨W_bd, hW_open, hS_sub_W, hW_le⟩ := hS_open_nhds
  have hDW_open : IsOpen (D ∪ W_bd) := by
    have hD_int_eq : D ∪ W_bd = (e.symm '' ball (e p) r) ∪ W_bd := by
      ext y; constructor
      · rintro (⟨z, hz, rfl⟩ | hyW)
        · by_cases hsp : z ∈ sphere (e p) r
          · exact Or.inr (hS_sub_W ⟨z, hsp, rfl⟩)
          · exact Or.inl ⟨z, lt_of_le_of_ne (mem_closedBall.mp hz) hsp, rfl⟩
        · exact Or.inr hyW
      · rintro (⟨z, hz, rfl⟩ | hyW)
        · exact Or.inl ⟨z, ball_subset_closedBall hz, rfl⟩
        · exact Or.inr hyW
    rw [hD_int_eq]
    have hball_open : IsOpen (e.symm '' ball (e p) r) := by
      have hsub_b : ball (e p) r ⊆ e.target := ball_subset_closedBall.trans hsub1
      have heq : e.symm '' ball (e p) r = e.source ∩ e ⁻¹' ball (e p) r := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨e.map_target (hsub_b hz), ?_⟩
          show e (e.symm z) ∈ ball (e p) r; rwa [e.right_inv (hsub_b hz)]
        · rintro ⟨hys, hzb⟩; exact ⟨e y, hzb, e.left_inv hys⟩
      rw [heq]
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
    exact hball_open.union hW_open
  let K_rem : Set M := K \ (D ∪ W_bd)
  have hKrem_comp : IsCompact K_rem := hK.diff hDW_open
  have hKrem_sub_Ω : K_rem ⊆ (Ω : Set M) := fun y hy hyD => hy.2 (Or.inl hyD)
  let K_Ω : Set Ω := Subtype.val ⁻¹' K_rem
  have hKΩ_comp : IsCompact K_Ω := by
    have h1 : IsCompact ((Subtype.val : Ω → M) '' K_Ω) := by
      have heq : (Subtype.val : Ω → M) '' K_Ω = K_rem := by
        ext y; constructor
        · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
        · intro hy; exact ⟨⟨y, hKrem_sub_Ω hy⟩, hy, rfl⟩
      rw [heq]; exact hKrem_comp
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr h1
  have hx₀_KΩ : x₀ ∈ K_Ω := by
    refine ⟨?_, ?_⟩
    · by_contra hnotK; linarith [houter x₀ hnotK]
    · rintro (hD | hW)
      · exact x₀.2 hD
      · have hle := hW_le x₀.1 hW x₀.2
        dsimp only [ε] at hle; linarith
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_sub x).1
  obtain ⟨xm, hxm_K, hxm_max⟩ := hKΩ_comp.exists_isMaxOn ⟨x₀, hx₀_KΩ⟩ hv_cont.continuousOn
  have hxm_gt : ε < v xm := lt_of_lt_of_le (by dsimp only [ε]; linarith) (hxm_max hx₀_KΩ)
  have hxm_global : ∀ y : Ω, v y ≤ v xm := fun y => by
    by_cases hyK : y ∈ K_Ω
    · exact hxm_max hyK
    · have hle_ε : v y ≤ ε := by
        by_cases hy_inK : y.1 ∈ K
        · have hyDW : y.1 ∈ D ∪ W_bd := by by_contra h; exact hyK ⟨hy_inK, h⟩
          exact hW_le y.1 (hyDW.resolve_left y.2) y.2
        · exact (houter y hy_inK).trans hε_pos.le
      linarith
  let S_max : Set Ω := {y : Ω | v y = v xm}
  have hSmax_closed : IsClosed S_max := isClosed_eq hv_cont continuous_const
  have hSmax_open : IsOpen S_max := isOpen_iff_mem_nhds.mpr fun y hy => by
    have hloc : IsLocalMax (fun z : Ω => v z - 0) y :=
      Filter.Eventually.of_forall fun z => by
        show v z - 0 ≤ v y - 0
        have hy' : v y = v xm := hy
        linarith [hxm_global z]
    filter_upwards [(hv_sub y).2 (fun _ => 0) (surface_harmonic_const 0 y) hloc] with z hz
    simp only [sub_zero] at hz
    exact hz.trans hy
  have hSmax_univ : S_max = univ :=
    (isClopen_iff.mp ⟨hSmax_closed, hSmax_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨xm, rfl⟩)
  have hex_out : ∃ y : Ω, y.1 ∉ K := by
    by_contra hall; push Not at hall
    have huniv_sub : (univ : Set M) ⊆ D ∪ K := fun z _ => by
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      · exact Or.inr (hall ⟨z, hzD⟩)
    have huniv_comp : IsCompact (univ : Set M) := (hD_comp.union hK).of_isClosed_subset isClosed_univ huniv_sub
    exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp huniv_comp)
  obtain ⟨y_out, hy_out⟩ := hex_out
  have h1 : v y_out = v xm := by
    have : y_out ∈ S_max := by rw [hSmax_univ]; exact mem_univ _
    exact this
  linarith [houter y_out hy_out]

private theorem punctured_disk_log_growth_bound
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    {p : M} {r C B : ℝ} (hr : 0 < r)
    (hsub_t : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target)
    {u : openSurfacePuncture p → ℝ}
    (hu_sub : ∀ x, SurfaceSubharmonicAt u x)
    (hu_pole : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      openSetExtension (openSurfacePuncture p) u ((chartAt ℂ p).symm z) ≤
        -Real.log ‖z - chartAt ℂ p p‖ + C)
    (hu_edge : ∀ z ∈ sphere (chartAt ℂ p p) r,
      openSetExtension (openSurfacePuncture p) u ((chartAt ℂ p).symm z) ≤ B) :
    ∀ z ∈ closedBall (chartAt ℂ p p) r \ {chartAt ℂ p p},
      openSetExtension (openSurfacePuncture p) u ((chartAt ℂ p).symm z) ≤
        B + Real.log (r / ‖z - chartAt ℂ p p‖) := by
  let e := chartAt ℂ p
  let a := e p
  let g : ℂ → ℝ := fun z => openSetExtension (openSurfacePuncture p) u (e.symm z) + Real.log ‖z - a‖
  have hg_cont : ContinuousOn g (closedBall a r \ {a}) := by
    intro z hz
    have hzt : z ∈ e.target := hsub_t hz.1
    have hza : z ≠ a := hz.2
    have hzne : e.symm z ≠ p := fun heq => hza (show z = a by rw [← e.right_inv hzt, heq])
    have hu_cont : ContinuousAt (fun w => openSetExtension (openSurfacePuncture p) u (e.symm w)) z := by
      have h1 : ContinuousAt u ⟨e.symm z, hzne⟩ := (hu_sub ⟨e.symm z, hzne⟩).1
      have h2 : ContinuousAt (openSetExtension (openSurfacePuncture p) u) (e.symm z) := by
        rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
        intro s hs
        rw [openSetExtension_val _ _ ⟨e.symm z, hzne⟩] at hs
        exact (eventually_open_subtype_val (openSurfacePuncture p) ⟨e.symm z, hzne⟩ _).mpr
          ((h1.eventually hs).mono fun w hw => by rwa [openSetExtension_val])
      exact h2.comp (e.symm.continuousAt hzt)
    have hlog_cont : ContinuousAt (fun w : ℂ => Real.log ‖w - a‖) z :=
      ((continuousAt_id.sub continuousAt_const).norm).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
    exact (hu_cont.add hlog_cont).continuousWithinAt
  have hg_sub : ∀ z ∈ ball a r \ {a}, SurfaceSubharmonicAt g z := by
    intro z hz
    have hzt : z ∈ e.target := hsub_t (ball_subset_closedBall hz.1)
    have hza : z ≠ a := hz.2
    have hzne : e.symm z ≠ p := fun heq => hza (show z = a by rw [← e.right_inv hzt, heq])
    refine ⟨hg_cont.continuousAt (Filter.mem_of_superset ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz) (sdiff_subset_sdiff_left ball_subset_closedBall)), fun h hh hmax => ?_⟩
    obtain ⟨Fh, hFh, hFheq⟩ := hh
    have hh_harm : HarmonicAt h z :=
      (harmonicAt_congr_nhds (hFheq.mono fun _ hy => hy.symm)).mp
        (contMDiffAt_iff_contDiffAt.mp hFh).analyticAt.harmonicAt_re
    have hlog_harm : HarmonicAt (fun w : ℂ => Real.log ‖w - a‖) z := by
      have hne : z - a ≠ 0 := sub_ne_zero.mpr hza
      let c : ℂ := (z - a)⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero hne
      have hslit : c * (z - a) ∈ Complex.slitPlane := by rw [inv_mul_cancel₀ hne]; exact Complex.one_mem_slitPlane
      have han_log : AnalyticAt ℂ Complex.log (c * (z - a)) :=
        DifferentiableOn.analyticOnNhd (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
          Complex.isOpen_slitPlane _ hslit
      have han : AnalyticAt ℂ (fun w => Complex.log (c * (w - a))) z :=
        AnalyticAt.comp (g := Complex.log) (f := fun w => c * (w - a)) han_log
          (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      refine (harmonicAt_congr_nhds ?_).mp (han.harmonicAt_re.sub (harmonicAt_const (c := Real.log ‖c‖)))
      filter_upwards [(continuousAt_id.sub continuousAt_const).eventually (isOpen_ne.mem_nhds hne)] with w hw
      have hw' : w - a ≠ 0 := hw
      change (Complex.log (c * (w - a))).re - Real.log ‖c‖ = Real.log ‖w - a‖
      rw [Complex.log_re, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hw')]
      ring
    have hdiff_harm : HarmonicAt (fun w => h w - Real.log ‖w - a‖) z := hh_harm.sub hlog_harm
    obtain ⟨r_h, hr_h, hsub_h⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) z hdiff_harm
    obtain ⟨H, hH_an, hH_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := fun w => h w - Real.log ‖w - a‖) (z := z) (R := r_h) (fun _ hw => hsub_h hw)
    have hH_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H z := (hH_an z (mem_ball_self hr_h)).contDiffAt.contMDiffAt
    let hM : openSurfacePuncture p → ℝ := fun w => h (e w.1) - Real.log ‖e w.1 - a‖
    have hhM_germ : SurfaceHarmonicGerm hM ⟨e.symm z, hzne⟩ := by
      have he_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : openSurfacePuncture p => e w.1) ⟨e.symm z, hzne⟩ :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := p))
          (e.map_target hzt)).comp ⟨e.symm z, hzne⟩
          (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := openSurfacePuncture p)).contMDiffAt
      have hH_at' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H (e (e.symm z)) := by
        rw [e.right_inv hzt]; exact hH_at
      refine ⟨fun w => H (e w.1), hH_at'.comp (⟨e.symm z, hzne⟩ : openSurfacePuncture p) he_at, ?_⟩
      have hev : ∀ᶠ w : openSurfacePuncture p in 𝓝 ⟨e.symm z, hzne⟩, e w.1 ∈ ball z r_h :=
        he_at.continuousAt.eventually (by change ball z r_h ∈ 𝓝 (e (e.symm z)); rw [e.right_inv hzt]; exact ball_mem_nhds z hr_h)
      exact hev.mono fun w hw => (hH_re hw).symm
    have hmax_M : IsLocalMax (fun w : openSurfacePuncture p => u w - hM w) ⟨e.symm z, hzne⟩ := by
      have hcont_e : ContinuousAt (fun w : openSurfacePuncture p => e w.1) ⟨e.symm z, hzne⟩ :=
        ContinuousAt.comp (g := e) (f := Subtype.val) (e.continuousAt (e.map_target hzt)) continuous_subtype_val.continuousAt
      have hev1 : ∀ᶠ w : openSurfacePuncture p in 𝓝 ⟨e.symm z, hzne⟩, g (e w.1) - h (e w.1) ≤ g z - h z :=
        hcont_e.eventually (by change {t | g t - h t ≤ g z - h z} ∈ 𝓝 (e (e.symm z)); rw [e.right_inv hzt]; exact hmax)
      have hev2 : ∀ᶠ w : openSurfacePuncture p in 𝓝 ⟨e.symm z, hzne⟩, w.1 ∈ e.source :=
        (e.open_source.preimage continuous_subtype_val).mem_nhds (e.map_target hzt)
      filter_upwards [hev1, hev2] with w hw1 hws
      have h1 : g (e w.1) - h (e w.1) = u w - hM w := by
        dsimp only [g, hM]; rw [e.left_inv hws, openSetExtension_val]; ring
      have h2 : g z - h z = u ⟨e.symm z, hzne⟩ - hM ⟨e.symm z, hzne⟩ := by
        dsimp only [g, hM]; rw [e.right_inv hzt, openSetExtension_val (openSurfacePuncture p) u ⟨e.symm z, hzne⟩]; ring
      linarith
    have hconst := (hu_sub ⟨e.symm z, hzne⟩).2 hM hhM_germ hmax_M
    have hcont_s : ContinuousAt (fun w : ℂ => e.symm w) z := e.symm.continuousAt hzt
    have hev_p : ∀ᶠ w : ℂ in 𝓝 z, e.symm w ≠ p := hcont_s.eventually (isOpen_ne.mem_nhds hzne)
    have hev_M : ∀ᶠ w : ℂ in 𝓝 z, ∀ (hw : e.symm w ≠ p),
        u ⟨e.symm w, hw⟩ - hM ⟨e.symm w, hw⟩ = u ⟨e.symm z, hzne⟩ - hM ⟨e.symm z, hzne⟩ := by
      have h1 := (eventually_open_subtype_val (openSurfacePuncture p) ⟨e.symm z, hzne⟩
        (fun y => ∀ (hy : y ≠ p), u ⟨y, hy⟩ - hM ⟨y, hy⟩ = u ⟨e.symm z, hzne⟩ - hM ⟨e.symm z, hzne⟩)).mpr
        (hconst.mono fun y hy _ => hy)
      exact hcont_s.eventually h1
    filter_upwards [hev_p, hev_M, e.open_target.mem_nhds hzt] with w hwp hweq hwt
    have heq := hweq hwp
    dsimp only [g, hM] at heq ⊢
    rw [e.right_inv hwt, e.right_inv hzt] at heq
    rw [openSetExtension_val _ _ ⟨e.symm w, hwp⟩, openSetExtension_val _ _ ⟨e.symm z, hzne⟩]
    linarith
  have hg_pole : ∀ᶠ z in 𝓝[≠] a, g z ≤ C := by
    filter_upwards [hu_pole] with z hz; dsimp only [g]; linarith
  obtain ⟨W_p, hWp_nhds, hWp_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hg_pole
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hWp_nhds
  let K_ann : Set ℂ := closedBall a r \ ball a ε
  have hKann_comp : IsCompact K_ann := (isCompact_closedBall a r).diff isOpen_ball
  have hKann_sub : K_ann ⊆ closedBall a r \ {a} := fun z hz =>
    ⟨hz.1, fun hza => hz.2 (hza ▸ mem_ball_self hε)⟩
  obtain ⟨C_ann, hCann⟩ := (hKann_comp.image_of_continuousOn (hg_cont.mono hKann_sub)).bddAbove
  have hg_bdd : ∀ z ∈ closedBall a r \ {a}, g z ≤ max C C_ann := by
    intro z hz
    by_cases hzb : z ∈ ball a ε
    · exact (hWp_sub ⟨hε_sub hzb, hz.2⟩).trans (le_max_left _ _)
    · exact (hCann ⟨z, ⟨hz.1, hzb⟩, rfl⟩).trans (le_max_right _ _)
  have hg_edge : ∀ z ∈ sphere a r, g z ≤ B + Real.log r := by
    intro z hz
    have hnorm : ‖z - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp only [g]; rw [hnorm]; linarith [hu_edge z hz]
  intro z hz
  have hle := punctured_disk_subharmonic_max hr hg_cont hg_sub hg_bdd hg_edge z hz
  dsimp only [g] at hle
  have hnorm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  rw [Real.log_div hr.ne' hnorm_pos.ne']
  linarith

/-- The Perron harmonic measure class on `M \ D̄_r(p)`: subharmonic functions `v ≤ 1` on `M \ D̄_r(p)`
that are `≤ 0` outside some compact subset `K ⊆ M`. -/
def HarmonicMeasureClass {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target) :
    Set ((⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
      (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩ : TopologicalSpace.Opens M) → ℝ) :=
  { v | (∀ x, SurfaceSubharmonicAt v x) ∧ (∀ x, v x ≤ 1) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ x, x.1 ∉ K → v x ≤ 0) }

private theorem harmonicMeasureClass_nonempty
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target) :
    (HarmonicMeasureClass p hr hsub).Nonempty :=
  ⟨fun _ => 0, fun x => (surface_harmonic_const 0 x).subharmonicAt, fun _ => zero_le_one,
   ⟨∅, isCompact_empty, fun _ _ => le_refl 0⟩⟩

/-- The Perron harmonic measure `h_meas` on `M \ D̄_r(p)` is harmonic and takes values in `[0, 1]`. -/
theorem harmonicMeasure_harmonic_and_bounds
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target) :
    let Ω : TopologicalSpace.Opens M :=
      ⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
       (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩
    let h_meas : Ω → ℝ := fun x => ⨆ v : HarmonicMeasureClass p hr hsub, v.1 x
    (∀ x, SurfaceHarmonicGerm h_meas x) ∧ (∀ x, 0 ≤ h_meas x ∧ h_meas x ≤ 1) := by
  let Ω : TopologicalSpace.Opens M :=
    ⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
     (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩
  obtain ⟨_, _, hΩ_conn, hΩ_nc⟩ := compl_closed_chart_ball_connected p hr hsub
  have _ : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ_conn
  have _ : NoncompactSpace Ω := hΩ_nc
  let ℋ := HarmonicMeasureClass p hr hsub
  have hzero : (fun _ : Ω => (0 : ℝ)) ∈ ℋ :=
    ⟨fun x => (surface_harmonic_const 0 x).subharmonicAt, fun _ => zero_le_one,
     ⟨∅, isCompact_empty, fun _ _ => le_refl 0⟩⟩
  have hne : ℋ.Nonempty := ⟨_, hzero⟩
  have _ : Nonempty ℋ := hne.to_subtype
  have hbdd : ∀ x : Ω, BddAbove (Set.range fun v : ℋ => v.1 x) := fun x =>
    ⟨1, by rintro _ ⟨v, rfl⟩; exact v.2.2.1 x⟩
  have hdir : ∀ u ∈ ℋ, ∀ v ∈ ℋ, ∃ w ∈ ℋ, u ≤ w ∧ v ≤ w := by
    intro u ⟨hu1, hu2, Ku, hKu, hKu_out⟩ v ⟨hv1, hv2, Kv, hKv, hKv_out⟩
    refine ⟨fun x => max (u x) (v x), ⟨fun x => surface_subharmonic_max (hu1 x) (hv1 x),
      fun x => max_le (hu2 x) (hv2 x), ⟨Ku ∪ Kv, hKu.union hKv, fun x hx =>
        max_le (hKu_out x (fun h => hx (Or.inl h))) (hKv_out x (fun h => hx (Or.inr h)))⟩⟩,
      fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩
  have hrepl : ∀ u ∈ ℋ, ∀ (e : OpenPartialHomeomorph Ω ℂ), e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω Ω →
      ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ e.target →
      ∃ v ∈ ℋ, u ≤ v ∧ HarmonicOnNhd (v ∘ e.symm) (ball c ρ) := by
    intro u ⟨hu1, hu2, Ku, hKu, hKu_out⟩ e he c ρ hρ hdom
    obtain ⟨v, hv1, huv, hveq, hvharm⟩ := harmonic_replacement_on_chart_disk he hρ hdom hu1
    have hv_le1 : ∀ x : Ω, v x ≤ 1 := fun x => by
      by_cases hx : x ∈ e.symm '' ball c ρ
      · obtain ⟨z, hz, rfl⟩ := hx
        have hvc : ContinuousOn (v ∘ e.symm) (closedBall c ρ) :=
          (continuous_iff_continuousAt.mpr fun y => (hv1 y).1).continuousOn.comp
            (e.continuousOn_symm.mono hdom) (mapsTo_image _ _)
        have hedge : ∀ t ∈ sphere c ρ, (v ∘ e.symm) t ≤ 1 := fun t ht => by
          have hnot_b : e.symm t ∉ e.symm '' ball c ρ := by
            rintro ⟨z', hz', heq2⟩
            have hzz' : t = z' := by
              rw [← e.right_inv (hdom (sphere_subset_closedBall ht)), ← heq2,
                  e.right_inv (hdom (ball_subset_closedBall hz'))]
            rw [← hzz', mem_ball] at hz'
            rw [mem_sphere] at ht
            linarith
          change v (e.symm t) ≤ 1
          rw [hveq hnot_b]
          exact hu2 (e.symm t)
        exact harmonic_closedBall_le_of_sphere_le hρ hvc hvharm hedge z (ball_subset_closedBall hz)
      · rw [hveq hx]; exact hu2 x
    let K_ball : Set M := Subtype.val '' (e.symm '' closedBall c ρ)
    have hKball_comp : IsCompact K_ball :=
      ((isCompact_closedBall c ρ).image_of_continuousOn (e.continuousOn_symm.mono hdom)).image continuous_subtype_val
    refine ⟨v, ⟨hv1, hv_le1, ⟨Ku ∪ K_ball, hKu.union hKball_comp, fun x hx => ?_⟩⟩, huv, hvharm⟩
    have hx_not_b : x ∉ e.symm '' ball c ρ := fun hxb =>
      hx (Or.inr ⟨x, image_mono ball_subset_closedBall hxb, rfl⟩)
    rw [hveq hx_not_b]
    exact hKu_out x (fun h => hx (Or.inl h))
  have hharm : ∀ x : Ω, SurfaceHarmonicGerm (fun y : Ω => ⨆ v : ℋ, v.1 y) x := fun x₀ => by
    let e := chartAt ℂ x₀
    have hxs : x₀ ∈ e.source := mem_chart_source ℂ x₀
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source hxs)
    let ρ : ℝ := R / 2
    have hρ : 0 < ρ := by positivity
    have hdom : closedBall (e x₀) ρ ⊆ e.target :=
      (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hRsub
    have hbd : ∀ f ∈ ℋ, ∀ z ∈ ball (e x₀) ρ, f (e.symm z) ≤ (1 : ℝ) := fun f hf z _ => hf.2.1 _
    have hlift : ∀ f ∈ ℋ, ∃ g ∈ ℋ, f ≤ g ∧ HarmonicOnNhd (g ∘ e.symm) (ball (e x₀) ρ) := fun f hf =>
      hrepl f hf e (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) (e x₀) ρ hρ hdom
    have hharm_ball : HarmonicOnNhd ((fun y : Ω => ⨆ v : ℋ, v.1 y) ∘ e.symm) (ball (e x₀) ρ) :=
      directed_harmonic_perron_envelope hne hdir e.symm hbd hlift
    exact (surface_harmonic_germ_in_chart (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) hxs).mpr
      (hharm_ball (e x₀) (mem_ball_self hρ))
  refine ⟨hharm, fun x => ⟨?_, ?_⟩⟩
  · exact le_ciSup_of_le (hbdd x) ⟨_, hzero⟩ (le_refl 0)
  · exact ciSup_le fun v => v.2.2.1 x

/-- Key capacity link: if on `M \ D̄_r(p)` the Perron harmonic measure is strictly less than `1`
at even a single point, then `M` is hyperbolic (`HasPerronGreenFunction M p`). -/
theorem hasPerronGreenFunction_of_harmonicMeasure_lt_one
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target)
    (hlt : ∃ x : (⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
        (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩ : TopologicalSpace.Opens M),
      (⨆ v : HarmonicMeasureClass p hr hsub, v.1 x) < 1) :
    HasPerronGreenFunction M p := by
  let e := chartAt ℂ p
  let D : Set M := e.symm '' closedBall (e p) r
  obtain ⟨hD_closed, hD_comp, hΩ_conn, hΩ_nc⟩ := compl_closed_chart_ball_connected p hr hsub
  let Ω : TopologicalSpace.Opens M := ⟨Dᶜ, hD_closed.isOpen_compl⟩
  have _ : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ_conn
  have _ : NoncompactSpace Ω := hΩ_nc
  let h_meas : Ω → ℝ := fun x => ⨆ v : HarmonicMeasureClass p hr hsub, v.1 x
  obtain ⟨hω_harm, hω_bd⟩ := harmonicMeasure_harmonic_and_bounds p hr hsub
  obtain ⟨x_lt, hx_lt⟩ := hlt
  have hω_lt1 : ∀ x : Ω, h_meas x < 1 := fun x => by
    have h1 : ∀ y : Ω, SurfaceHarmonicGerm (fun z => h_meas z - 1) y := fun y => by
      obtain ⟨F, hF, hFeq⟩ := hω_harm y
      exact ⟨fun z => F z - 1, hF.sub contMDiffAt_const, hFeq.mono fun z hz => by dsimp only [h_meas]; dsimp only at hz; rw [hz]; simp⟩
    have hlt' := harmonic_negative_of_one_negative h1 (fun y => sub_nonpos.mpr (hω_bd y).2) ⟨x_lt, by linarith⟩ x
    linarith
  let r₂ : ℝ := 3 * r / 2
  have hr₂_gt : r < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt : r₂ < 2 * r := by dsimp only [r₂]; linarith
  have hsub2 : closedBall (e p) r₂ ⊆ e.target := (closedBall_subset_closedBall hr₂_lt.le).trans hsub
  have hsub1 : closedBall (e p) r ⊆ e.target := (closedBall_subset_closedBall (by linarith)).trans hsub
  have hS₂_sub_Ω : ∀ z ∈ sphere (e p) r₂, e.symm z ∈ (Ω : Set M) := by
    intro z hz ⟨z', hz'c, heq⟩
    have hzz' : z = z' := by rw [← e.right_inv (hsub2 (sphere_subset_closedBall hz)), ← heq, e.right_inv (hsub1 hz'c)]
    rw [← hzz', mem_closedBall] at hz'c
    rw [mem_sphere] at hz
    linarith
  let S₂_Ω : Set Ω := (fun z : sphere (e p) r₂ => ⟨e.symm z.1, hS₂_sub_Ω z.1 z.2⟩) '' univ
  have hS₂_comp : IsCompact S₂_Ω := by
    have hcont : Continuous (fun z : sphere (e p) r₂ => (⟨e.symm z.1, hS₂_sub_Ω z.1 z.2⟩ : Ω)) :=
      ((e.continuousOn_symm.mono (sphere_subset_closedBall.trans hsub2)).comp_continuous continuous_subtype_val
        (fun z => z.2)).subtype_mk _
    have _ : CompactSpace (sphere (e p) r₂) := isCompact_iff_compactSpace.mp (isCompact_sphere (e p) r₂)
    exact isCompact_univ.image hcont
  have hω_cont : Continuous h_meas := continuous_iff_continuousAt.mpr fun x => (hω_harm x).subharmonicAt.1
  have hS₂_ne : S₂_Ω.Nonempty := by
    let z₀ : ℂ := e p + (r₂ : ℂ)
    have hz₀ : z₀ ∈ sphere (e p) r₂ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨⟨e.symm z₀, hS₂_sub_Ω z₀ hz₀⟩, ⟨z₀, hz₀⟩, trivial, rfl⟩
  obtain ⟨xm, _, hxm_max⟩ := hS₂_comp.exists_isMaxOn hS₂_ne hω_cont.continuousOn
  let m : ℝ := h_meas xm
  have hm_lt1 : m < 1 := hω_lt1 xm
  have h1m_pos : 0 < 1 - m := by linarith
  let M_unif : ℝ := Real.log (r₂ / r) / (1 - m)
  have hlog_pos : 0 < Real.log (r₂ / r) := Real.log_pos ((one_lt_div hr).mpr hr₂_gt)
  have hMunif_pos : 0 < M_unif := div_pos hlog_pos h1m_pos
  have hu_bound : ∀ u ∈ PerronGreenClass M p,
      (∀ x : Ω, openSetExtension (openSurfacePuncture p) u x.1 ≤ M_unif) ∧
      (∀ z ∈ closedBall (e p) r \ {e p},
        openSetExtension (openSurfacePuncture p) u (e.symm z) ≤ M_unif + Real.log (r / ‖z - e p‖)) := by
    intro u hu
    obtain ⟨hu_sub, ⟨K_u, hKu_comp, hKu_out⟩, ⟨Cu, hCu⟩⟩ := hu
    have hsp1_ne_p : ∀ z ∈ sphere (e p) r, e.symm z ≠ p := fun z hz heq => by
      have h1 : z = e p := by rw [← e.right_inv (hsub1 (sphere_subset_closedBall hz)), heq]
      rw [h1, mem_sphere, dist_self] at hz; linarith
    have hu_cont_sp1 : ContinuousOn (fun z => openSetExtension (openSurfacePuncture p) u (e.symm z)) (sphere (e p) r) := by
      intro z hz
      have hzne := hsp1_ne_p z hz
      have h1 : ContinuousAt (openSetExtension (openSurfacePuncture p) u) (e.symm z) := by
        rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
        intro s hs; rw [openSetExtension_val _ _ ⟨e.symm z, hzne⟩] at hs
        exact (eventually_open_subtype_val (openSurfacePuncture p) ⟨e.symm z, hzne⟩ _).mpr
          (((hu_sub ⟨e.symm z, hzne⟩).1.eventually hs).mono fun w hw => by rwa [openSetExtension_val])
      exact (h1.comp (e.symm.continuousAt (hsub1 (sphere_subset_closedBall hz)))).continuousWithinAt
    have hsp1_ne : (sphere (e p) r).Nonempty := by
      refine ⟨e p + (r : ℂ), ?_⟩
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    obtain ⟨z₁, hz₁_sp, hz₁_max⟩ := (isCompact_sphere (e p) r).exists_isMaxOn hsp1_ne hu_cont_sp1
    let M₁ : ℝ := openSetExtension (openSurfacePuncture p) u (e.symm z₁)
    let M₁' : ℝ := max M₁ 0
    have hp_in_D : p ∈ D := ⟨e p, mem_closedBall_self hr.le, e.left_inv (mem_chart_source ℂ p)⟩
    have hu_Ω_sub : ∀ x : Ω, SurfaceSubharmonicAt (fun y : Ω => openSetExtension (openSurfacePuncture p) u y.1) x := fun x => by
      have hxp : x.1 ≠ p := fun heq => x.2 (heq ▸ hp_in_D)
      have hs := hu_sub ⟨x.1, hxp⟩
      refine ⟨?_, fun h hh hmax => ?_⟩
      · rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
        intro s hs_nhds; rw [openSetExtension_val _ _ ⟨x.1, hxp⟩] at hs_nhds
        have h2 := (eventually_open_subtype_val (openSurfacePuncture p) ⟨x.1, hxp⟩
          (fun y => openSetExtension (openSurfacePuncture p) u y ∈ s)).mpr
          ((hs.1.eventually hs_nhds).mono fun w hw => by rwa [openSetExtension_val])
        exact (eventually_open_subtype_val Ω x _).mp h2
      · have hh_p : SurfaceHarmonicGerm (fun y : openSurfacePuncture p => openSetExtension Ω h y.1) ⟨x.1, hxp⟩ := by
          obtain ⟨F, hF, hFeq⟩ := hh
          have hF_M : SurfaceHarmonicGerm (openSetExtension Ω h) x.1 :=
            (surface_harmonic_germ_open_subtype Ω x _).mpr (by simpa only [openSetExtension_val] using ⟨F, hF, hFeq⟩)
          exact (surface_harmonic_germ_open_subtype (openSurfacePuncture p) ⟨x.1, hxp⟩ _).mp hF_M
        have hmax_p : IsLocalMax (fun y : openSurfacePuncture p => u y - openSetExtension Ω h y.1) ⟨x.1, hxp⟩ := by
          have h1 := (eventually_open_subtype_val Ω x
            (fun y => ∀ (hy : y ∈ (Ω : Set M)), openSetExtension (openSurfacePuncture p) u y - h ⟨y, hy⟩ ≤
              openSetExtension (openSurfacePuncture p) u x.1 - h x)).mpr (hmax.mono fun y hy _ => hy)
          have h2 := (eventually_open_subtype_val (openSurfacePuncture p) ⟨x.1, hxp⟩ _).mp
            (h1.and (Ω.isOpen.mem_nhds x.2))
          exact h2.mono fun y ⟨hy1, hyΩ⟩ => by
            have h3 := hy1 hyΩ
            rw [openSetExtension_val (openSurfacePuncture p) u y,
                openSetExtension_val (openSurfacePuncture p) u ⟨x.1, hxp⟩] at h3
            show u y - openSetExtension Ω h y.1 ≤ u ⟨x.1, hxp⟩ - openSetExtension Ω h x.1
            rwa [openSetExtension_val Ω h ⟨y.1, hyΩ⟩, openSetExtension_val Ω h x]
        have hconst := hs.2 _ hh_p hmax_p
        have h3 := (eventually_open_subtype_val (openSurfacePuncture p) ⟨x.1, hxp⟩
          (fun y => ∀ (hy : y ≠ p), u ⟨y, hy⟩ - openSetExtension Ω h y = u ⟨x.1, hxp⟩ - openSetExtension Ω h x.1)).mpr
          (hconst.mono fun y hy _ => hy)
        exact ((eventually_open_subtype_val Ω x _).mp h3).mono fun y hy => by
          have hyp : y.1 ≠ p := fun heq => y.2 (heq ▸ hp_in_D)
          have h4 := hy hyp
          show openSetExtension (openSurfacePuncture p) u y.1 - h y = openSetExtension (openSurfacePuncture p) u x.1 - h x
          rw [openSetExtension_val (openSurfacePuncture p) u ⟨y.1, hyp⟩,
              openSetExtension_val (openSurfacePuncture p) u ⟨x.1, hxp⟩]
          rwa [openSetExtension_val Ω h y, openSetExtension_val Ω h x] at h4
    have hu_le_M₁'_Ω : ∀ x : Ω, openSetExtension (openSurfacePuncture p) u x.1 ≤ M₁' := by
      let v_Ω : Ω → ℝ := fun x => openSetExtension (openSurfacePuncture p) u x.1 - M₁'
      have hv_sub : ∀ x : Ω, SurfaceSubharmonicAt v_Ω x := fun x =>
        surface_subharmonic_sub_harmonic (hu_Ω_sub x) (surface_harmonic_const M₁' x)
      have hle0 := subharmonic_nonpos_on_compl_disk p hr hsub hv_sub hKu_comp
        (fun x hxK => by
          have hxp : x.1 ≠ p := fun heq => x.2 (by rw [heq]; exact hp_in_D)
          dsimp only [v_Ω]; rw [openSetExtension_val (openSurfacePuncture p) u ⟨x.1, hxp⟩]
          linarith [hKu_out ⟨x.1, hxp⟩ hxK, le_max_right M₁ 0])
        (fun q hq ε hε => by
          obtain ⟨z, hz_sp, rfl⟩ := hq
          have hzne := hsp1_ne_p z hz_sp
          have hcont : ContinuousAt (openSetExtension (openSurfacePuncture p) u) (e.symm z) := by
            rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
            intro s hs; rw [openSetExtension_val _ _ ⟨e.symm z, hzne⟩] at hs
            exact (eventually_open_subtype_val (openSurfacePuncture p) ⟨e.symm z, hzne⟩ _).mpr
              (((hu_sub ⟨e.symm z, hzne⟩).1.eventually hs).mono fun w hw => by rwa [openSetExtension_val])
          have hle_z : openSetExtension (openSurfacePuncture p) u (e.symm z) ≤ M₁' :=
            (hz₁_max hz_sp).trans (le_max_left _ _)
          filter_upwards [hcont.eventually (Iio_mem_nhds (by linarith : openSetExtension (openSurfacePuncture p) u (e.symm z) < M₁' + ε))] with y hy _
          dsimp only [v_Ω]; linarith)
      intro x; linarith [hle0 x]
    have hM₁'_le : M₁' ≤ M_unif := by
      by_cases hM₁_pos : 0 < M₁'
      · let v_scaled : Ω → ℝ := fun x => M₁'⁻¹ * openSetExtension (openSurfacePuncture p) u x.1
        have hv_mem : v_scaled ∈ HarmonicMeasureClass p hr hsub := by
          refine ⟨fun x => surface_subharmonic_const_mul (inv_nonneg.mpr hM₁_pos.le) (hu_Ω_sub x),
            fun x => ?_, ⟨K_u, hKu_comp, fun x hxK => ?_⟩⟩
          · dsimp only [v_scaled]
            calc M₁'⁻¹ * openSetExtension (openSurfacePuncture p) u x.1
                ≤ M₁'⁻¹ * M₁' := mul_le_mul_of_nonneg_left (hu_le_M₁'_Ω x) (inv_nonneg.mpr hM₁_pos.le)
              _ = 1 := inv_mul_cancel₀ hM₁_pos.ne'
          · have hxp : x.1 ≠ p := fun heq => x.2 (by rw [heq]; exact hp_in_D)
            dsimp only [v_scaled]; rw [openSetExtension_val (openSurfacePuncture p) u ⟨x.1, hxp⟩]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hM₁_pos.le) (hKu_out ⟨x.1, hxp⟩ hxK)
        have hu_sp2 : ∀ z ∈ sphere (e p) r₂,
            openSetExtension (openSurfacePuncture p) u (e.symm z) ≤ m * M₁' := by
          intro z hz
          have hbdd_z : BddAbove (Set.range fun v : HarmonicMeasureClass p hr hsub => v.1 ⟨e.symm z, hS₂_sub_Ω z hz⟩) :=
            ⟨1, by rintro _ ⟨v, rfl⟩; exact v.2.2.1 _⟩
          have hv_le_ω : v_scaled ⟨e.symm z, hS₂_sub_Ω z hz⟩ ≤ h_meas ⟨e.symm z, hS₂_sub_Ω z hz⟩ :=
            le_ciSup_of_le hbdd_z ⟨v_scaled, hv_mem⟩ (le_refl _)
          have hω_le_m : h_meas ⟨e.symm z, hS₂_sub_Ω z hz⟩ ≤ m :=
            hxm_max ⟨⟨z, hz⟩, trivial, rfl⟩
          have h1 : M₁'⁻¹ * openSetExtension (openSurfacePuncture p) u (e.symm z) ≤ m :=
            hv_le_ω.trans hω_le_m
          have h2 := mul_le_mul_of_nonneg_left h1 hM₁_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hM₁_pos.ne', one_mul] at h2
          linarith
        have hz₁_in : z₁ ∈ closedBall (e p) r₂ \ {e p} := by
          refine ⟨closedBall_subset_closedBall hr₂_gt.le (sphere_subset_closedBall hz₁_sp), fun heq => ?_⟩
          rw [heq, mem_sphere, dist_self] at hz₁_sp; linarith
        have hgrowth := punctured_disk_log_growth_bound (by positivity : 0 < r₂) hsub2 hu_sub hCu hu_sp2 z₁ hz₁_in
        have hz₁_norm : ‖z₁ - e p‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz₁_sp
        rw [hz₁_norm] at hgrowth
        have hM₁_eq : M₁' = M₁ := max_eq_left (by
          by_contra hlt0; push Not at hlt0
          have : M₁' = 0 := max_eq_right hlt0.le
          linarith)
        change M₁ ≤ m * M₁' + Real.log (r₂ / r) at hgrowth
        rw [← hM₁_eq] at hgrowth
        rw [le_div_iff₀ h1m_pos]
        linarith
      · push Not at hM₁_pos
        exact hM₁_pos.trans hMunif_pos.le
    refine ⟨fun x => (hu_le_M₁'_Ω x).trans hM₁'_le, fun z hz => ?_⟩
    exact punctured_disk_log_growth_bound hr hsub1 hu_sub hCu
      (fun w hw => (hz₁_max hw).trans ((le_max_left M₁ 0).trans hM₁'_le)) z hz
  intro x
  by_cases hxΩ : x.1 ∈ (Ω : Set M)
  · refine ⟨M_unif, ?_⟩
    rintro _ ⟨⟨u, hu⟩, _, rfl⟩
    have h1 := (hu_bound u hu).1 ⟨x.1, hxΩ⟩
    rwa [openSetExtension_val] at h1
  · have hxD : x.1 ∈ D := by by_contra h; exact hxΩ h
    obtain ⟨z, hzc, hzx⟩ := hxD
    have hza : z ≠ e p := fun heq => x.2 (Set.mem_singleton_iff.mpr (by rw [← hzx, heq, e.left_inv (mem_chart_source ℂ p)]))
    refine ⟨M_unif + Real.log (r / ‖z - e p‖), ?_⟩
    rintro _ ⟨⟨u, hu⟩, _, rfl⟩
    have h1 := (hu_bound u hu).2 z ⟨hzc, hza⟩
    rw [hzx, openSetExtension_val (openSurfacePuncture p) u x] at h1
    exact h1

/-- On any parabolic Riemann surface `M`, the Perron harmonic measure on `M \ D̄_r(p)` is identically `1`. -/
theorem parabolic_harmonic_measure_eq_one
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (hpar : IsParabolicSurface M p) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target) :
    ∀ x : (⟨((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r)ᶜ,
        (compl_closed_chart_ball_connected p hr hsub).1.isOpen_compl⟩ : TopologicalSpace.Opens M),
      (⨆ v : HarmonicMeasureClass p hr hsub, v.1 x) = 1 := by
  intro x
  have hle1 : (⨆ v : HarmonicMeasureClass p hr hsub, v.1 x) ≤ 1 :=
    (harmonicMeasure_harmonic_and_bounds p hr hsub).2 x |>.2
  by_contra hne
  have hlt : (⨆ v : HarmonicMeasureClass p hr hsub, v.1 x) < 1 := lt_of_le_of_ne hle1 hne
  have hhyp : HasPerronGreenFunction M p := hasPerronGreenFunction_of_harmonicMeasure_lt_one p hr hsub ⟨x, hlt⟩
  obtain ⟨w⟩ : Nonempty (openSurfacePuncture p) := by
    have hne_p : ({p}ᶜ : Set M).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      have hcomp : IsCompact (univ : Set M) := by rw [← hempty]; exact isCompact_singleton
      exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcomp)
    exact ⟨⟨hne_p.some, hne_p.some_mem⟩⟩
  obtain ⟨B, hB⟩ := hhyp w
  obtain ⟨u, hu, hgt⟩ := hpar w B
  linarith [hB ⟨⟨u, hu⟩, mem_univ _, rfl⟩]

/-- **Parabolic Liouville Theorem**: On any connected, noncompact, Hausdorff parabolic Riemann
surface `M`, every globally subharmonic function bounded above is constant. -/
theorem parabolic_subharmonic_bounded_above_const
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (hpar : IsParabolicSurface M p)
    {w : M → ℝ} (hw_sub : ∀ x, SurfaceSubharmonicAt w x)
    {M_w : ℝ} (hw_bdd : ∀ x, w x ≤ M_w) :
    ∀ x y : M, w x = w y := by
  have hle_all : ∀ q x : M, w x ≤ w q := by
    intro q x
    by_cases hxq : x = q
    · rw [hxq]
    · have hpar_q : IsParabolicSurface M q := parabolic_point_indep hpar q
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let A : ℝ := max (M_w - w q) 1
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let e := chartAt ℂ q
      have hqs : q ∈ e.source := mem_chart_source ℂ q
      have hcont_w : ContinuousAt w q := (hw_sub q).1
      have hback : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
        simpa only [e.left_inv hqs] using (e.symm.continuousAt (e.map_source hqs)).tendsto
      have hnear : ∀ᶠ z in 𝓝 (e q),
          z ∈ e.target ∧ w (e.symm z) < w q + ε / 2 ∧ e.symm z ≠ x := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hqs),
          hback.eventually (hcont_w.eventually (Iio_mem_nhds (by linarith : w q < w q + ε / 2))),
          hback.eventually (isOpen_ne.mem_nhds (Ne.symm hxq))] with z h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hnear
      let r : ℝ := r₀ / 3
      have hr : 0 < r := by positivity
      have h2r_sub : closedBall (e q) (2 * r) ⊆ ball (e q) r₀ :=
        closedBall_subset_ball (by dsimp only [r]; linarith)
      have hsub_t : closedBall (e q) (2 * r) ⊆ e.target := fun z hz => (hball₀ (h2r_sub hz)).1
      let D : Set M := e.symm '' closedBall (e q) r
      obtain ⟨hD_closed, _, hΩ_conn, hΩ_nc⟩ := compl_closed_chart_ball_connected q hr hsub_t
      let Ω : TopologicalSpace.Opens M := ⟨Dᶜ, hD_closed.isOpen_compl⟩
      have _ : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ_conn
      have _ : NoncompactSpace Ω := hΩ_nc
      have hxΩ : x ∈ (Ω : Set M) := by
        rintro ⟨z, hzc, hzx⟩
        exact (hball₀ (h2r_sub (closedBall_subset_closedBall (by linarith) hzc))).2.2 hzx
      have hω_eq1 : (⨆ v : HarmonicMeasureClass q hr hsub_t, v.1 ⟨x, hxΩ⟩) = 1 :=
        parabolic_harmonic_measure_eq_one hpar_q hr hsub_t ⟨x, hxΩ⟩
      have hδ_pos : 0 < ε / (2 * A) := by positivity
      have _ : Nonempty (HarmonicMeasureClass q hr hsub_t) := (harmonicMeasureClass_nonempty q hr hsub_t).to_subtype
      have hex_v : ∃ v : HarmonicMeasureClass q hr hsub_t, 1 - ε / (2 * A) < v.1 ⟨x, hxΩ⟩ := by
        by_contra hall; push Not at hall
        have hle : (⨆ v : HarmonicMeasureClass q hr hsub_t, v.1 ⟨x, hxΩ⟩) ≤ 1 - ε / (2 * A) :=
          ciSup_le hall
        linarith
      obtain ⟨⟨v, hv_sub, hv_le1, K_v, hKv_comp, hKv_out⟩, hv_gt⟩ := hex_v
      let Φ : Ω → ℝ := fun y => (w y.1 - (w q + ε / 2)) + (A * v y - A)
      have hw_Ω_sub : ∀ y : Ω, SurfaceSubharmonicAt (fun z : Ω => w z.1) y := fun y => by
        have hs := hw_sub y.1
        refine ⟨hs.1.comp continuous_subtype_val.continuousAt, fun h hh hmax => ?_⟩
        obtain ⟨F, hF, hFeq⟩ := hh
        have hh_M : SurfaceHarmonicGerm (openSetExtension Ω h) y.1 :=
          (surface_harmonic_germ_open_subtype Ω y _).mpr (by simpa only [openSetExtension_val] using ⟨F, hF, hFeq⟩)
        have hmax_M : IsLocalMax (fun z : M => w z - openSetExtension Ω h z) y.1 :=
          (eventually_open_subtype_val Ω y _).mpr (hmax.mono fun z hz => by
            simpa only [openSetExtension_val Ω h z, openSetExtension_val Ω h y] using hz)
        exact ((eventually_open_subtype_val Ω y _).mp (hs.2 _ hh_M hmax_M)).mono fun z hz => by
          simpa only [openSetExtension_val Ω h z, openSetExtension_val Ω h y] using hz
      have hΦ_sub : ∀ y : Ω, SurfaceSubharmonicAt Φ y := by
        have h1 : ∀ y : Ω, SurfaceSubharmonicAt (fun z : Ω => w z.1 - (w q + ε / 2)) y := fun y =>
          surface_subharmonic_sub_harmonic (hw_Ω_sub y) (surface_harmonic_const _ y)
        have h2 : ∀ y : Ω, SurfaceSubharmonicAt (fun z : Ω => A * v z - A) y := fun y =>
          surface_subharmonic_sub_harmonic (surface_subharmonic_const_mul hA_pos.le (hv_sub y))
            (surface_harmonic_const _ y)
        exact surface_subharmonic_add_global h1 h2
      have hΦ_le0 : ∀ y : Ω, Φ y ≤ 0 :=
        subharmonic_nonpos_on_compl_disk q hr hsub_t hΦ_sub hKv_comp
          (fun y hyK => by
            dsimp only [Φ]
            have h1 : w y.1 ≤ w q + A := by linarith [hw_bdd y.1, le_max_left (M_w - w q) 1]
            have h2 : A * v y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le (hKv_out y hyK)
            linarith)
          (fun y_bd hy_bd _ _ => by
            obtain ⟨z, hz_sp, rfl⟩ := hy_bd
            have hw_lt : w (e.symm z) < w q + ε / 2 :=
              (hball₀ (h2r_sub (closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hz_sp)))).2.1
            filter_upwards [(hw_sub (e.symm z)).1.eventually (Iio_mem_nhds hw_lt)] with y hy hyΩ
            dsimp only [Φ]
            have hv1 : A * v ⟨y, hyΩ⟩ - A ≤ 0 := by nlinarith [hv_le1 ⟨y, hyΩ⟩]
            linarith)
      have hΦ_x : Φ ⟨x, hxΩ⟩ ≤ 0 := hΦ_le0 ⟨x, hxΩ⟩
      dsimp only [Φ] at hΦ_x
      have hmul : A * (1 - ε / (2 * A)) < A * v ⟨x, hxΩ⟩ := mul_lt_mul_of_pos_left hv_gt hA_pos
      have hring : A * (1 - ε / (2 * A)) = A - ε / 2 := by field_simp [hA_pos.ne']
      linarith
  intro x y
  exact le_antisymm (hle_all y x) (hle_all x y)

/-- **Parabolic Superharmonic Liouville Theorem**: On any connected, noncompact, Hausdorff
parabolic Riemann surface `M`, every globally superharmonic function bounded below is constant. -/
theorem parabolic_superharmonic_bounded_below_const
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (hpar : IsParabolicSurface M p)
    {u : M → ℝ} (hu_sup : ∀ x, SurfaceSubharmonicAt (fun y => -u y) x)
    {m : ℝ} (hu_bdd : ∀ x, m ≤ u x) :
    ∀ x y : M, u x = u y := by
  have hconst := parabolic_subharmonic_bounded_above_const hpar hu_sup (M_w := -m) (fun x => neg_le_neg (hu_bdd x))
  intro x y
  exact neg_inj.mp (hconst x y)

/-- Removing any small closed chart disk `D̄_r(q)` disjoint from `p` from ANY connected, noncompact,
Hausdorff Riemann surface `M` (parabolic or hyperbolic!) always yields a hyperbolic surface
(`HasPerronGreenFunction`). -/
theorem hasPerronGreenFunction_compl_closedDisk
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p q : M} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ q q) (2 * r) ⊆ (chartAt ℂ q).target)
    (hp_out : p ∉ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (2 * r)) :
    let e_q := chartAt ℂ q
    let D_q : Set M := e_q.symm '' closedBall (e_q q) r
    let hD_cl : IsClosed D_q := (compl_closed_chart_ball_connected q hr hsub).1
    let Ω : TopologicalSpace.Opens M := ⟨D_qᶜ, hD_cl.isOpen_compl⟩
    let hpΩ : p ∈ Ω := fun h => hp_out (image_mono (closedBall_subset_closedBall (by linarith)) h)
    HasPerronGreenFunction Ω ⟨p, hpΩ⟩ := by
  intro e_q D_q hD_cl Ω hpΩ
  obtain ⟨_, _, hΩ_conn, hΩ_nc⟩ := compl_closed_chart_ball_connected q hr hsub
  have _ : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ_conn
  have _ : NoncompactSpace Ω := hΩ_nc
  have hsub1 : closedBall (e_q q) r ⊆ e_q.target := (closedBall_subset_closedBall (by linarith)).trans hsub
  let e_p := chartAt ℂ p
  have hps : p ∈ e_p.source := mem_chart_source ℂ p
  let D_2r : Set M := e_q.symm '' closedBall (e_q q) (2 * r)
  have hD2r_closed : IsClosed D_2r :=
    ((isCompact_closedBall (e_q q) (2 * r)).image_of_continuousOn (e_q.continuousOn_symm.mono hsub)).isClosed
  have hopen_p : IsOpen (e_p.target ∩ e_p.symm ⁻¹' D_2rᶜ) :=
    e_p.isOpen_inter_preimage_symm hD2r_closed.isOpen_compl
  have hep_mem : e_p p ∈ e_p.target ∩ e_p.symm ⁻¹' D_2rᶜ :=
    ⟨e_p.map_source hps, by change e_p.symm (e_p p) ∉ D_2r; rw [e_p.left_inv hps]; exact hp_out⟩
  obtain ⟨s₀, hs₀_pos, hs₀_ball⟩ := Metric.isOpen_iff.mp hopen_p (e_p p) hep_mem
  let s : ℝ := s₀ / 3
  have hs_pos : 0 < s := by positivity
  have hcb_2s : closedBall (e_p p) (2 * s) ⊆ e_p.target ∩ e_p.symm ⁻¹' D_2rᶜ :=
    (closedBall_subset_ball (by dsimp only [s]; linarith)).trans hs₀_ball
  have hne_Ω : Nonempty Ω := ⟨⟨p, hpΩ⟩⟩
  have hchart_Ω : chartAt ℂ (⟨p, hpΩ⟩ : Ω) = e_p.subtypeRestr hne_Ω :=
    TopologicalSpace.Opens.chartAt_eq
  have hsub_Ω : closedBall (chartAt ℂ (⟨p, hpΩ⟩ : Ω) ⟨p, hpΩ⟩) (2 * s) ⊆ (chartAt ℂ (⟨p, hpΩ⟩ : Ω)).target := by
    rw [hchart_Ω]
    intro z hz
    have hz2 : z ∈ closedBall (e_p p) (2 * s) := hz
    have hyΩ : e_p.symm z ∈ (Ω : Set M) := fun hyDq =>
      (hcb_2s hz2).2 (image_mono (closedBall_subset_closedBall (by linarith)) hyDq)
    let y : Ω := ⟨e_p.symm z, hyΩ⟩
    have hy_src : y ∈ (e_p.subtypeRestr hne_Ω).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact e_p.map_target (hcb_2s hz2).1
    have hy_eq : (e_p.subtypeRestr hne_Ω) y = z := by
      change e_p (e_p.symm z) = z
      exact e_p.right_inv (hcb_2s hz2).1
    rw [← hy_eq]
    exact (e_p.subtypeRestr hne_Ω).map_source hy_src
  have hsymm_Ω_val : ∀ z ∈ closedBall (e_p p) (2 * s),
      ((chartAt ℂ (⟨p, hpΩ⟩ : Ω)).symm z).1 = e_p.symm z := by
    intro z hz
    have hyΩ : e_p.symm z ∈ (Ω : Set M) := fun hyDq =>
      (hcb_2s hz).2 (image_mono (closedBall_subset_closedBall (by linarith)) hyDq)
    let y : Ω := ⟨e_p.symm z, hyΩ⟩
    have hy_src : y ∈ (e_p.subtypeRestr hne_Ω).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact e_p.map_target (hcb_2s hz).1
    have hy_eq : (e_p.subtypeRestr hne_Ω) y = z := by
      change e_p (e_p.symm z) = z
      exact e_p.right_inv (hcb_2s hz).1
    have h1 : (e_p.subtypeRestr hne_Ω).symm z = y := by
      rw [← hy_eq, (e_p.subtypeRestr hne_Ω).left_inv hy_src]
    rw [hchart_Ω, h1]
  refine hasPerronGreenFunction_of_harmonicMeasure_lt_one (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ψ : Ω → ℝ := fun x =>
    if _ : x.1 ∈ e_q.symm '' ball (e_q q) (2 * r) then
      Real.log (‖e_q x.1 - e_q q‖ / r) / Real.log 2
    else 1
  have hW2r_open : IsOpen (e_q.symm '' ball (e_q q) (2 * r)) := by
    have hsub2 : ball (e_q q) (2 * r) ⊆ e_q.target := ball_subset_closedBall.trans hsub
    have heq : e_q.symm '' ball (e_q q) (2 * r) = e_q.source ∩ e_q ⁻¹' ball (e_q q) (2 * r) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨e_q.map_target (hsub2 hz), ?_⟩
        show e_q (e_q.symm z) ∈ ball (e_q q) (2 * r); rwa [e_q.right_inv (hsub2 hz)]
      · rintro ⟨hys, hzb⟩; exact ⟨e_q y, hzb, e_q.left_inv hys⟩
    rw [heq]
    exact e_q.continuousOn_toFun.isOpen_inter_preimage e_q.open_source isOpen_ball
  have hψ_bounds : ∀ x : Ω, 0 < ψ x ∧ ψ x ≤ 1 := by
    intro x; dsimp only [ψ]; split_ifs with hx
    · obtain ⟨z, hz, hzx⟩ := hx
      have hzt : z ∈ e_q.target := hsub (ball_subset_closedBall hz)
      have heqx : e_q x.1 = z := by rw [← hzx, e_q.right_inv hzt]
      rw [heqx]
      have hgt : r < ‖z - e_q q‖ := by
        by_contra hle; push Not at hle
        exact x.2 ⟨z, by rw [mem_closedBall, dist_eq_norm]; exact hle, hzx⟩
      have hlt : ‖z - e_q q‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hz
      have hdiv_pos : 0 < ‖z - e_q q‖ / r := div_pos (lt_trans hr hgt) hr
      exact ⟨div_pos (Real.log_pos ((one_lt_div hr).mpr hgt)) hlog2_pos,
        (div_le_one hlog2_pos).mpr (Real.log_le_log hdiv_pos ((div_le_iff₀ hr).mpr (by linarith)))⟩
    · exact ⟨zero_lt_one, le_refl 1⟩
  have hneg_ψ_sub : ∀ x : Ω, SurfaceSubharmonicAt (fun y => -ψ y) x := by
    intro x
    by_cases hx_in : x.1 ∈ e_q.symm '' ball (e_q q) (2 * r)
    · obtain ⟨z₀, hz₀, hz₀x⟩ := hx_in
      have hz₀t : z₀ ∈ e_q.target := hsub (ball_subset_closedBall hz₀)
      have heqx : e_q x.1 = z₀ := by rw [← hz₀x, e_q.right_inv hz₀t]
      have hz₀_ne : z₀ ≠ e_q q := fun h => x.2 ⟨z₀, by rw [h]; exact mem_closedBall_self hr.le, hz₀x⟩
      let c : ℂ := (z₀ - e_q q)⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz₀_ne)
      have hslit : c * (z₀ - e_q q) ∈ Complex.slitPlane := by
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr hz₀_ne)]; exact Complex.one_mem_slitPlane
      have han_log : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Complex.log (c * (z₀ - e_q q)) :=
        (DifferentiableOn.analyticOnNhd (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
          Complex.isOpen_slitPlane _ hslit).contDiffAt.contMDiffAt
      have heq_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Ω => e_q y.1) x :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q))
          (by rw [← hz₀x]; exact e_q.map_target hz₀t)).comp x
          (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := Ω)).contMDiffAt
      have hF_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun y : Ω => -(((Real.log 2)⁻¹ : ℝ) : ℂ) *
            (Complex.log (c * (e_q y.1 - e_q q)) - ((Real.log ‖c‖ + Real.log r : ℝ) : ℂ))) x := by
        have hlin : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Ω => c * (e_q y.1 - e_q q)) x :=
          contMDiffAt_const.mul (heq_hol.sub contMDiffAt_const)
        have hlog_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Complex.log (c * (e_q x.1 - e_q q)) := by
          rw [heqx]; exact han_log
        exact contMDiffAt_const.mul ((hlog_at.comp x hlin).sub contMDiffAt_const)
      refine SurfaceHarmonicGerm.subharmonicAt ⟨_, hF_hol, ?_⟩
      have hne_sub : ∀ᶠ y : Ω in 𝓝 x, e_q y.1 - e_q q ≠ 0 :=
        (heq_hol.continuousAt.sub continuousAt_const).eventually
          (isOpen_ne.mem_nhds (show e_q x.1 - e_q q ≠ 0 by rw [heqx]; exact sub_ne_zero.mpr hz₀_ne))
      filter_upwards [(hW2r_open.preimage continuous_subtype_val).mem_nhds ⟨z₀, hz₀, hz₀x⟩, hne_sub] with y hyW hyne
      dsimp only [ψ]
      split_ifs with hyW'
      · simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
          Complex.sub_re, Complex.log_re, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hyne),
          Real.log_div (norm_ne_zero_iff.mpr hyne) hr.ne']
        ring
      · exact (hyW' hyW).elim
    · by_cases hx_out : x.1 ∉ D_2r
      · have hev : (fun _ : Ω => (-1 : ℝ)) =ᶠ[𝓝 x] (fun y => -ψ y) := by
          filter_upwards [(hD2r_closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx_out] with y hy
          dsimp only [ψ]
          split_ifs with h
          · exact (hy (image_mono ball_subset_closedBall h)).elim
          · rfl
        exact surface_subharmonic_congr_nhds hev (surface_harmonic_const (-1) x).subharmonicAt
      · push Not at hx_out
        obtain ⟨z₀, hz₀c, hz₀x⟩ := hx_out
        have hz₀t : z₀ ∈ e_q.target := hsub hz₀c
        have heqx : e_q x.1 = z₀ := by rw [← hz₀x, e_q.right_inv hz₀t]
        have hz₀_ne : z₀ ≠ e_q q := fun h => x.2 ⟨z₀, by rw [h]; exact mem_closedBall_self hr.le, hz₀x⟩
        let c : ℂ := (z₀ - e_q q)⁻¹
        have hc_ne : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz₀_ne)
        have hslit : c * (z₀ - e_q q) ∈ Complex.slitPlane := by
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hz₀_ne)]; exact Complex.one_mem_slitPlane
        have han_log : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Complex.log (c * (z₀ - e_q q)) :=
          (DifferentiableOn.analyticOnNhd (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
            Complex.isOpen_slitPlane _ hslit).contDiffAt.contMDiffAt
        have heq_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Ω => e_q y.1) x :=
          (contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q))
            (by rw [← hz₀x]; exact e_q.map_target hz₀t)).comp x
            (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := Ω)).contMDiffAt
        have hF_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun y : Ω => -(((Real.log 2)⁻¹ : ℝ) : ℂ) *
              (Complex.log (c * (e_q y.1 - e_q q)) - ((Real.log ‖c‖ + Real.log r : ℝ) : ℂ))) x := by
          have hlin : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Ω => c * (e_q y.1 - e_q q)) x :=
            contMDiffAt_const.mul (heq_hol.sub contMDiffAt_const)
          have hlog_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Complex.log (c * (e_q x.1 - e_q q)) := by
            rw [heqx]; exact han_log
          exact contMDiffAt_const.mul ((hlog_at.comp x hlin).sub contMDiffAt_const)
        have hg1 : SurfaceHarmonicGerm (fun y : Ω => -(Real.log (‖e_q y.1 - e_q q‖ / r) / Real.log 2)) x := by
          refine ⟨_, hF_hol, ?_⟩
          have hne_sub : ∀ᶠ y : Ω in 𝓝 x, e_q y.1 - e_q q ≠ 0 :=
            (heq_hol.continuousAt.sub continuousAt_const).eventually
              (isOpen_ne.mem_nhds (show e_q x.1 - e_q q ≠ 0 by rw [heqx]; exact sub_ne_zero.mpr hz₀_ne))
          filter_upwards [hne_sub] with y hyne
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
            Complex.sub_re, Complex.log_re, norm_mul,
            Real.log_mul (norm_ne_zero_iff.mpr hc_ne) (norm_ne_zero_iff.mpr hyne),
            Real.log_div (norm_ne_zero_iff.mpr hyne) hr.ne']
          ring
        have hev : (fun y : Ω => max (-(Real.log (‖e_q y.1 - e_q q‖ / r) / Real.log 2)) (-1)) =ᶠ[𝓝 x]
            (fun y => -ψ y) := by
          filter_upwards [(e_q.open_source.preimage continuous_subtype_val).mem_nhds
            (show x.1 ∈ e_q.source by rw [← hz₀x]; exact e_q.map_target hz₀t)] with y hys
          dsimp only [ψ]; split_ifs with hyW
          · obtain ⟨w, hw, hwy⟩ := hyW
            have hwt : w ∈ e_q.target := hsub (ball_subset_closedBall hw)
            have hlt : ‖e_q y.1 - e_q q‖ < 2 * r := by rw [← hwy, e_q.right_inv hwt]; simpa [mem_ball, dist_eq_norm] using hw
            have hpos : 0 < ‖e_q y.1 - e_q q‖ := by
              by_contra h0; push Not at h0
              exact y.2 ⟨e_q q, mem_closedBall_self hr.le, by rw [← sub_eq_zero.mp (norm_le_zero_iff.mp h0), e_q.left_inv hys]⟩
            have hle1 : Real.log (‖e_q y.1 - e_q q‖ / r) / Real.log 2 ≤ 1 :=
              (div_le_one hlog2_pos).mpr (Real.log_le_log (div_pos hpos hr) ((div_le_iff₀ hr).mpr (by linarith)))
            exact max_eq_left (by linarith)
          · have hge : 2 * r ≤ ‖e_q y.1 - e_q q‖ := by
              by_contra hlt; push Not at hlt
              exact hyW ⟨e_q y.1, by rw [mem_ball, dist_eq_norm]; exact hlt, e_q.left_inv hys⟩
            have hge1 : 1 ≤ Real.log (‖e_q y.1 - e_q q‖ / r) / Real.log 2 :=
              (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) ((le_div_iff₀ hr).mpr (by linarith)))
            exact max_eq_right (by linarith)
        exact surface_subharmonic_congr_nhds hev
          (surface_subharmonic_max hg1.subharmonicAt (surface_harmonic_const (-1) x).subharmonicAt)
  let Ω₀ : TopologicalSpace.Opens Ω :=
    ⟨((chartAt ℂ (⟨p, hpΩ⟩ : Ω)).symm '' closedBall (chartAt ℂ (⟨p, hpΩ⟩ : Ω) ⟨p, hpΩ⟩) s)ᶜ,
     (compl_closed_chart_ball_connected (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω).1.isOpen_compl⟩
  obtain ⟨_, _, hΩ₀_conn, hΩ₀_nc⟩ := compl_closed_chart_ball_connected (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω
  have _ : ConnectedSpace Ω₀ := isConnected_iff_connectedSpace.mp hΩ₀_conn
  have _ : NoncompactSpace Ω₀ := hΩ₀_nc
  let z₀ : ℂ := e_q q + ((3 * r / 2 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀ - e_q q‖ = 3 * r / 2 := by
    have hnn : (0 : ℝ) ≤ 3 * r / 2 := by linarith
    rw [show z₀ - e_q q = ((3 * r / 2 : ℝ) : ℂ) by ring, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hz₀_ball : z₀ ∈ ball (e_q q) (2 * r) := by rw [mem_ball, dist_eq_norm, hz₀_norm]; linarith
  have hz₀_t : z₀ ∈ e_q.target := hsub (ball_subset_closedBall hz₀_ball)
  have hy_Ω : e_q.symm z₀ ∈ (Ω : Set M) := by
    rintro ⟨z', hz'c, heq⟩
    have hzz' : z₀ = z' := by rw [← e_q.right_inv hz₀_t, ← heq, e_q.right_inv (hsub1 hz'c)]
    rw [← hzz', mem_closedBall, dist_eq_norm, hz₀_norm] at hz'c; linarith
  have hy_Ω₀ : (⟨e_q.symm z₀, hy_Ω⟩ : Ω) ∈ (Ω₀ : Set Ω) := by
    rintro ⟨w, hwc, heq⟩
    have hw2 : w ∈ closedBall (e_p p) (2 * s) := closedBall_subset_closedBall (by linarith) hwc
    have h1 : e_p.symm w = e_q.symm z₀ := by
      have h2 := congrArg Subtype.val heq
      rwa [hsymm_Ω_val w hw2] at h2
    exact (hcb_2s hw2).2 ⟨z₀, ball_subset_closedBall hz₀_ball, h1.symm⟩
  let x_star : Ω₀ := ⟨⟨e_q.symm z₀, hy_Ω⟩, hy_Ω₀⟩
  have hψ_star_lt1 : ψ x_star.1 < 1 := by
    dsimp only [ψ, x_star]
    split_ifs with h
    · rw [e_q.right_inv hz₀_t, hz₀_norm, div_lt_one hlog2_pos]
      have h1 : (3 * r / 2) / r = 3 / 2 := by field_simp [hr.ne']
      rw [h1]; exact Real.log_lt_log (by norm_num) (by norm_num)
    · exact (h ⟨z₀, hz₀_ball, rfl⟩).elim
  have hv_le_ψ : ∀ v : HarmonicMeasureClass (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω, v.1 x_star ≤ ψ x_star.1 := by
    rintro ⟨v, hv_sub, hv_le1, K_v, hKv_comp, hKv_out⟩
    have hneg_ψ_Ω₀ : ∀ y : Ω₀, SurfaceSubharmonicAt (fun z : Ω₀ => -ψ z.1) y := fun y => by
      have hs := hneg_ψ_sub y.1
      refine ⟨hs.1.comp continuous_subtype_val.continuousAt, fun h hh hmax => ?_⟩
      obtain ⟨F, hF, hFeq⟩ := hh
      have hh_Ω : SurfaceHarmonicGerm (openSetExtension Ω₀ h) y.1 :=
        (surface_harmonic_germ_open_subtype Ω₀ y _).mpr (by simpa only [openSetExtension_val] using ⟨F, hF, hFeq⟩)
      have hmax_Ω : IsLocalMax (fun z : Ω => -ψ z - openSetExtension Ω₀ h z) y.1 :=
        (eventually_open_subtype_val Ω₀ y _).mpr (hmax.mono fun z hz => by
          simpa only [openSetExtension_val Ω₀ h z, openSetExtension_val Ω₀ h y] using hz)
      exact ((eventually_open_subtype_val Ω₀ y _).mp (hs.2 _ hh_Ω hmax_Ω)).mono fun z hz => by
        simpa only [openSetExtension_val Ω₀ h z, openSetExtension_val Ω₀ h y] using hz
    have hdiff_sub : ∀ y : Ω₀, SurfaceSubharmonicAt (fun z : Ω₀ => v z + (-ψ z.1)) y :=
      surface_subharmonic_add_global hv_sub hneg_ψ_Ω₀
    have hle0 := subharmonic_nonpos_on_compl_disk (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω hdiff_sub hKv_comp
      (fun y hyK => by linarith [hKv_out y hyK, (hψ_bounds y.1).1])
      (fun y_bd hy_bd _ _ => by
        obtain ⟨z, hz_sp, rfl⟩ := hy_bd
        have hz2s : z ∈ closedBall (e_p p) (2 * s) :=
          closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hz_sp)
        have hbd_not_D2r : ((chartAt ℂ (⟨p, hpΩ⟩ : Ω)).symm z).1 ∉ D_2r := by
          rw [hsymm_Ω_val z hz2s]; exact (hcb_2s hz2s).2
        filter_upwards [(hD2r_closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hbd_not_D2r] with y hy hyΩ₀
        have hψ1 : ψ y = 1 := by
          dsimp only [ψ]
          split_ifs with h
          · exact (hy (image_mono ball_subset_closedBall h)).elim
          · rfl
        linarith [hv_le1 ⟨y, hyΩ₀⟩])
    linarith [hle0 x_star]
  have _ : Nonempty (HarmonicMeasureClass (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω) :=
    (harmonicMeasureClass_nonempty (M := Ω) ⟨p, hpΩ⟩ hs_pos hsub_Ω).to_subtype
  refine ⟨x_star, lt_of_le_of_lt (ciSup_le hv_le_ψ) hψ_star_lt1⟩

/-- **Unconditional Planarity of Every Single-Accumulation Double Blowdown Leaf in a Halfspace**:
Combines `perron_green_dichotomy` on the universal cover of the oriented double-cover component
with `single_accumulation_double_leaf_planar_of_universalCover_hyperbolic` (hyperbolic case) and
`parabolic_superharmonic_bounded_below_const` (parabolic case) — requiring NO auxiliary metric,
NO plane-covering hypothesis, and NO area-comparison input. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_halfspace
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
    {m : Fin 3 → ℝ} (hm_unit : m ⬝ᵥ m = 1) {c₀ : ℝ}
    (hhalf : ∀ y ∈ A.leaf x, c₀ ≤ m ⬝ᵥ WithLp.ofLp y) :
    ∃ (n : Fin 3 → ℝ) (b : ℝ), n ⬝ᵥ n = 1 ∧ ∀ y ∈ A.leaf x, n ⬝ᵥ WithLp.ofLp y = b := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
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
  rcases perron_green_dichotomy (M := UniversalCoverSpace (LeafOrientedComponent A reg) base₀)
      (UniversalCoverSpace.base base₀) with hhyp_U | hpar_U
  · exact A.single_accumulation_double_leaf_planar_of_universalCover_hyperbolic
      hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o absent only hhyp_U
  · let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
    let h_L : LeafOrientedComponent A reg → ℝ := fun q => m ⬝ᵥ Y q.1.point
    have hh_L_harm : ∀ q : LeafOrientedComponent A reg, SurfaceHarmonicGerm h_L q := by
      intro q
      obtain ⟨e₀, he₀, σ, hceq⟩ := chart_mem_atlas ℂ q.1
      let c := chartAt ℂ q.1
      have hceq' : c = leafOrientedChart A reg e₀ he₀ σ := hceq
      have hqs : q.1 ∈ c.source := mem_chart_source ℂ q.1
      have hqt : c q.1 ∈ c.target := c.map_source hqs
      let z₀ := c q.1
      let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
      have hfz : flip.symm z₀ ∈ e₀.target := by
        have hpt' : z₀ ∈ (leafOrientedChart A reg e₀ he₀ σ).target := hceq' ▸ hqt
        cases σ <;> exact hpt'
      obtain ⟨hharm_e, _, _⟩ := (A.intrinsicLeaf_chart_geometry reg e₀ he₀).2 (flip.symm z₀) hfz
      have hcoord_harm : ∀ j : Fin 3, HarmonicAt (fun z => Y (e₀.symm (flip.symm z)) j) z₀ := fun j => by
        cases σ
        · exact harmonicAt_comp_conj_par (hharm_e j)
        · exact hharm_e j
      have hdot_harm : HarmonicAt (fun z => ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm z)) j) z₀ := by
        have hterm : ∀ j : Fin 3, HarmonicAt (fun z => m j * Y (e₀.symm (flip.symm z)) j) z₀ := fun j =>
          (hcoord_harm j).const_smul (c := m j)
        have hsum : ∀ (s : Finset (Fin 3)), HarmonicAt (fun z => ∑ j ∈ s, m j * Y (e₀.symm (flip.symm z)) j) z₀ := by
          intro s; refine Finset.induction_on s ?_ ?_
          · simp
          · intro a s' ha ih
            have heq : (fun z => ∑ j ∈ insert a s', m j * Y (e₀.symm (flip.symm z)) j) =
                fun z => m a * Y (e₀.symm (flip.symm z)) a + ∑ j ∈ s', m j * Y (e₀.symm (flip.symm z)) j := by
              ext z; exact Finset.sum_insert ha
            rw [heq]; exact (hterm a).add ih
        exact hsum Finset.univ
      obtain ⟨r_h, hr_h, hsub_h⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) z₀ hdot_harm
      obtain ⟨H, hH_an, hH_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (f := fun z => ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm z)) j) (z := z₀) (R := r_h) (fun _ hw => hsub_h hw)
      have hc_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun r : LeafOrientedComponent A reg => c r.1) q :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q.1)) hqs).comp q
          (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := LeafOrientedComponent.asOpen A reg)).contMDiffAt
      refine ⟨fun r => H (c r.1), (hH_an z₀ (mem_ball_self hr_h)).contDiffAt.contMDiffAt.comp q hc_hol, ?_⟩
      filter_upwards [hc_hol.continuousAt.eventually (ball_mem_nhds z₀ hr_h),
        (c.open_source.preimage continuous_subtype_val).mem_nhds hqs] with r hrb hrs
      have hre := hH_re hrb
      have hpt_eq : r.1.point = e₀.symm (flip.symm (c r.1)) := by
        have hrs' : r.1 ∈ (leafOrientedChart A reg e₀ he₀ σ).source := hceq' ▸ hrs
        have he0s : r.1.point ∈ e₀.source := hrs'.1
        have hval : c r.1 = flip (e₀ r.1.point) := by rw [hceq']; cases σ <;> rfl
        rw [hval, flip.symm_apply_apply, e₀.left_inv he0s]
      have hre' : (H (c r.1)).re = ∑ j : Fin 3, m j * Y (e₀.symm (flip.symm (c r.1))) j := hre
      show m ⬝ᵥ Y r.1.point = (H (c r.1)).re
      rw [hre', hpt_eq]; rfl
    let h_U : UniversalCoverSpace (LeafOrientedComponent A reg) base₀ → ℝ := fun u => h_L u.proj
    have hh_U_harm : ∀ u, SurfaceHarmonicGerm h_U u := fun u => by
      obtain ⟨F, hF, hFeq⟩ := hh_L_harm u.proj
      have hproj_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω UniversalCoverSpace.proj u := by
        rw [contMDiffAt_iff]
        refine ⟨(UniversalCoverSpace.isCoveringMap_proj base₀).continuous.continuousAt, ?_⟩
        let cu := chartAt ℂ u
        let eq := chartAt ℂ u.proj
        have hus : u ∈ cu.source := mem_chart_source ℂ u
        have hps : u.proj ∈ eq.source := mem_chart_source ℂ u.proj
        have hev : (eq ∘ UniversalCoverSpace.proj ∘ cu.symm) =ᶠ[𝓝 (cu u)] id := by
          filter_upwards [cu.open_target.mem_nhds (cu.map_source hus)] with z hz
          exact cu.right_inv hz
        exact contDiffWithinAt_id.congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
      refine ⟨fun w => F w.proj, hF.comp u hproj_hol, hproj_hol.continuousAt.eventually hFeq⟩
    have hh_U_sup : ∀ u, SurfaceSubharmonicAt (fun w => -h_U w) u := fun u => by
      obtain ⟨F, hF, hFeq⟩ := hh_U_harm u
      exact SurfaceHarmonicGerm.subharmonicAt ⟨fun w => -F w, hF.neg, hFeq.mono fun w hw => by simp [hw]⟩
    have hh_U_bdd : ∀ u, c₀ ≤ h_U u := fun u => hhalf u.proj.1.point.position u.proj.1.point.mem_leaf
    have hconst := parabolic_superharmonic_bounded_below_const hpar_U hh_U_sup hh_U_bdd
    refine ⟨m, h_U (UniversalCoverSpace.base base₀), hm_unit, fun y hy => ?_⟩
    obtain ⟨q, hq⟩ := LeafOrientedComponent.surjective_proj A reg ⟨y, hy⟩
    let u : UniversalCoverSpace (LeafOrientedComponent A reg) base₀ :=
      ⟨q, Quotient.mk _ (PathConnectedSpace.somePath base₀ q)⟩
    have h1 := hconst u (UniversalCoverSpace.base base₀)
    have hpos : u.proj.1.point.position = y := by
      have : LeafOrientedComponent.proj A reg u.proj = ⟨y, hy⟩ := hq
      exact congrArg IntrinsicBlowdownLeaf.position this
    change m ⬝ᵥ WithLp.ofLp y = h_U (UniversalCoverSpace.base base₀)
    rw [← hpos]; exact h1

end TwoAxisHelicoid.Paper
