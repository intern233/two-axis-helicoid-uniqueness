import TwoAxisHelicoid.PaperSmoothUniversalCover
import TwoAxisHelicoid.PaperLeafOrientedDoubleCover
import TwoAxisHelicoid.PaperPerronGreenDichotomy

/-! Three structural bridges for the hyperbolic case of Perron Green uniformization:
1. Every regular blowdown leaf `IntrinsicBlowdownLeaf A x` is automatically noncompact
   (`intrinsicLeaf_noncompact`), by applying the harmonic maximum principle to its Cartesian
   coordinates on `LeafOrientedComponent A reg`.
2. Hyperbolicity (`HasPerronGreenFunction M p`) is independent of the choice of basepoint `p`
   (`hasPerronGreenFunction_point_indep`).
3. Hyperbolicity lifts from any connected noncompact Hausdorff Riemann surface `M` to its
   smooth complex-analytic universal cover `UniversalCoverSpace M p₀`
   (`hasPerronGreenFunction_universalCover`). -/

noncomputable section
namespace TwoAxisHelicoid.Paper

open Complex Set Metric Filter Function Topology TopologicalSpace InnerProductSpace
open scoped Topology ContDiff Manifold Classical

/-! ### 1. Every Regular Blowdown Leaf is Noncompact -/

private theorem harmonicAt_comp_conj {f : ℂ → ℝ} {z₀ : ℂ} (hf : HarmonicAt f (star z₀)) :
    HarmonicAt (fun z : ℂ => f (star z)) z₀ := by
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
        simp only [G, star_add, smul_eq_mul, star_sub, star_mul, star_star]
        ring
      rw [h1, norm_star]
      simpa only [Function.comp_def, id_eq, norm_star] using hw
    exact (hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo_conj).differentiableAt.differentiableWithinAt
  have hG_an : AnalyticAt ℂ G z₀ := (hG_diff.analyticOnNhd isOpen_ball) z₀ (mem_ball_self hr)
  have hre : HarmonicAt (fun z => (G z).re) z₀ := hG_an.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mp hre
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  have hsz : star z ∈ ball (star z₀) r := by
    rw [mem_ball, dist_eq_norm, ← star_sub, norm_star]
    simpa [dist_eq_norm] using mem_ball.mp hz
  change (star (F (star z))).re = f (star z)
  rw [Complex.star_def, Complex.conj_re]
  exact hF_re hsz

/-- No regular blowdown leaf can be compact: its three Cartesian coordinates pull back to harmonic
functions on the connected complex Riemann surface `LeafOrientedComponent A reg`, so compactness
would force all three coordinates to be constant, contradicting regularity of every chart. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_noncompact
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S) :
    letI := A.intrinsicLeafTopology reg
    NoncompactSpace (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let _ := LeafOrientedComponent.connectedSpace A reg
  rw [← not_compactSpace_iff]
  intro hcomp
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  -- Coordinate functions on the leaf are continuous in the intrinsic topology
  have hY_cont : Continuous Y := by
    rw [continuous_iff_continuousAt]
    intro q
    let e := chartAt ℂ q
    have hqs : q ∈ e.source := mem_chart_source ℂ q
    obtain ⟨hcd, _⟩ := (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).1 (e q) (e.map_source hqs)
    have hcomp_cont : ContinuousAt ((Y ∘ e.symm) ∘ e) q :=
      hcd.continuousAt.comp (e.continuousAt hqs)
    refine hcomp_cont.congr ?_
    filter_upwards [e.open_source.mem_nhds hqs] with r hr
    change Y (e.symm (e r)) = Y r
    rw [e.left_inv hr]
  -- Each coordinate function Y_j is constant on IntrinsicBlowdownLeaf A x
  have hconst : ∀ j : Fin 3, ∀ q : IntrinsicBlowdownLeaf A x, Y q j = Y ⟨x, A.mem_leaf_self x⟩ j := by
    intro j
    have hcont_j : Continuous (fun q : IntrinsicBlowdownLeaf A x => Y q j) :=
      (continuous_apply j).comp hY_cont
    obtain ⟨q_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨⟨x, A.mem_leaf_self x⟩, mem_univ _⟩ hcont_j.continuousOn
    let f : LeafOrientedComponent A reg → ℝ := fun p => Y p.1.point j - Y q_max j
    have hf_le : ∀ p : LeafOrientedComponent A reg, f p ≤ 0 := fun p => by
      have hle : Y p.1.point j ≤ Y q_max j := hmax (mem_univ p.1.point)
      dsimp only [f]; linarith
    have hf_harm : ∀ p : LeafOrientedComponent A reg, SurfaceHarmonicGerm f p := by
      intro p
      obtain ⟨e₀, he₀, σ, hceq⟩ := chart_mem_atlas ℂ p.1
      let c := chartAt ℂ p.1
      have hceq' : c = leafOrientedChart A reg e₀ he₀ σ := hceq
      have hp_src : p.1 ∈ c.source := mem_chart_source ℂ p.1
      have hpt : c p.1 ∈ c.target := c.map_source hp_src
      let z₀ := c p.1
      let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
      have hfz : flip.symm z₀ ∈ e₀.target := by
        have hpt' : z₀ ∈ (leafOrientedChart A reg e₀ he₀ σ).target := hceq' ▸ hpt
        cases σ <;> exact hpt'
      obtain ⟨hharm_e, _, _⟩ := (A.intrinsicLeaf_chart_geometry reg e₀ he₀).2 (flip.symm z₀) hfz
      have hharm_j : HarmonicAt (fun z => Y (e₀.symm (flip.symm z)) j - Y q_max j) z₀ := by
        cases σ
        · have h1 : HarmonicAt (fun z => Y (e₀.symm z) j) (star z₀) := hharm_e j
          have h2 : HarmonicAt (fun z => Y (e₀.symm (star z)) j) z₀ := harmonicAt_comp_conj h1
          exact h2.sub (harmonicAt_const (c := Y q_max j))
        · exact (hharm_e j).sub (harmonicAt_const (c := Y q_max j))
      have hev_c : (fun z => Y (c.symm z).point j - Y q_max j) =ᶠ[𝓝 z₀]
          (fun z => Y (e₀.symm (flip.symm z)) j - Y q_max j) := by
        filter_upwards [c.open_target.mem_nhds hpt] with z hz
        rw [hceq'] at hz ⊢
        have hz' : flip.symm z ∈ e₀.target := hz
        have hproj : ((leafOrientedChart A reg e₀ he₀ σ).symm z).point = e₀.symm (flip.symm z) := by
          have hz_raw : z ∈ (leafOrientedChart A reg e₀ he₀ σ).target := hz
          cases σ
          · change (if h : star z ∈ e₀.target then (⟨e₀.symm (star z), _, _⟩ : LeafOrientedDoubleCover A reg) else _).point = e₀.symm (star z)
            have hz_s : star z ∈ e₀.target := hz_raw
            simp only [hz_s, ↓reduceDIte]
          · change (if h : z ∈ e₀.target then (⟨e₀.symm z, _, _⟩ : LeafOrientedDoubleCover A reg) else _).point = e₀.symm z
            have hz_s : z ∈ e₀.target := hz_raw
            simp only [hz_s, ↓reduceDIte]
        rw [hproj]
      have hharm_c : HarmonicAt (fun z => Y (c.symm z).point j - Y q_max j) z₀ :=
        (harmonicAt_congr_nhds hev_c).mpr hharm_j
      have hgerm_double : SurfaceHarmonicGerm (fun r : LeafOrientedDoubleCover A reg => Y r.point j - Y q_max j) p.1 :=
        (surface_harmonic_germ_in_chart (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) p.1) hp_src).mpr hharm_c
      exact (surface_harmonic_germ_open_subtype (LeafOrientedComponent.asOpen A reg) p
        (fun r : LeafOrientedDoubleCover A reg => Y r.point j - Y q_max j)).mp hgerm_double
    -- Since LeafOrientedComponent.proj is surjective, f vanishes at some p_max
    obtain ⟨p_max, hp_max⟩ := LeafOrientedComponent.surjective_proj A reg q_max
    have hf_zero : f p_max = 0 := by dsimp only [f]; change Y (LeafOrientedComponent.proj A reg p_max) j - Y q_max j = 0; rw [hp_max, sub_self]
    have hf_all_zero : ∀ p : LeafOrientedComponent A reg, f p = 0 := by
      intro p
      by_contra hne
      have hneg : ∃ r, f r < 0 := ⟨p, lt_of_le_of_ne (hf_le p) hne⟩
      have hall := harmonic_negative_of_one_negative hf_harm hf_le hneg
      linarith [hall p_max]
    intro q
    obtain ⟨pq, hpq⟩ := LeafOrientedComponent.surjective_proj A reg q
    obtain ⟨px, hpx⟩ := LeafOrientedComponent.surjective_proj A reg ⟨x, A.mem_leaf_self x⟩
    have h1 := hf_all_zero pq
    have h2 := hf_all_zero px
    dsimp only [f] at h1 h2
    change Y (LeafOrientedComponent.proj A reg pq) j - Y q_max j = 0 at h1
    change Y (LeafOrientedComponent.proj A reg px) j - Y q_max j = 0 at h2
    rw [hpq] at h1; rw [hpx] at h2
    linarith
  -- Contradiction: a constant chart map cannot have injective fderiv!
  let q₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  let e := chartAt ℂ q₀
  have hq₀ : q₀ ∈ e.source := mem_chart_source ℂ q₀
  obtain ⟨_, hinj⟩ := (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q₀)).1 (e q₀) (e.map_source hq₀)
  have hY_eq : Y ∘ e.symm = fun _ => Y q₀ := by
    funext z j; exact hconst j (e.symm z)
  rw [hY_eq, fderiv_const_apply] at hinj
  have h01 : (1 : ℂ) = 0 := hinj (by simp)
  exact one_ne_zero h01

/-! ### 2. Basepoint Independence of Hyperbolicity -/

/-- Removing a small closed chart disk `e.symm '' closedBall (e q) r` from a connected complex
Riemann surface leaves a connected open subset. -/
theorem compl_closed_chart_disk_isConnected {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    (q : M) {r : ℝ} (hr : 0 < r) (hdom : closedBall (chartAt ℂ q q) (2 * r) ⊆ (chartAt ℂ q).target) :
    let e := chartAt ℂ q
    IsConnected ((e.symm '' closedBall (e q) r)ᶜ : Set M) := by
  let e := chartAt ℂ q
  let K : Set M := e.symm '' closedBall (e q) r
  have hcl_r : closedBall (e q) r ⊆ e.target := (closedBall_subset_closedBall (by linarith)).trans hdom
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hcl_r)
  have hne : (Kᶜ : Set M).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) ⟨h ▸ hK_comp⟩
  refine ⟨hne, ?_⟩
  intro U V hU hV hcov hneU hneV
  by_contra! hdisj
  -- Annulus A = ball (e q) (2*r) \ closedBall (e q) r is path-connected
  let Ann : Set ℂ := ball (e q) (2 * r) \ closedBall (e q) r
  have hAnn_conn : IsConnected Ann := by
    have hmem : e q + ((3 / 2 : ℝ) * r : ℝ) ∈ Ann := by
      refine ⟨?_, ?_⟩
      · simp only [mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * r)]
        linarith
      · simp only [mem_closedBall, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * r), not_le]
        linarith
    refine IsPathConnected.isConnected ⟨e q + ((3 / 2 : ℝ) * r : ℝ), hmem, ?_⟩
    intro z hz
    have hgt : r < ‖z - e q‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hz.2
    have hlt : ‖z - e q‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hz.1
    let ρ₁ : ℝ := (3 / 2) * r
    let ρ₂ : ℝ := ‖z - e q‖
    let θ₂ : ℝ := Complex.arg (z - e q)
    let γ : Path (e q + (ρ₁ : ℂ)) z := {
      toFun := fun t => e q + (((1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ₂ : ℝ) : ℂ) * I)
      continuous_toFun := continuous_const.add
        ((Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)))
      source' := by simp [ρ₁]
      target' := by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
        rw [Complex.norm_mul_exp_arg_mul_I (z - e q)]
        ring
    }
    refine ⟨γ, fun t => ?_⟩
    have hrt_gt : r < (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ := by
      rcases eq_or_lt_of_le t.2.1 with h0 | hpos
      · rw [← h0]; dsimp [ρ₁]; linarith
      · dsimp [ρ₁, ρ₂]; nlinarith [t.2.2, hgt]
    have hrt_lt : (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ < 2 * r := by
      rcases eq_or_lt_of_le t.2.1 with h0 | hpos
      · rw [← h0]; dsimp [ρ₁]; linarith
      · dsimp [ρ₁, ρ₂]; nlinarith [t.2.2, hlt]
    have hnorm : ‖γ t - e q‖ = (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ := by
      have hsub : γ t - e q = (((1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ₂ : ℝ) : ℂ) * I) := by
        simp [γ]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [mem_ball, dist_eq_norm, hnorm]; exact hrt_lt,
           by rw [mem_closedBall, dist_eq_norm, not_le, hnorm]; exact hrt_gt⟩
  have hAnn_img_compl : e.symm '' Ann ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    have heq : z = z' := by
      have h1 := congrArg e hzz'
      rw [e.right_inv (hcl_r hz'), e.right_inv (hdom (ball_subset_closedBall hz.1))] at h1
      exact h1.symm
    exact hz.2 (heq ▸ hz')
  have hAnn_img_conn : IsConnected (e.symm '' Ann) :=
    hAnn_conn.image e.symm (e.symm.continuousOn.mono fun z hz => hdom (ball_subset_closedBall hz.1))
  have hAnn_cov : e.symm '' Ann ⊆ U ∪ V := hAnn_img_compl.trans hcov
  have hAnn_disj : (e.symm '' Ann) ∩ (U ∩ V) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hyA, hyU, hyV⟩
    have : y ∈ Kᶜ ∩ (U ∩ V) := ⟨hAnn_img_compl hyA, hyU, hyV⟩
    rw [hdisj] at this; exact this
  -- Therefore e.symm '' Ann lies wholly in U or wholly in V; attach K to that side to disconnect M!
  have hAnn_sub : e.symm '' Ann ⊆ U ∨ e.symm '' Ann ⊆ V := by
    by_cases hAU : (e.symm '' Ann ∩ U).Nonempty
    · left; intro y hy
      rcases hAnn_cov hy with hyU | hyV
      · exact hyU
      · exfalso
        have hmeet := hAnn_img_conn.isPreconnected U V hU hV hAnn_cov hAU ⟨y, hy, hyV⟩
        rw [hAnn_disj] at hmeet; exact hmeet.ne_empty rfl
    · right; intro y hy
      rcases hAnn_cov hy with hyU | hyV
      · exact (hAU ⟨y, hy, hyU⟩).elim
      · exact hyV
  have hD2_open : IsOpen (e.symm '' ball (e q) (2 * r)) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hdom)
  rcases hAnn_sub with hAU | hAV
  · let U' := (U ∩ Kᶜ) ∪ (e.symm '' ball (e q) (2 * r))
    let V' := V ∩ Kᶜ
    have hU'_open : IsOpen U' := (hU.inter hK_comp.isClosed.isOpen_compl).union hD2_open
    have hV'_open : IsOpen V' := hV.inter hK_comp.isClosed.isOpen_compl
    have hcov' : (univ : Set M) ⊆ U' ∪ V' := by
      intro y _
      by_cases hyK : y ∈ K
      · left; right
        rcases hyK with ⟨z, hz, rfl⟩
        exact ⟨z, closedBall_subset_ball (by linarith) hz, rfl⟩
      · rcases hcov hyK with hyU | hyV
        · exact Or.inl (Or.inl ⟨hyU, hyK⟩)
        · exact Or.inr ⟨hyV, hyK⟩
    obtain ⟨y, _, hyU', hyV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov'
      (hneU.imp fun y hy => ⟨mem_univ y, Or.inl ⟨hy.2, hy.1⟩⟩)
      (hneV.imp fun y hy => ⟨mem_univ y, ⟨hy.2, hy.1⟩⟩)
    rcases hyU' with ⟨hyU, hyK⟩ | ⟨z, hz2, rfl⟩
    · have : y ∈ Kᶜ ∩ (U ∩ V) := ⟨hyK, hyU, hyV'.1⟩
      rw [hdisj] at this; exact this
    · have hz_not_cl : z ∉ closedBall (e q) r := fun hcl => hyV'.2 ⟨z, hcl, rfl⟩
      have hyU : e.symm z ∈ U := hAU ⟨z, ⟨hz2, hz_not_cl⟩, rfl⟩
      have : e.symm z ∈ Kᶜ ∩ (U ∩ V) := ⟨hyV'.2, hyU, hyV'.1⟩
      rw [hdisj] at this; exact this
  · let U' := U ∩ Kᶜ
    let V' := (V ∩ Kᶜ) ∪ (e.symm '' ball (e q) (2 * r))
    have hU'_open : IsOpen U' := hU.inter hK_comp.isClosed.isOpen_compl
    have hV'_open : IsOpen V' := (hV.inter hK_comp.isClosed.isOpen_compl).union hD2_open
    have hcov' : (univ : Set M) ⊆ U' ∪ V' := by
      intro y _
      by_cases hyK : y ∈ K
      · right; right
        rcases hyK with ⟨z, hz, rfl⟩
        exact ⟨z, closedBall_subset_ball (by linarith) hz, rfl⟩
      · rcases hcov hyK with hyU | hyV
        · exact Or.inl ⟨hyU, hyK⟩
        · exact Or.inr (Or.inl ⟨hyV, hyK⟩)
    obtain ⟨y, _, hyU', hyV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov'
      (hneU.imp fun y hy => ⟨mem_univ y, ⟨hy.2, hy.1⟩⟩)
      (hneV.imp fun y hy => ⟨mem_univ y, Or.inl ⟨hy.2, hy.1⟩⟩)
    rcases hyV' with ⟨hyV, hyK⟩ | ⟨z, hz2, rfl⟩
    · have : y ∈ Kᶜ ∩ (U ∩ V) := ⟨hyK, hyU'.1, hyV⟩
      rw [hdisj] at this; exact this
    · have hz_not_cl : z ∉ closedBall (e q) r := fun hcl => hyU'.2 ⟨z, hcl, rfl⟩
      have hyV : e.symm z ∈ V := hAV ⟨z, ⟨hz2, hz_not_cl⟩, rfl⟩
      have : e.symm z ∈ Kᶜ ∩ (U ∩ V) := ⟨hyU'.2, hyU'.1, hyV⟩
      rw [hdisj] at this; exact this

/-- **Basepoint Independence of Hyperbolicity**: if a connected, noncompact, Hausdorff Riemann
surface `M` admits a finite Perron Green function at one basepoint `p`, then it admits a finite
Perron Green function at EVERY basepoint `q ∈ M`. -/
theorem hasPerronGreenFunction_point_indep {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (hhyp : HasPerronGreenFunction M p) (q : M) :
    HasPerronGreenFunction M q := by
  by_cases hqp : q = p
  · rwa [hqp]
  obtain ⟨hG_harm, hG_pos, hG_pole, hG_inf⟩ := perronGreenFn_properties p hhyp
  let e := chartAt ℂ q
  have hqs : q ∈ e.source := mem_chart_source ℂ q
  have hop : IsOpen (e.target ∩ e.symm ⁻¹' ({p}ᶜ : Set M)) :=
    e.isOpen_inter_preimage_symm isClosed_singleton.isOpen_compl
  have hmem : e q ∈ e.target ∩ e.symm ⁻¹' ({p}ᶜ : Set M) :=
    ⟨e.map_source hqs, by simpa [e.left_inv hqs] using hqp⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hop (e q) hmem
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hdom2 : closedBall (e q) (2 * r) ⊆ e.target :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans (fun z hz => (hRsub hz).1)
  have hdom1 : closedBall (e q) r ⊆ e.target := (closedBall_subset_closedBall (by linarith)).trans hdom2
  let K₁ : Set M := e.symm '' closedBall (e q) r
  let K₂ : Set M := e.symm '' closedBall (e q) (2 * r)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hdom1)
  have hK₂_comp : IsCompact K₂ := (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hdom2)
  have hp_not_K₂ : p ∉ K₂ := by
    rintro ⟨z, hz, hzp⟩
    have hzR : z ∈ ball (e q) R := (closedBall_subset_ball (by dsimp [r]; linarith)) hz
    exact (hRsub hzR).2 hzp
  -- Minimum m > 0 of perronGreenFn p on compact K₂ ⊆ {p}ᶜ
  have hG_cont_K₂ : ContinuousOn (openSetExtension (openSurfacePuncture p) (perronGreenFn p)) K₂ := by
    intro y hy
    have hne : y ≠ p := fun heq => hp_not_K₂ (heq ▸ hy)
    let w : openSurfacePuncture p := ⟨y, hne⟩
    have hemb := (openSurfacePuncture p).isOpen.isOpenEmbedding_subtypeVal
    have hct : ContinuousAt (openSetExtension (openSurfacePuncture p) (perronGreenFn p)) y := by
      rw [← hemb.continuousAt_iff (x := w)]
      exact (hG_harm w).subharmonicAt.1.congr (.of_forall fun z => (openSetExtension_val _ _ z).symm)
    exact hct.continuousWithinAt
  have hK₂_ne : K₂.Nonempty := ⟨q, ⟨e q, mem_closedBall_self (by positivity), e.left_inv hqs⟩⟩
  obtain ⟨y_min, hy_min_K₂, hmin⟩ := hK₂_comp.exists_isMinOn hK₂_ne hG_cont_K₂
  have hy_min_ne : y_min ≠ p := fun heq => hp_not_K₂ (heq ▸ hy_min_K₂)
  let m : ℝ := perronGreenFn p ⟨y_min, hy_min_ne⟩
  have hm_pos : 0 < m := hG_pos ⟨y_min, hy_min_ne⟩
  have hG_ge_m : ∀ y ∈ K₂, ∀ (hy : y ≠ p), m ≤ perronGreenFn p ⟨y, hy⟩ := fun y hyK hy => by
    have h1 : openSetExtension (openSurfacePuncture p) (perronGreenFn p) y_min ≤ openSetExtension (openSurfacePuncture p) (perronGreenFn p) y := hmin hyK
    rw [openSetExtension_val _ _ ⟨y_min, hy_min_ne⟩, openSetExtension_val _ _ ⟨y, hy⟩] at h1
    exact h1
  -- Build connected noncompact open exterior Ω := K₁ᶜ
  let Ω : Opens M := ⟨K₁ᶜ, hK₁_comp.isClosed.isOpen_compl⟩
  have _ : ConnectedSpace Ω :=
    isConnected_iff_connectedSpace.mp (compl_closed_chart_disk_isConnected q hr hdom2)
  have _ : NoncompactSpace Ω := by
    rw [← not_compactSpace_iff]
    intro hcomp
    have h1 : IsCompact (K₁ᶜ : Set M) := isCompact_iff_compactSpace.mpr hcomp
    have hall : IsCompact (univ : Set M) := by
      have : (univ : Set M) = K₁ᶜ ∪ K₁ := by ext x; simp
      rw [this]; exact h1.union hK₁_comp
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) ⟨hall⟩
  -- Upper superharmonic barrier H on Ω: min (G_p / m) 1 (equals 1 near p and on K₂ \ K₁, and < 1 somewhere!)
  let H : Ω → ℝ := fun x => if hx : x.1 ≠ p then min (perronGreenFn p ⟨x.1, hx⟩ / m) 1 else 1
  have hH_le1 : ∀ x : Ω, H x ≤ 1 := fun x => by dsimp only [H]; split_ifs; exact min_le_right _ _; exact le_refl 1
  have hH_nn : ∀ x : Ω, 0 ≤ H x := fun x => by
    dsimp only [H]; split_ifs with hx
    · exact le_min (div_nonneg (hG_pos ⟨x.1, hx⟩).le hm_pos.le) zero_le_one
    · exact zero_le_one
  have hH_eq1_K₂ : ∀ x : Ω, x.1 ∈ K₂ → H x = 1 := fun x hxK₂ => by
    have hxne : x.1 ≠ p := fun heq => hp_not_K₂ (heq ▸ hxK₂)
    dsimp only [H]; split_ifs
    exact min_eq_right ((one_le_div hm_pos).mpr (hG_ge_m x.1 hxK₂ hxne))
  have hH_sup : ∀ x : Ω, SurfaceSubharmonicAt (fun y => -H y) x := by
    intro x
    by_cases hxp : x.1 = p
    · -- Near p, G_p → +∞ so G_p / m ≥ 1, hence H ≡ 1 locally!
      obtain ⟨CG, hCG⟩ := hG_pole
      let ep := chartAt ℂ p
      have hps : p ∈ ep.source := mem_chart_source ℂ p
      let δ_p := Real.exp (-(m + CG + 1))
      have hδp_pos : 0 < δ_p := Real.exp_pos _
      have hev_p : ∀ᶠ y in 𝓝 p, y ≠ p → ∀ (hy : y ≠ p), m ≤ perronGreenFn p ⟨y, hy⟩ := by
        have hcont_ep : Tendsto ep (𝓝 p) (𝓝 (ep p)) := (ep.continuousAt hps).tendsto
        have h1 : ∀ᶠ z in 𝓝[≠] (ep p),
            |openSetExtension (openSurfacePuncture p) (perronGreenFn p) (ep.symm z) - (-Real.log ‖z - ep p‖)| ≤ CG ∧
            z ∈ ball (ep p) δ_p :=
          hCG.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (ep p) hδp_pos))
        obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h1
        filter_upwards [hcont_ep.eventually hW_nhds, ep.open_source.mem_nhds hps] with y hyW hys hne hy
        have hepy_ne : ep y ≠ ep p := fun heq => hne ((ep.left_inv hys).symm.trans (congrArg ep.symm heq |>.trans (ep.left_inv hps)))
        obtain ⟨habs, hball⟩ := hW_sub ⟨hyW, hepy_ne⟩
        rw [ep.left_inv hys, openSetExtension_val _ _ ⟨y, hy⟩] at habs
        have hnorm : ‖ep y - ep p‖ < δ_p := by simpa [mem_ball, dist_eq_norm] using hball
        have hlog : Real.log ‖ep y - ep p‖ ≤ -(m + CG + 1) := by
          have := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hepy_ne)) hnorm.le
          rwa [Real.log_exp] at this
        linarith [(abs_le.mp habs).1]
      have hev_H : (fun _ : Ω => (-1 : ℝ)) =ᶠ[𝓝 x] (fun y => -H y) := by
        have hev_x : ∀ᶠ y in 𝓝 x.1, y ≠ p → ∀ (hy : y ≠ p), m ≤ perronGreenFn p ⟨y, hy⟩ := by
          rw [hxp]; exact hev_p
        have h1 : ∀ᶠ y : Ω in 𝓝 x, y.1 ≠ p → ∀ (hy : y.1 ≠ p), m ≤ perronGreenFn p ⟨y.1, hy⟩ :=
          (eventually_open_subtype_val Ω x _).mp hev_x
        filter_upwards [h1] with y hy
        dsimp only [H]
        split_ifs with hne
        · rw [min_eq_right ((one_le_div hm_pos).mpr (hy hne hne))]
        · rfl
      exact surface_subharmonic_congr_nhds hev_H (surface_harmonic_const (-1) x).subharmonicAt
    · -- Away from p, -H y = max (-(G_p y / m)) (-1), max of two harmonic germs!
      let wp : openSurfacePuncture p := ⟨x.1, hxp⟩
      have hg1 : SurfaceHarmonicGerm (fun y : Ω => -(openSetExtension (openSurfacePuncture p) (perronGreenFn p) y.1 / m)) x := by
        have h1 : SurfaceHarmonicGerm (openSetExtension (openSurfacePuncture p) (perronGreenFn p)) x.1 :=
          (surface_harmonic_germ_open_subtype (openSurfacePuncture p) wp _).mpr
            (by simpa only [openSetExtension_val] using hG_harm wp)
        obtain ⟨F, hF, hFeq⟩ := h1
        refine ⟨fun y => -((m⁻¹ : ℝ) : ℂ) * F y.1,
          contMDiffAt_const.mul (hF.comp x (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := Ω)).contMDiffAt), ?_⟩
        filter_upwards [(eventually_open_subtype_val Ω x _).mp hFeq] with y hy
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
          hy, div_eq_inv_mul]
        ring
      have hev_H : (fun y : Ω => max (-(openSetExtension (openSurfacePuncture p) (perronGreenFn p) y.1 / m)) (-1)) =ᶠ[𝓝 x]
          (fun y => -H y) := by
        filter_upwards [(isClosed_singleton.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxp] with y hy
        have hyne : y.1 ≠ p := hy
        dsimp only [H]; split_ifs
        rw [openSetExtension_val _ _ ⟨y.1, hyne⟩]
        rw [min_def, max_def]; split_ifs <;> linarith
      exact surface_subharmonic_congr_nhds hev_H
        (surface_subharmonic_max hg1.subharmonicAt (surface_harmonic_const (-1) x).subharmonicAt)
  -- There exists x_* ∈ Ω with H x_* < 1 (since inf G_p = 0 < m, and G_p ≥ m on K₂ ⊇ K₁!)
  have hex_H_lt1 : ∃ x : Ω, H x < 1 := by
    obtain ⟨w, hw⟩ := hG_inf m hm_pos
    have hw_not_K₁ : w.1 ∉ K₁ := fun hK₁ => by
      have hK₂ : w.1 ∈ K₂ := by rcases hK₁ with ⟨z, hz, hzw⟩; exact ⟨z, closedBall_subset_closedBall (by linarith) hz, hzw⟩
      linarith [hG_ge_m w.1 hK₂ w.2]
    refine ⟨⟨w.1, hw_not_K₁⟩, ?_⟩
    dsimp only [H]; split_ifs with h
    · exact (min_le_left _ _).trans_lt ((div_lt_one hm_pos).mpr hw)
    · exact (h w.2).elim
  -- Lower subharmonic barrier L on Ω: max (1 - log(‖e y - e q‖ / r) / log 2) 0 on K₂, 0 outside
  let L : Ω → ℝ := fun y =>
    if y.1 ∈ K₂ then max (1 - Real.log (‖e y.1 - e q‖ / r) / Real.log 2) 0 else 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_le_H : L ≤ H := fun y => by
    dsimp only [L]
    split_ifs with hyK₂
    · rw [hH_eq1_K₂ y hyK₂]
      refine max_le ?_ zero_le_one
      rcases hyK₂ with ⟨z, hz₂, hzy⟩
      have hze : e y.1 = z := by rw [← hzy, e.right_inv (hdom2 hz₂)]
      rw [hze]
      have hz_gt : r < ‖z - e q‖ := by
        by_contra! hle
        exact y.2 ⟨z, mem_closedBall.mpr (by simpa [dist_eq_norm] using hle), hzy⟩
      have hlog_nn : 0 ≤ Real.log (‖z - e q‖ / r) := Real.log_nonneg ((one_le_div hr).mpr hz_gt.le)
      have hdiv_nn : 0 ≤ Real.log (‖z - e q‖ / r) / Real.log 2 := div_nonneg hlog_nn hlog2_pos.le
      linarith
    · exact hH_nn y
  have hL_sub : ∀ x : Ω, SurfaceSubharmonicAt L x := by
    intro x
    by_cases hxD : x.1 ∈ e.symm '' ball (e q) R
    · have hxe : x.1 ∈ e.source := by rcases hxD with ⟨z, hz, hzx⟩; rw [← hzx]; exact e.map_target (hRsub hz).1
      have hne_eq : e x.1 ≠ e q := fun heq => by
        have hxq : x.1 = q := (e.left_inv hxe).symm.trans ((congrArg e.symm heq).trans (e.left_inv hqs))
        exact x.2 ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans hxq.symm⟩
      let g : Ω → ℝ := fun y => 1 - Real.log (‖e y.1 - e q‖ / r) / Real.log 2
      have hg_harm : SurfaceHarmonicGerm g x := by
        have h1 : HarmonicAt (fun z : ℂ => Real.log ‖z - e q‖) (e x.1) :=
          (analyticAt_id.sub (analyticAt_const (v := e q))).harmonicAt_log_norm (sub_ne_zero.mpr hne_eq)
        have h2 : HarmonicAt (fun z : ℂ => 1 - (Real.log 2)⁻¹ • (Real.log ‖z - e q‖ - Real.log r)) (e x.1) :=
          (harmonicAt_const (c := (1 : ℝ))).sub (HarmonicAt.const_smul (c := (Real.log 2)⁻¹) (h1.sub (harmonicAt_const (c := Real.log r))))
        have h3 : HarmonicAt (fun z : ℂ => 1 - Real.log (‖z - e q‖ / r) / Real.log 2) (e x.1) := by
          refine (harmonicAt_congr_nhds ?_).mp h2
          filter_upwards [(isOpen_ne (x := e q)).mem_nhds hne_eq] with z hz
          rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)) hr.ne', smul_eq_mul, div_eq_inv_mul]
        obtain ⟨ρ, hρ, hsubρ⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) (e x.1) h3
        obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
          (f := fun z => 1 - Real.log (‖z - e q‖ / r) / Real.log 2) (z := e x.1) (R := ρ) (fun _ hz => hsubρ hz)
        have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Ω => F (e y.1)) x :=
          ((hF_an (e x.1) (mem_ball_self hρ)).contDiffAt.contMDiffAt.comp x.1
            (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) q) hxe)).comp x
            (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := Ω)).contMDiffAt
        refine ⟨fun y => F (e y.1), hcm, ?_⟩
        have hcont_e : ContinuousAt (fun y : Ω => e y.1) x :=
          (e.continuousAt hxe).comp continuous_subtype_val.continuousAt
        filter_upwards [hcont_e.eventually (ball_mem_nhds (e x.1) hρ)] with y hy using (hF_re hy).symm
      have hev : (fun y : Ω => max (g y) 0) =ᶠ[𝓝 x] L := by
        have hopD : IsOpen (e.symm '' ball (e q) R) :=
          e.symm.isOpen_image_of_subset_source isOpen_ball (fun z hz => (hRsub hz).1)
        filter_upwards [(hopD.preimage continuous_subtype_val).mem_nhds hxD] with y hy
        rcases hy with ⟨z, hzR, hzy⟩
        have hy_e : e y.1 = z := by rw [← hzy, e.right_inv (hRsub hzR).1]
        dsimp only [L, g]
        by_cases hzcl : z ∈ closedBall (e q) (2 * r)
        · have hyK : y.1 ∈ K₂ := ⟨z, hzcl, hzy⟩
          simp only [hyK, ↓reduceIte]
        · have hyK : y.1 ∉ K₂ := by
            rintro ⟨z', hz', hz'y⟩
            have hzz' : z = z' := by rw [← hy_e, ← hz'y, e.right_inv (hdom2 hz')]
            exact hzcl (hzz' ▸ hz')
          simp only [hyK, ↓reduceIte, hy_e]
          have hgt : 2 * r < ‖z - e q‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hzcl
          have hdiv_ge : 2 ≤ ‖z - e q‖ / r := (le_div_iff₀ hr).mpr hgt.le
          have hlog_ge : Real.log 2 ≤ Real.log (‖z - e q‖ / r) := Real.log_le_log (by norm_num) hdiv_ge
          have hfrac_ge : 1 ≤ Real.log (‖z - e q‖ / r) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
          exact max_eq_right (by linarith)
      exact surface_subharmonic_congr_nhds hev
        (surface_subharmonic_max hg_harm.subharmonicAt (surface_harmonic_const 0 x).subharmonicAt)
    · have hK₂_sub : K₂ ⊆ e.symm '' ball (e q) R := image_mono (closedBall_subset_ball (by dsimp [r]; linarith))
      have hxKc : x.1 ∈ K₂ᶜ := fun h => hxD (hK₂_sub h)
      have hev : (fun _ : Ω => (0 : ℝ)) =ᶠ[𝓝 x] L := by
        filter_upwards [(hK₂_comp.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxKc] with y hy
        have hyK : y.1 ∉ K₂ := hy
        dsimp only [L]; simp only [hyK, ↓reduceIte]
      exact surface_subharmonic_congr_nhds hev (surface_harmonic_const 0 x).subharmonicAt
  -- Greatest harmonic minorant h of H on Ω satisfies L ≤ h ≤ H ≤ 1 and h < 1 everywhere on Ω!
  obtain ⟨h, hh_harm, hh_le_H, hh_greatest⟩ :=
    greatest_harmonic_minorant_of_superharmonic hL_sub hH_sup hL_le_H
  have hL_le_h : L ≤ h := hh_greatest L hL_sub hL_le_H
  have hh_lt1 : ∀ x : Ω, h x < 1 := by
    have hneg := harmonic_negative_of_one_negative (fun x => (hh_harm x).sub (surface_harmonic_const 1 x))
      (fun x => by linarith [hh_le_H x, hH_le1 x])
      (hex_H_lt1.imp fun x hx => by linarith [hh_le_H x])
    intro x; linarith [hneg x]
  -- On the compact sphere S_{3r/2} ⊂ Ω, θ := sup h < 1
  let r₃ : ℝ := (3 / 2) * r
  have hr₃_gt : r < r₃ := by dsimp [r₃]; linarith
  have hr₃_lt : r₃ < 2 * r := by dsimp [r₃]; linarith
  have hdom3 : closedBall (e q) r₃ ⊆ e.target := (closedBall_subset_closedBall hr₃_lt.le).trans hdom2
  have hS3_in_Ω : ∀ z ∈ sphere (e q) r₃, e.symm z ∈ (Ω : Set M) := fun z hz ⟨z', hz', hzz'⟩ => by
    have heq : z = z' := by
      have h1 := congrArg e hzz'
      rw [e.right_inv (hdom1 hz'), e.right_inv (hdom3 (sphere_subset_closedBall hz))] at h1
      exact h1.symm
    have h1 : ‖z - e q‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have h2 : ‖z' - e q‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz'
    rw [heq] at h1; linarith
  have hh_cont_S3 : ContinuousOn (fun z => openSetExtension Ω h (e.symm z)) (sphere (e q) r₃) := by
    intro z hz
    let w : Ω := ⟨e.symm z, hS3_in_Ω z hz⟩
    have hemb := Ω.isOpen.isOpenEmbedding_subtypeVal
    have hct : ContinuousAt (openSetExtension Ω h) (e.symm z) := by
      rw [← hemb.continuousAt_iff (x := w)]
      exact (hh_harm w).subharmonicAt.1.congr (.of_forall fun y => (openSetExtension_val _ _ y).symm)
    exact (hct.comp (e.symm.continuousAt (hdom3 (sphere_subset_closedBall hz)))).continuousWithinAt
  have hS3_ne : (sphere (e q) r₃).Nonempty := ⟨e q + (r₃ : ℂ), by
    simp [Complex.norm_real, abs_of_pos (by positivity : 0 < r₃)]⟩
  obtain ⟨z_θ, hz_θ, hθ_max⟩ := (isCompact_sphere (e q) r₃).exists_isMaxOn hS3_ne hh_cont_S3
  let θ : ℝ := h ⟨e.symm z_θ, hS3_in_Ω z_θ hz_θ⟩
  have hθ_lt1 : θ < 1 := hh_lt1 ⟨e.symm z_θ, hS3_in_Ω z_θ hz_θ⟩
  have hθ_nn : 0 ≤ θ := by
    have h1 := hL_le_h ⟨e.symm z_θ, hS3_in_Ω z_θ hz_θ⟩
    have hL_nn : 0 ≤ L ⟨e.symm z_θ, hS3_in_Ω z_θ hz_θ⟩ := by
      dsimp only [L]; split_ifs; exact le_max_right _ _; exact le_refl 0
    exact hL_nn.trans h1
  have hh_le_θ : ∀ z (hz : z ∈ sphere (e q) r₃), h ⟨e.symm z, hS3_in_Ω z hz⟩ ≤ θ := fun z hz => by
    have h1 : openSetExtension Ω h (e.symm z) ≤ openSetExtension Ω h (e.symm z_θ) := hθ_max hz
    rwa [openSetExtension_val _ _ ⟨e.symm z, hS3_in_Ω z hz⟩,
      openSetExtension_val _ _ ⟨e.symm z_θ, hS3_in_Ω z_θ hz_θ⟩] at h1
  -- Show EVERY u ∈ PerronGreenClass M q satisfies u(e.symm z_θ) ≤ (θ / (1 - θ)) * Real.log (3 / 2) + Real.log (3 / 2)
  have hbound_at_zθ : ∀ u ∈ PerronGreenClass M q,
      u ⟨e.symm z_θ, fun heq => hS3_in_Ω z_θ hz_θ ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩⟩ ≤
      (θ / (1 - θ)) * Real.log (3 / 2) := by
    intro u hu
    rcases hu with ⟨hsu, ⟨Ku, hKu, hKu_out⟩, ⟨Cu, hCu⟩⟩
    have hD3_notq : ∀ z ∈ closedBall (e q) r₃ \ {e q}, e.symm z ≠ q := fun z hz heq =>
      hz.2 ((e.right_inv (hdom3 hz.1)).symm.trans (congrArg e heq))
    have hu_cont_D3 : ContinuousOn (fun z => openSetExtension (openSurfacePuncture q) u (e.symm z))
        (closedBall (e q) r₃ \ {e q}) := by
      intro z hz
      let w : openSurfacePuncture q := ⟨e.symm z, hD3_notq z hz⟩
      have hemb := (openSurfacePuncture q).isOpen.isOpenEmbedding_subtypeVal
      have hct : ContinuousAt (openSetExtension (openSurfacePuncture q) u) (e.symm z) := by
        rw [← hemb.continuousAt_iff (x := w)]
        exact (hsu w).1.congr (.of_forall fun y => (openSetExtension_val _ _ y).symm)
      exact (hct.comp (e.symm.continuousAt (hdom3 hz.1))).continuousWithinAt
    have hu_cont_S3 : ContinuousOn (fun z => openSetExtension (openSurfacePuncture q) u (e.symm z)) (sphere (e q) r₃) :=
      hu_cont_D3.mono (fun z hz => ⟨sphere_subset_closedBall hz, fun h => by
        have h1 : dist z (e q) = r₃ := mem_sphere.mp hz
        rw [h, dist_self] at h1; linarith⟩)
    obtain ⟨z_α, hz_α, hα_max⟩ := (isCompact_sphere (e q) r₃).exists_isMaxOn hS3_ne hu_cont_S3
    let α : ℝ := max (openSetExtension (openSurfacePuncture q) u (e.symm z_α)) 0
    have hα_nn : 0 ≤ α := le_max_right _ _
    have hu_le_α_S3 : ∀ z ∈ sphere (e q) r₃, openSetExtension (openSurfacePuncture q) u (e.symm z) ≤ α :=
      fun z hz => (hα_max hz).trans (le_max_left _ _)
    -- Step A: On closedBall (e q) r₃ \ {e q}, u(e.symm z) + log (‖z - e q‖ / r₃) ≤ α
    have hu_on_D3 : ∀ z ∈ closedBall (e q) r₃ \ {e q},
        openSetExtension (openSurfacePuncture q) u (e.symm z) ≤ α - Real.log (‖z - e q‖ / r₃) := by
      intro z hz
      have hr₃_pos : 0 < r₃ := by positivity
      let w : ℂ → ℝ := fun ζ => openSetExtension (openSurfacePuncture q) u (e.symm ζ) + Real.log (‖ζ - e q‖ / r₃)
      have hw_cont : ContinuousOn w (closedBall (e q) r₃ \ {e q}) := by
        refine hu_cont_D3.add ?_
        refine ContinuousOn.log (((continuous_id.sub continuous_const).norm.div_const r₃).continuousOn) ?_
        intro ζ hζ; exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ.2)) hr₃_pos.ne'
      have hw_sub : ∀ ζ ∈ ball (e q) r₃ \ {e q}, SurfaceSubharmonicAt w ζ := by
        intro ζ hζ
        have hζ_tgt : ζ ∈ e.target := hdom3 (ball_subset_closedBall hζ.1)
        have hζ_ne : e.symm ζ ≠ q := hD3_notq ζ ⟨ball_subset_closedBall hζ.1, hζ.2⟩
        let xζ : openSurfacePuncture q := ⟨e.symm ζ, hζ_ne⟩
        have hlog_harm : SurfaceHarmonicGerm (fun y : ℂ => -Real.log (‖y - e q‖ / r₃)) ζ := by
          have h1 : HarmonicAt (fun y : ℂ => Real.log ‖y - e q‖) ζ :=
            (analyticAt_id.sub (analyticAt_const (v := e q))).harmonicAt_log_norm (sub_ne_zero.mpr hζ.2)
          have h2 : HarmonicAt (fun y : ℂ => -(Real.log ‖y - e q‖ - Real.log r₃)) ζ :=
            (h1.sub (harmonicAt_const (c := Real.log r₃))).neg
          have h3 : HarmonicAt (fun y : ℂ => -Real.log (‖y - e q‖ / r₃)) ζ := by
            refine (harmonicAt_congr_nhds ?_).mp h2
            filter_upwards [(isOpen_ne (x := e q)).mem_nhds hζ.2] with y hy
            rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)) hr₃_pos.ne']
          obtain ⟨ρ, hρ, hsubρ⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) ζ h3
          obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
            (f := fun y => -Real.log (‖y - e q‖ / r₃)) (z := ζ) (R := ρ) (fun _ hy => hsubρ hy)
          refine ⟨F, (hF_an ζ (mem_ball_self hρ)).contDiffAt.contMDiffAt, ?_⟩
          filter_upwards [ball_mem_nhds ζ hρ] with y hy using (hF_re hy).symm
        have hu_sub_ζ : SurfaceSubharmonicAt (fun y => openSetExtension (openSurfacePuncture q) u (e.symm y)) ζ := by
          have hemb := (openSurfacePuncture q).isOpen.isOpenEmbedding_subtypeVal
          have hct : ContinuousAt (openSetExtension (openSurfacePuncture q) u) (e.symm ζ) := by
            rw [← hemb.continuousAt_iff (x := xζ)]
            exact (hsu xζ).1.congr (.of_forall fun y => (openSetExtension_val _ _ y).symm)
          refine ⟨hct.comp (e.symm.continuousAt hζ_tgt), ?_⟩
          intro g hg hmax
          obtain ⟨G, hG, hGeq⟩ := hg
          have hG_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G (e (e.symm ζ)) := by
            simpa only [e.right_inv hζ_tgt] using hG
          have hG_m : SurfaceHarmonicGerm (fun y : openSurfacePuncture q => (G (e y.1)).re) xζ := by
            have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : openSurfacePuncture q => G (e y.1)) xζ :=
              (hG_at.comp xζ.1
                (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) q)
                  (e.map_target hζ_tgt))).comp xζ (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := openSurfacePuncture q)).contMDiffAt
            exact ⟨fun y => G (e y.1), hcm, .of_forall fun _ => rfl⟩
          have hmax_m : IsLocalMax (fun y : openSurfacePuncture q => u y - (G (e y.1)).re) xζ := by
            have he_cont : Tendsto (fun y : openSurfacePuncture q => e y.1) (𝓝 xζ) (𝓝 ζ) := by
              have h1 := (e.continuousAt (e.map_target hζ_tgt)).tendsto.comp
                ((continuous_subtype_val (p := fun y => y ∈ (openSurfacePuncture q : Set M))).continuousAt (x := xζ)).tendsto
              simpa only [Function.comp_def, xζ, e.right_inv hζ_tgt] using h1
            filter_upwards [he_cont.eventually (hmax.and hGeq),
              (e.open_source.preimage continuous_subtype_val).mem_nhds (e.map_target hζ_tgt)] with y ⟨hmy, hgy⟩ hys
            change openSetExtension (openSurfacePuncture q) u (e.symm (e y.1)) - g (e y.1) ≤
              openSetExtension (openSurfacePuncture q) u (e.symm ζ) - g ζ at hmy
            rw [e.left_inv hys, openSetExtension_val _ _ y, openSetExtension_val _ _ xζ, hgy, hGeq.self_of_nhds] at hmy
            change u y - (G (e y.1)).re ≤ u xζ - (G (e (e.symm ζ))).re
            rwa [e.right_inv hζ_tgt]
          have hev_m := (hsu xζ).2 _ hG_m hmax_m
          have hback : Tendsto e.symm (𝓝 ζ) (𝓝 (e.symm ζ)) := (e.symm.continuousAt hζ_tgt).tendsto
          have hev_M : ∀ᶠ y in 𝓝 (e.symm ζ),
              openSetExtension (openSurfacePuncture q) u y - (G (e y)).re =
              openSetExtension (openSurfacePuncture q) u (e.symm ζ) - (G (e (e.symm ζ))).re := by
            refine (eventually_open_subtype_val (openSurfacePuncture q) xζ _).mpr ?_
            filter_upwards [hev_m] with y hy
            rw [openSetExtension_val _ _ y, openSetExtension_val _ _ xζ]; exact hy
          filter_upwards [hback.eventually hev_M, hGeq, e.open_target.mem_nhds hζ_tgt] with y hy hgy hyt
          rw [e.right_inv hyt, e.right_inv hζ_tgt, ← hgy, ← hGeq.self_of_nhds] at hy; exact hy
        exact surface_subharmonic_congr_nhds (.of_forall fun y => by dsimp only [w]; ring)
          (surface_subharmonic_sub_harmonic hu_sub_ζ hlog_harm)
      have hw_bdd : ∃ Cw : ℝ, ∀ ζ ∈ closedBall (e q) r₃ \ {e q}, w ζ ≤ Cw := by
        obtain ⟨s, hs_nhds, hs_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCu
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
        let δ' := min δ r₃
        have hδ'_pos : 0 < δ' := lt_min hδ hr₃_pos
        let Ann := closedBall (e q) r₃ \ ball (e q) δ'
        have hAnn_comp : IsCompact Ann := (isCompact_closedBall _ _).diff isOpen_ball
        have hAnn_sub : Ann ⊆ closedBall (e q) r₃ \ {e q} := fun ζ hζ =>
          ⟨hζ.1, fun h => hζ.2 (by rw [h]; exact mem_ball_self hδ'_pos)⟩
        have hex_A : ∃ CA : ℝ, ∀ ζ ∈ Ann, w ζ ≤ CA := by
          by_cases hneA : Ann.Nonempty
          · obtain ⟨ζ₀, _, hmaxA⟩ := hAnn_comp.exists_isMaxOn hneA (hw_cont.mono hAnn_sub)
            exact ⟨w ζ₀, fun ζ hζ => hmaxA hζ⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hneA; exact ⟨0, by simp [hneA]⟩
        obtain ⟨CA, hCA⟩ := hex_A
        refine ⟨max CA (Cu - Real.log r₃), fun ζ hζ => ?_⟩
        by_cases hball : ζ ∈ ball (e q) δ'
        · have h1 : openSetExtension (openSurfacePuncture q) u (e.symm ζ) ≤ -Real.log ‖ζ - e q‖ + Cu :=
            hs_sub ⟨hδ_sub ((ball_subset_ball (min_le_left _ _)) hball), hζ.2⟩
          dsimp only [w]
          rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ.2)) hr₃_pos.ne']
          linarith [le_max_right CA (Cu - Real.log r₃)]
        · exact (hCA ζ ⟨hζ.1, hball⟩).trans (le_max_left CA (Cu - Real.log r₃))
      obtain ⟨Cw, hCw⟩ := hw_bdd
      have hw_edge : ∀ ζ ∈ sphere (e q) r₃, w ζ ≤ α := fun ζ hζ => by
        have hnorm : ‖ζ - e q‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hζ
        dsimp only [w]; rw [hnorm, div_self hr₃_pos.ne', Real.log_one, add_zero]
        exact hu_le_α_S3 ζ hζ
      have hres := punctured_disk_subharmonic_max hr₃_pos hw_cont hw_sub hCw hw_edge z hz
      dsimp only [w] at hres; linarith
    -- Step B: On Ω, u ≤ (α + log(3/2)) * h!
    let c₀ : ℝ := α + Real.log (3 / 2)
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
    have hu_le_ch : ∀ x : Ω, ∀ (hxq : x.1 ≠ q), u ⟨x.1, hxq⟩ ≤ c₀ * h x := by
      intro x hxq
      by_contra! hgt
      let ε : ℝ := (u ⟨x.1, hxq⟩ - c₀ * h x) / 2
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      let v : Ω → ℝ := fun y =>
        openSetExtension (openSurfacePuncture q) u y.1 - c₀ * h y - ε
      have hvx_pos : 0 < v x := by
        dsimp only [v]; rw [openSetExtension_val _ _ ⟨x.1, hxq⟩]; dsimp [ε]; linarith
      -- Choose δ ∈ (0, r/2) so small that on ball (e q) (r + δ) \ closedBall (e q) r, v ≤ 0!
      have hex_δ : ∃ δ : ℝ, 0 < δ ∧ r + δ < r₃ ∧
          ∀ z ∈ closedBall (e q) (r + δ) \ closedBall (e q) r, ∀ (hzΩ : e.symm z ∈ (Ω : Set M)),
            v ⟨e.symm z, hzΩ⟩ ≤ 0 := by
        -- For ‖z - e q‖ ≤ r + δ:
        -- u(e⁻¹ z) ≤ α - log(r / r₃) = c₀, while h ≥ L = 1 - log((r+δ)/r) / log 2!
        -- So v ≤ c₀ * (log((r+δ)/r) / log 2) - ε ≤ 0 for small δ > 0!
        let δ : ℝ := min (r / 4) (r * (Real.exp (ε * Real.log 2 / c₀) - 1))
        have hexp_gt1 : 1 < Real.exp (ε * Real.log 2 / c₀) := Real.one_lt_exp_iff.mpr (by positivity)
        have hδ_pos : 0 < δ := lt_min (by positivity) (mul_pos hr (by linarith))
        have hδ_lt : r + δ < r₃ := by
          have : δ ≤ r / 4 := min_le_left _ _
          dsimp [r₃]; linarith
        refine ⟨δ, hδ_pos, hδ_lt, fun z hz hzΩ => ?_⟩
        have hz_gt_r : r < ‖z - e q‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hz.2
        have hz_le_rd : ‖z - e q‖ ≤ r + δ := by simpa [mem_closedBall, dist_eq_norm] using hz.1
        have hz_in_D3 : z ∈ closedBall (e q) r₃ \ {e q} :=
          ⟨(closedBall_subset_closedBall hδ_lt.le) hz.1, fun heq => by rw [heq, sub_self, norm_zero] at hz_gt_r; linarith⟩
        have hu_z : openSetExtension (openSurfacePuncture q) u (e.symm z) ≤ c₀ := by
          have h1 := hu_on_D3 z hz_in_D3
          have hdiv_ge : r / r₃ ≤ ‖z - e q‖ / r₃ := div_le_div_of_nonneg_right hz_gt_r.le (by positivity)
          have hlog_ge : Real.log (r / r₃) ≤ Real.log (‖z - e q‖ / r₃) := Real.log_le_log (by positivity) hdiv_ge
          have hrr3 : r / r₃ = (3 / 2 : ℝ)⁻¹ := by dsimp [r₃]; field_simp [hr.ne']
          rw [hrr3, Real.log_inv] at hlog_ge
          dsimp [c₀]; linarith
        let yz : Ω := ⟨e.symm z, hzΩ⟩
        have hyz_K₂ : yz.1 ∈ K₂ := ⟨z, (closedBall_subset_closedBall (by linarith)).trans (Subset.rfl) hz.1, rfl⟩
        have hL_z : 1 - Real.log (‖z - e q‖ / r) / Real.log 2 ≤ h yz := by
          have h1 := hL_le_h yz
          dsimp only [L] at h1; simp only [hyz_K₂, ↓reduceIte] at h1
          have hey : e yz.1 = z := e.right_inv (hdom2 ((closedBall_subset_closedBall (by linarith)) hz.1))
          rw [hey] at h1
          exact (le_max_left _ _).trans h1
        have hdiv_le : ‖z - e q‖ / r ≤ Real.exp (ε * Real.log 2 / c₀) := by
          have hδ_le : δ ≤ r * (Real.exp (ε * Real.log 2 / c₀) - 1) := min_le_right _ _
          rw [div_le_iff₀ hr]; linarith
        have hlog_le : Real.log (‖z - e q‖ / r) ≤ ε * Real.log 2 / c₀ := by
          calc Real.log (‖z - e q‖ / r)
              ≤ Real.log (Real.exp (ε * Real.log 2 / c₀)) := Real.log_le_log (div_pos (by linarith) hr) hdiv_le
            _ = ε * Real.log 2 / c₀ := Real.log_exp _
        have hmul : c₀ * (Real.log (‖z - e q‖ / r) / Real.log 2) ≤ ε := by
          have h1 : Real.log (‖z - e q‖ / r) / Real.log 2 ≤ ε / c₀ := by
            rw [div_le_iff₀ hlog2_pos]
            have h2 : ε * Real.log 2 / c₀ = ε / c₀ * Real.log 2 := by ring
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
          have h3 : c₀ * (ε / c₀) = ε := by field_simp [hc₀_pos.ne']
          linarith
        change openSetExtension (openSurfacePuncture q) u (e.symm z) - c₀ * h yz - ε ≤ 0
        have hch : c₀ * (1 - Real.log (‖z - e q‖ / r) / Real.log 2) ≤ c₀ * h yz :=
          mul_le_mul_of_nonneg_left hL_z hc₀_pos.le
        linarith
      obtain ⟨δ, hδ_pos, hδ_lt, hv_collar⟩ := hex_δ
      -- Now v ≤ 0 outside the compact subset K_Ω = {y : Ω | y.1 ∈ Ku \ e.symm '' ball (e q) (r + δ)} of Ω!
      let Dδ : Set M := e.symm '' ball (e q) (r + δ)
      have hDδ_open : IsOpen Dδ :=
        e.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans (closedBall_subset_closedBall hδ_lt.le)).trans hdom3)
      have hK₁_sub_Dδ : K₁ ⊆ Dδ := image_mono (closedBall_subset_ball (by linarith))
      let K_M : Set M := Ku \ Dδ
      have hKM_comp : IsCompact K_M := hKu.diff hDδ_open
      have hKM_in_Ω : K_M ⊆ (Ω : Set M) := fun y hy hyK₁ => hy.2 (hK₁_sub_Dδ hyK₁)
      let K_Ω : Set Ω := (Subtype.val : Ω → M) ⁻¹' K_M
      have hKΩ_comp : IsCompact K_Ω :=
        (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKM_in_Ω)).mpr hKM_comp
      have hv_out_KΩ : ∀ y : Ω, y ∉ K_Ω → v y ≤ 0 := by
        intro y hy
        have hy_not_KM : y.1 ∉ Ku \ Dδ := hy
        by_cases hyD : y.1 ∈ Dδ
        · rcases hyD with ⟨z, hz, hzy⟩
          have hz_not_cl : z ∉ closedBall (e q) r := fun hcl => y.2 ⟨z, hcl, hzy⟩
          have hzΩ : e.symm z ∈ (Ω : Set M) := hzy.symm ▸ y.2
          have h1 := hv_collar z ⟨ball_subset_closedBall hz, hz_not_cl⟩ hzΩ
          have hy_eq : (⟨e.symm z, hzΩ⟩ : Ω) = y := Subtype.ext hzy
          rwa [hy_eq] at h1
        · have hyKu : y.1 ∉ Ku := fun h => hy_not_KM ⟨h, hyD⟩
          have hyne : y.1 ≠ q := fun heq => y.2 ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩
          dsimp only [v]
          rw [openSetExtension_val _ _ ⟨y.1, hyne⟩]
          have hh_nn : 0 ≤ h y := by
            have h1 := hL_le_h y
            have h2 : 0 ≤ L y := by dsimp only [L]; split_ifs; exact le_max_right _ _; exact le_refl 0
            exact h2.trans h1
          have hch_nn : 0 ≤ c₀ * h y := mul_nonneg hc₀_pos.le hh_nn
          linarith [hKu_out ⟨y.1, hyne⟩ hyKu]
      have hx_in_KΩ : x ∈ K_Ω := by
        by_contra hnot; linarith [hv_out_KΩ x hnot]
      have hv_sub : ∀ y : Ω, SurfaceSubharmonicAt v y := by
        intro y
        have hyne : y.1 ≠ q := fun heq => y.2 ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩
        let wq : openSurfacePuncture q := ⟨y.1, hyne⟩
        have hu_sub_M : SurfaceSubharmonicAt (openSetExtension (openSurfacePuncture q) u) y.1 := by
          have hemb := (openSurfacePuncture q).isOpen.isOpenEmbedding_subtypeVal
          refine ⟨?_, ?_⟩
          · rw [← hemb.continuousAt_iff (x := wq)]
            exact (hsu wq).1.congr (.of_forall fun z => (openSetExtension_val _ _ z).symm)
          · intro g hg hmax
            have hgw := (surface_harmonic_germ_open_subtype (openSurfacePuncture q) wq g).mp hg
            have hmax1 := (eventually_open_subtype_val (openSurfacePuncture q) wq
              (fun z => openSetExtension (openSurfacePuncture q) u z - g z ≤ openSetExtension (openSurfacePuncture q) u y.1 - g y.1)).mp hmax
            have hmaxw : IsLocalMax (fun z : openSurfacePuncture q => u z - g z.1) wq := by
              filter_upwards [hmax1] with z hz
              rwa [openSetExtension_val _ _ z, openSetExtension_val _ _ wq] at hz
            have hevw := (hsu wq).2 _ hgw hmaxw
            refine (eventually_open_subtype_val (openSurfacePuncture q) wq _).mpr ?_
            filter_upwards [hevw] with z hz
            rwa [openSetExtension_val _ _ z, openSetExtension_val _ _ wq]
        have hu_sub_Ω : SurfaceSubharmonicAt (fun z : Ω => openSetExtension (openSurfacePuncture q) u z.1) y :=
          surface_subharmonic_open_subtype Ω y hu_sub_M
        have hch_harm : SurfaceHarmonicGerm (fun z : Ω => c₀ * h z + ε) y := by
          obtain ⟨F, hF, hFeq⟩ := hh_harm y
          refine ⟨fun z => ((c₀ : ℝ) : ℂ) * F z + (ε : ℂ), (contMDiffAt_const.mul hF).add contMDiffAt_const, ?_⟩
          filter_upwards [hFeq] with z hz
          simp [Complex.add_re, Complex.mul_re, hz]
        exact surface_subharmonic_congr_nhds (.of_forall fun z => by dsimp only [v]; ring)
          (surface_subharmonic_sub_harmonic hu_sub_Ω hch_harm)
      have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv_sub y).1
      obtain ⟨x_max, hx_max_KΩ, hx_max⟩ := hKΩ_comp.exists_isMaxOn ⟨x, hx_in_KΩ⟩ hv_cont.continuousOn
      have hv_max_pos : 0 < v x_max := hvx_pos.trans_le (hx_max hx_in_KΩ)
      have hv_le_max : ∀ y : Ω, v y ≤ v x_max := fun y => by
        by_cases hyK : y ∈ K_Ω
        · exact hx_max hyK
        · exact (hv_out_KΩ y hyK).trans hv_max_pos.le
      let Smax : Set Ω := { y : Ω | v y = v x_max }
      have hS_closed : IsClosed Smax := isClosed_singleton.preimage hv_cont
      have hS_open : IsOpen Smax := by
        rw [isOpen_iff_mem_nhds]
        intro y hy
        have hyv : v y = v x_max := hy
        have hmax_loc : IsLocalMax (fun z => v z - v x_max) y := .of_forall fun z => by
          change v z - v x_max ≤ v y - v x_max; rw [hyv]; linarith [hv_le_max z]
        filter_upwards [(hv_sub y).2 (fun _ => v x_max) (surface_harmonic_const (v x_max) y) hmax_loc] with z hz
        change v z = v x_max; linarith
      have hS_univ : Smax = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x_max, rfl⟩)
      -- Contradiction: Ω is noncompact so there is a point outside compact K_Ω!
      have hex_out : ∃ y : Ω, y ∉ K_Ω := by
        by_contra! hall
        have hall' : (univ : Set Ω) = K_Ω := subset_antisymm (fun y _ => hall y) (subset_univ _)
        exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace Ω)) ⟨hall' ▸ hKΩ_comp⟩
      obtain ⟨y_out, hy_out⟩ := hex_out
      have hv_eq : v y_out = v x_max := by
        have hmem : y_out ∈ Smax := by rw [hS_univ]; exact mem_univ _
        exact hmem
      linarith [hv_out_KΩ y_out hy_out]
    -- Step C: Evaluate on sphere (e q) r₃: α ≤ c₀ * θ ⇒ α ≤ (θ / (1 - θ)) * log (3 / 2)!
    have hα_le : α ≤ c₀ * θ := by
      have hzα_ne : e.symm z_α ≠ q := fun heq => hS3_in_Ω z_α hz_α ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩
      have h1 := hu_le_ch ⟨e.symm z_α, hS3_in_Ω z_α hz_α⟩ hzα_ne
      rw [← openSetExtension_val (openSurfacePuncture q) u ⟨e.symm z_α, hzα_ne⟩] at h1
      have h2 : c₀ * h ⟨e.symm z_α, hS3_in_Ω z_α hz_α⟩ ≤ c₀ * θ :=
        mul_le_mul_of_nonneg_left (hh_le_θ z_α hz_α) hc₀_pos.le
      exact max_le (h1.trans h2) (mul_nonneg hc₀_pos.le hθ_nn)
    have hα_bound : α ≤ (θ / (1 - θ)) * Real.log (3 / 2) := by
      have h1mt : 0 < 1 - θ := by linarith
      have h1 : (1 - θ) * α ≤ θ * Real.log (3 / 2) := by dsimp [c₀] at hα_le; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mt]; linarith
    have hzθ_ne : e.symm z_θ ≠ q := fun heq => hS3_in_Ω z_θ hz_θ ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩
    have hle := hu_le_α_S3 z_θ hz_θ
    rw [openSetExtension_val (openSurfacePuncture q) u ⟨e.symm z_θ, hzθ_ne⟩] at hle
    exact hle.trans hα_bound
  -- Conclude HasPerronGreenFunction M q by perron_green_dichotomy!
  rcases perron_green_dichotomy q with hok | hpar
  · exact hok
  · exfalso
    have hzθ_ne : e.symm z_θ ≠ q := fun heq => hS3_in_Ω z_θ hz_θ ⟨e q, mem_closedBall_self hr.le, (e.left_inv hqs).trans heq.symm⟩
    obtain ⟨u, hu, hgt⟩ := hpar ⟨e.symm z_θ, hzθ_ne⟩ ((θ / (1 - θ)) * Real.log (3 / 2))
    linarith [hbound_at_zθ u hu]

/-! ### 3. Pullback of Hyperbolicity to the Universal Cover -/

/-- If a connected, noncompact, Hausdorff Riemann surface `M` has a finite Perron Green function
at `p₀`, then its smooth complex-analytic universal cover `UniversalCoverSpace M p₀` also has a
finite Perron Green function at `UniversalCoverSpace.base p₀`. -/
theorem hasPerronGreenFunction_universalCover {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [PathConnectedSpace M] [NoncompactSpace M]
    (p₀ : M) (hhyp : HasPerronGreenFunction M p₀) :
    letI := UniversalCoverSpace.topology p₀
    letI := UniversalCoverSpace.t2Space p₀
    letI := UniversalCoverSpace.chartedSpace p₀
    HasPerronGreenFunction (UniversalCoverSpace M p₀) (UniversalCoverSpace.base p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  let _ := UniversalCoverSpace.t2Space p₀
  let _ := UniversalCoverSpace.chartedSpace p₀
  let _ := UniversalCoverSpace.isManifold_complex p₀
  let _ := UniversalCoverSpace.pathConnectedSpace p₀
  let _ := UniversalCoverSpace.noncompactSpace p₀
  obtain ⟨hG_harm, hG_pos, hG_pole, _⟩ := perronGreenFn_properties p₀ hhyp
  let π := UniversalCoverSpace.proj (M := M) (p₀ := p₀)
  let b₀ := UniversalCoverSpace.base p₀
  have hcov : IsCoveringMap π := UniversalCoverSpace.isCoveringMap_proj p₀
  let E : Set (UniversalCoverSpace M p₀) := π ⁻¹' {p₀}
  have hE_closed : IsClosed E := isClosed_singleton.preimage (UniversalCoverSpace.continuous_proj p₀)
  have hE_disc : ∀ q ∈ E, ∃ U ∈ 𝓝 q, U ∩ E = {q} := by
    intro q hq
    obtain ⟨hdisc, V, hpV, hV_open, _, H, hHproj⟩ := hcov p₀
    have hq_pre : q ∈ π ⁻¹' V := by change π q ∈ V; rw [mem_singleton_iff.mp hq]; exact hpV
    let iq := (H ⟨q, hq_pre⟩).2
    let S : Set (π ⁻¹' V) := H ⁻¹' (univ ×ˢ {iq})
    have hS_open_sub : IsOpen S := (isOpen_univ.prod (isOpen_discrete {iq})).preimage H.continuous
    have hpre_open : IsOpen (π ⁻¹' V) := hV_open.preimage (UniversalCoverSpace.continuous_proj p₀)
    let U : Set (UniversalCoverSpace M p₀) := Subtype.val '' S
    have hU_open : IsOpen U := hpre_open.isOpenEmbedding_subtypeVal.isOpenMap S hS_open_sub
    have hqU : q ∈ U := ⟨⟨q, hq_pre⟩, ⟨mem_univ _, rfl⟩, rfl⟩
    refine ⟨U, hU_open.mem_nhds hqU, subset_antisymm ?_ (by rintro _ rfl; exact ⟨hqU, hq⟩)⟩
    rintro w ⟨⟨⟨w', hw'⟩, hw'S, rfl⟩, hwE⟩
    have hw_eq : (H ⟨w', hw'⟩).1 = ⟨p₀, hpV⟩ := Subtype.ext ((hHproj ⟨w', hw'⟩).trans (mem_singleton_iff.mp hwE))
    have hq_eq : (H ⟨q, hq_pre⟩).1 = ⟨p₀, hpV⟩ := Subtype.ext ((hHproj ⟨q, hq_pre⟩).trans (mem_singleton_iff.mp hq))
    have hH_eq : H ⟨w', hw'⟩ = H ⟨q, hq_pre⟩ := Prod.ext (hw_eq.trans hq_eq.symm) hw'S.2
    have hsub_eq := H.injective hH_eq
    exact congrArg Subtype.val hsub_eq
  -- Every u ∈ PerronGreenClass (UniversalCoverSpace M p₀) b₀ satisfies u x ≤ perronGreenFn p₀ (π x) for all x ∉ E!
  have hle_pull : ∀ u ∈ PerronGreenClass (UniversalCoverSpace M p₀) b₀,
      ∀ x (hx : x ∉ E), u ⟨x, fun heq => hx (by change π x = p₀; rw [heq]; rfl)⟩ ≤ perronGreenFn p₀ ⟨π x, hx⟩ := by
    intro u hu
    rcases hu with ⟨hsu, ⟨Ku, hKu, hKu_out⟩, ⟨Cu, hCu⟩⟩
    obtain ⟨CG, hCG⟩ := hG_pole
    let v : UniversalCoverSpace M p₀ → ℝ := fun y =>
      if hy : y ∈ E then 0 else u ⟨y, fun heq => hy (by change π y = p₀; rw [heq]; rfl)⟩ - perronGreenFn p₀ ⟨π y, hy⟩
    have hv_nonpos : ∀ x ∉ E, v x ≤ 0 := by
      apply subharmonic_nonpos_of_compact_support_and_discrete_poles hE_closed hE_disc
      · intro x hxE
        have hxb₀ : x ≠ b₀ := fun heq => hxE (by change π x = p₀; rw [heq]; rfl)
        let wx : openSurfacePuncture b₀ := ⟨x, hxb₀⟩
        -- Pull back harmonic germ of perronGreenFn p₀ along holomorphic covering π!
        have hG_pull : SurfaceHarmonicGerm (fun y => openSetExtension (openSurfacePuncture p₀) (perronGreenFn p₀) (π y)) x := by
          let eM := chartAt ℂ (π x)
          have hxM : π x ∈ eM.source := mem_chart_source ℂ (π x)
          have hgermM : SurfaceHarmonicGerm (openSetExtension (openSurfacePuncture p₀) (perronGreenFn p₀)) (π x) :=
            (surface_harmonic_germ_open_subtype (openSurfacePuncture p₀) ⟨π x, hxE⟩ _).mpr
              (by simpa only [openSetExtension_val] using hG_harm ⟨π x, hxE⟩)
          obtain ⟨F, hF, hFeq⟩ := hgermM
          -- π is holomorphic (chartAt x is literally chartAt (π x) ∘ π!)
          have hπ_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω π x := by
            rw [contMDiffAt_iff]
            refine ⟨(UniversalCoverSpace.continuous_proj p₀).continuousAt, ?_⟩
            let c := chartAt ℂ x
            have hev : (extChartAt 𝓘(ℂ, ℂ) (π x) ∘ π ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) x x)] id := by
              filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ x))] with z hz
              change eM (c.symm z).1 = z
              have hleft := c.right_inv hz
              exact hleft
            exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
          refine ⟨F ∘ π, hF.comp x hπ_hol, (UniversalCoverSpace.continuous_proj p₀).continuousAt.eventually hFeq⟩
        have hu_sub_M : SurfaceSubharmonicAt (openSetExtension (openSurfacePuncture b₀) u) x := by
          have hemb := (openSurfacePuncture b₀).isOpen.isOpenEmbedding_subtypeVal
          refine ⟨?_, ?_⟩
          · rw [← hemb.continuousAt_iff (x := wx)]
            exact (hsu wx).1.congr (.of_forall fun z => (openSetExtension_val _ _ z).symm)
          · intro g hg hmax
            have hgw := (surface_harmonic_germ_open_subtype (openSurfacePuncture b₀) wx g).mp hg
            have hmax1 := (eventually_open_subtype_val (openSurfacePuncture b₀) wx
              (fun z => openSetExtension (openSurfacePuncture b₀) u z - g z ≤ openSetExtension (openSurfacePuncture b₀) u x - g x)).mp hmax
            have hmaxw : IsLocalMax (fun z : openSurfacePuncture b₀ => u z - g z.1) wx := by
              filter_upwards [hmax1] with z hz
              rwa [openSetExtension_val _ _ z, openSetExtension_val _ _ wx] at hz
            have hevw := (hsu wx).2 _ hgw hmaxw
            refine (eventually_open_subtype_val (openSurfacePuncture b₀) wx _).mpr ?_
            filter_upwards [hevw] with z hz
            rwa [openSetExtension_val _ _ z, openSetExtension_val _ _ wx]
        have hev_v : (fun y => openSetExtension (openSurfacePuncture b₀) u y -
            openSetExtension (openSurfacePuncture p₀) (perronGreenFn p₀) (π y)) =ᶠ[𝓝 x] v := by
          filter_upwards [hE_closed.isOpen_compl.mem_nhds hxE] with y hy
          have hyb₀ : y ≠ b₀ := fun heq => hy (by change π y = p₀; rw [heq]; rfl)
          dsimp only [v]; rw [dite_eq_right (fun h => (hy h).elim)]
          rw [openSetExtension_val _ _ ⟨y, hyb₀⟩, openSetExtension_val _ _ ⟨π y, hy⟩]
        exact surface_subharmonic_congr_nhds hev_v (surface_subharmonic_sub_harmonic hu_sub_M hG_pull)
      · exact hKu
      · intro x hxKu hxE
        have hxb₀ : x ≠ b₀ := fun heq => hxE (by change π x = p₀; rw [heq]; rfl)
        dsimp only [v]; rw [dite_eq_right (fun h => (hxE h).elim)]
        linarith [hKu_out ⟨x, hxb₀⟩ hxKu, hG_pos ⟨π x, hxE⟩]
      · intro q hqE
        by_cases hqb : q = b₀
        · subst hqb
          refine ⟨Cu + CG, ?_⟩
          let cb := chartAt ℂ b₀
          let ep := chartAt ℂ p₀
          have hbs : b₀ ∈ cb.source := mem_chart_source ℂ b₀
          have hps : p₀ ∈ ep.source := mem_chart_source ℂ p₀
          -- Chart of b₀ IS literally ep ∘ π, so cb b₀ = ep p₀ and cb y = ep (π y)!
          have hcb_eq : ∀ y, cb y = ep (π y) := fun _ => rfl
          have hcont_cb : Tendsto cb (𝓝[≠] b₀) (𝓝[≠] (ep p₀)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(cb.continuousAt hbs).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (cb.open_source.mem_nhds hbs)] with y hne hys
            exact fun heq => hne ((cb.left_inv hys).symm.trans (congrArg cb.symm heq |>.trans (cb.left_inv hbs)))
          obtain ⟨U, hU, hUE⟩ := hE_disc b₀ hqE
          have hπ_src : π ⁻¹' ep.source ∈ 𝓝 b₀ :=
            (ep.open_source.preimage (UniversalCoverSpace.continuous_proj p₀)).mem_nhds hps
          filter_upwards [hcont_cb.eventually (hCu.and hCG), self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (cb.open_source.mem_nhds hbs),
            mem_nhdsWithin_of_mem_nhds hU,
            mem_nhdsWithin_of_mem_nhds hπ_src] with y ⟨hyu, hyG⟩ hne hys hyU hπy
          have hy_notE : y ∉ E := fun hE => hne (by have : y ∈ U ∩ E := ⟨hyU, hE⟩; rw [hUE] at this; exact this)
          rw [cb.left_inv hys] at hyu
          change |openSetExtension (openSurfacePuncture p₀) (perronGreenFn p₀) (ep.symm (ep (π y))) -
              (-Real.log ‖cb y - ep p₀‖)| ≤ CG at hyG
          rw [ep.left_inv hπy] at hyG
          rw [openSetExtension_val _ _ ⟨y, hne⟩] at hyu
          change u ⟨y, hne⟩ ≤ -Real.log ‖cb y - ep p₀‖ + Cu at hyu
          rw [openSetExtension_val _ _ ⟨π y, hy_notE⟩] at hyG
          dsimp only [v]; rw [dite_eq_right (fun h => (hy_notE h).elim)]
          linarith [(abs_le.mp hyG).1]
        · -- q ∈ E \ {b₀}: u is continuous (hence bounded above!) at q, while G_p ∘ π > 0!
          let wq : openSurfacePuncture b₀ := ⟨q, hqb⟩
          have hu_cont : ContinuousAt (openSetExtension (openSurfacePuncture b₀) u) q := by
            have hemb := (openSurfacePuncture b₀).isOpen.isOpenEmbedding_subtypeVal
            rw [← hemb.continuousAt_iff (x := wq)]
            exact (hsu wq).1.congr (.of_forall fun z => (openSetExtension_val _ _ z).symm)
          refine ⟨max (u wq + 1) 0, ?_⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hu_cont.eventually (gt_mem_nhds (show openSetExtension (openSurfacePuncture b₀) u q < u wq + 1 by rw [openSetExtension_val _ _ wq]; linarith))),
            mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hqb)] with y hyu hyb
          dsimp only [v]
          split_ifs with hyE
          · exact le_max_right _ _
          · rw [openSetExtension_val _ _ ⟨y, hyb⟩] at hyu
            linarith [hG_pos ⟨π y, hyE⟩, le_max_left (u wq + 1) 0]
    intro x hxE
    have h1 := hv_nonpos x hxE
    dsimp only [v] at h1; rw [dite_eq_right (fun h => (hxE h).elim)] at h1
    linarith
  -- Conclude HasPerronGreenFunction on UniversalCoverSpace M p₀ using perron_green_dichotomy!
  rcases perron_green_dichotomy b₀ with hok | hpar
  · exact hok
  · exfalso
    obtain ⟨x₀, hx₀E⟩ := (compl_closed_discrete_isConnected hE_closed hE_disc).nonempty
    have hx₀_ne : x₀ ≠ b₀ := fun heq => hx₀E (by change π x₀ = p₀; rw [heq]; rfl)
    obtain ⟨u, hu, hgt⟩ := hpar ⟨x₀, hx₀_ne⟩ (perronGreenFn p₀ ⟨π x₀, hx₀E⟩)
    linarith [hle_pull u hu x₀ hx₀E]

end TwoAxisHelicoid.Paper
end
