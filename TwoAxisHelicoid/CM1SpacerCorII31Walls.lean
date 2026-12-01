import TwoAxisHelicoid.CM1FermiOutwardCrosscut
import TwoAxisHelicoid.CM1CircleFermiCurve
import TwoAxisHelicoid.SpacerCorII31

/-!
# Node H5 Part 1: Horizontal Barrier Wall Builder on a Crosscut Band (`CM1SpacerCorII31Walls`)

Assembles `CM1FermiOutwardCrosscut`, `CM1CircleFermiCurve`, and `CM1F6StripData` into the
unconditional horizontal barrier wall builder for CM I Corollary II.3.1-R1:

1. `cm1_multigraph_local_open_map`: at every point `w₀ ∈ almostFlatLogRegion r₂ R₂ α N` of a
   horizontal `AlmostFlatMultigraph` on `barrierRegularLocus Q`, `w ↦ (Ψ w : ℂ)` is a local open
   diffeomorphism (`HasStrictFDerivAt.toOpenPartialHomeomorph`), so open subsets of the log region
   map to open subsets of `ℂ`.
2. `cm1_spacer_strip_and_escape`: aligns an arbitrary-angle horizontal `AlmostFlatMultigraph`
   `mg_g` onto `[-π, (2 m_sub - 1) π]` by a `2π k_start` phase shift (zero horizontal rotation,
   preserving `x₁ = F · 0`!) and glues an escape continuum `K ⊆ closedBall 0 1 ∩ {|Π| ≤ r_E}` from
   `Ψ_g w_η` to `φ_s (r_E, 0)`.
3. `cm1_crosscut_circle_normal_curve`: translates `cm1_circle_arclength_normal_curve_full` so that
   `s ∈ [0, 32 π m₁ ρ]` lies in `[2π kM, 2π kP]`, `s ∈ (a, b)` bijects onto `(2π iL + π, 2π iR - π)`,
   `k_g ∈ [1/(2ρ), 2/ρ]`, and normal geodesics enter `W = Σ(iL, iR)` for `t > 0` and
   `outside C_big` for `t < 0`.
4. `cm1_wall_common_point_in_strip`: tracks the short outward Fermi ray (`t₀ < 2 Ω₁ ρ`) inside `W`
   to prove `Ψ_w w₀ = Ψ_g w_g` for some `w_g` strictly inside the crosscut band.
5. `cm1_wall_height_bound_from_anchor`: integrates `|∇ u_w| ≤ ε_w` across the 2-valued wall to
   verify `|u_w w| ≤ 4 exp w.re` for `cm1_regraph_2valued_wall_wide`.
6. `cm1_spacer_horizontal_wall_from_band`: produces a wide horizontal barrier wall `(Ψ_h, u_h, α₁)`
   on `(R₂ / 4, 2 ω R₂)` (covering both `2π`-halves `α₁` and `α₁ + π` with slope `≤ spacerDeltaW`)
   matching a sheet of `Ψ_g` strictly inside a chosen sub-band `[k_band, k_band + B_w)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric MeasureTheory InnerProductSpace Topology
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Local open map property of a horizontal `AlmostFlatMultigraph` on `barrierRegularLocus Q` -/

/-- At every `w₀ ∈ almostFlatLogRegion r₁ r₂ α N` of a horizontal `AlmostFlatMultigraph` on
`barrierRegularLocus Q`, the map `w ↦ (Ψ w : ℂ)` has invertible Fréchet derivative and therefore
maps any open subset `V ⊆ almostFlatLogRegion r₁ r₂ α N` to an open subset of `ℂ`. -/
theorem cm1_multigraph_isOpen_image
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ : ℂ → barrierRegularLocus Q} {u : ℂ → ℝ} {r₁ r₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_sub : V ⊆ almostFlatLogRegion r₁ r₂ α N) :
    IsOpen ((fun w => (Ψ w : ℂ)) '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w₀, hw₀, rfl⟩
  have hw₀_reg : w₀ ∈ almostFlatLogRegion r₁ r₂ α N := hV_sub hw₀
  let g_log : ℂ → ℂ := fun w => (Ψ w : ℂ)
  have hg_sm : ContDiffAt ℝ ∞ g_log w₀ := cm1_regularLocus_param_contDiffAt hQ mg hw₀_reg
  let pr : ℂ → ℂ := fun z => spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))
  have hpr_sm : ContDiffAt ℝ ∞ pr (g_log w₀) := by
    obtain ⟨_, O, hO_open, hO_sub, hQ_sm⟩ := hQ
    have hz_in : g_log w₀ ∈ O := hO_sub (ball_subset_closedBall (barrierRegularLocus_inside Q (Ψ w₀).2))
    have hQ_at : ContDiffAt ℝ ∞ (fun z : ℂ => (Q z : 𝔼)) (g_log w₀) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiff_subtype_val.comp_contMDiffOn hQ_sm).contMDiffAt (hO_open.mem_nhds hz_in))
    have hproj_clm : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => spatialGraphProjection 0 1 p) := by
      have h : (fun p : Fin 3 → ℝ => spatialGraphProjection 0 1 p) =
          ⇑(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) I)) := by
        funext p; apply Complex.ext <;> simp [spatialGraphProjection]
      rw [h]
      exact ContinuousLinearMap.contDiff _
    exact (hproj_clm.comp surfaceCartesianEquiv.contDiff).contDiffAt.comp (g_log w₀) hQ_at
  have hcomp_ev : (pr ∘ g_log) =ᶠ[𝓝 w₀] Complex.exp := by
    filter_upwards [(isOpen_almostFlatLogRegion r₁ r₂ α N).mem_nhds hw₀_reg] with w hw
    have hg : regularLocusCartesian Q (Ψ w) = logarithmicGraph u w := by simpa using mg.graph w hw
    change spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ w)) = Complex.exp w
    rw [hg]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hfd_comp : fderiv ℝ pr (g_log w₀) ∘L fderiv ℝ g_log w₀ = fderiv ℝ Complex.exp w₀ := by
    have h1 := (hpr_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀ (hg_sm.differentiableAt (by simp)).hasFDerivAt
    rw [← h1.fderiv, hcomp_ev.fderiv_eq]
  have hinj_fd : Function.Injective (fderiv ℝ g_log w₀) := by
    intro v₁ v₂ hv
    have h1 : fderiv ℝ Complex.exp w₀ v₁ = fderiv ℝ Complex.exp w₀ v₂ := by
      rw [← hfd_comp]; simp [hv]
    have hev : ∀ v : ℂ, fderiv ℝ Complex.exp w₀ v = Complex.exp w₀ * v := fun v => by
      have hd := (Complex.hasDerivAt_exp w₀).hasFDerivAt.restrictScalars ℝ
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd.fderiv
      simpa [mul_comm] using this
    rw [hev v₁, hev v₂] at h1
    exact mul_left_cancel₀ (Complex.exp_ne_zero w₀) h1
  have hbij_fd : Function.Bijective (fderiv ℝ g_log w₀) :=
    ⟨hinj_fd, LinearMap.injective_iff_surjective.mp hinj_fd⟩
  let L_equiv : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ g_log w₀).toLinearMap hbij_fd).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g_log (L_equiv : ℂ →L[ℝ] ℂ) w₀ := by
    have hL_eq : (L_equiv : ℂ →L[ℝ] ℂ) = fderiv ℝ g_log w₀ := by ext v; rfl
    rw [hL_eq]
    exact hg_sm.hasStrictFDerivAt (by simp)
  let e := hstrict.toOpenPartialHomeomorph g_log
  have hw₀_e : w₀ ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hopen_img : IsOpen (e '' (V ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hV_open.inter e.open_source) inter_subset_right
  have hmem_img : g_log w₀ ∈ e '' (V ∩ e.source) :=
    ⟨w₀, ⟨hw₀, hw₀_e⟩, hstrict.toOpenPartialHomeomorph_coe ▸ rfl⟩
  have hsub_img : e '' (V ∩ e.source) ⊆ g_log '' V := by
    rintro _ ⟨w, ⟨hwV, _⟩, rfl⟩
    exact ⟨w, hwV, hstrict.toOpenPartialHomeomorph_coe ▸ rfl⟩
  exact Filter.mem_of_superset (hopen_img.mem_nhds hmem_img) hsub_img

/-! ## 2. Aligned parameter-disk strip and escape continuum gluing -/

/-- Glues an escape continuum `K ⊆ closedBall 0 1 ∩ {|Π| ≤ r_E}` starting at `Ψ_g w_η`
(`w_η ∈ almostFlatLogRegion r₂ r_E α m₀`) along the radial segment to `r_E` and the circular arc
at `r = r_E` to reach `φ_s (r_E, 0) = Ψ_g (log r_E + 2π k_start * I)`, and constructs the
`2π k_start`-shifted `param_disk_minp_strip` over `[r_E, R₂'] × [-π, (2 m_sub - 1) π]`. -/
theorem cm1_spacer_strip_and_escape
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₂ r_E R₂ R₂' α : ℝ} {m₀ m_sub : ℕ} {τ₁ : ℝ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hinj : InjOn Ψ_g (almostFlatLogRegion r₂ R₂ α m₀))
    (hr₂ : 0 < r₂) (hrE_lo : r₂ < r_E) (hrE_hi : r_E < R₂') (hR₂'_lt : R₂' < R₂)
    {k_start : ℤ} (hm_sub : 1 ≤ m_sub)
    (hk_lo : α < 2 * Real.pi * (k_start : ℝ) - Real.pi)
    (hk_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi < α + 2 * Real.pi * (m₀ : ℝ))
    {Near : Set ℂ} {w_η : ℂ} (hw_η : w_η ∈ almostFlatLogRegion r₂ r_E α m₀)
    {K : Set ℂ} (hK_conn : IsPreconnected K) (hK_start : (Ψ_g w_η : ℂ) ∈ K)
    {e : ℂ} (he_K : e ∈ K)
    (hK_sub : K ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r_E})
    (hK_near : K ∩ sphere (0 : ℂ) 1 ⊆ Near) :
    let φ_s : ℝ × ℝ → ℂ := fun x =>
      (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
    param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φ_s r_E R₂'
      (-Real.pi) ((2 * (m_sub : ℝ) - 1) * Real.pi) ∧
    ∃ K_ext : Set ℂ, IsPreconnected K_ext ∧ φ_s (r_E, 0) ∈ K_ext ∧ e ∈ K_ext ∧
      K_ext ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧
        ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r_E} ∧
      K_ext ∩ sphere (0 : ℂ) 1 ⊆ Near := by
  intro φ_s
  have hrE_pos : 0 < r_E := hr₂.trans hrE_lo
  -- Shifted multigraph via `cm1_multigraph_shift_two_pi mg_g (-k_start)` (zero horizontal rotation!).
  have hmg_sh := cm1_multigraph_shift_two_pi mg_g (-k_start)
  let Ψ_sh : ℂ → barrierRegularLocus Q := fun w => Ψ_g (w - ((-k_start : ℤ) : ℂ) * logarithmicGraphStep)
  have hsh_eq : ∀ w : ℂ, w - ((-k_start : ℤ) : ℂ) * logarithmicGraphStep =
      w + ((2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I := fun w => by
    unfold logarithmicGraphStep; push_cast; ring
  have hα_eq : α + ((-k_start : ℤ) : ℝ) * (2 * Real.pi) = α - 2 * Real.pi * (k_start : ℝ) := by
    push_cast; ring
  have hinj_sh : InjOn Ψ_sh (almostFlatLogRegion r₂ R₂ (α + ((-k_start : ℤ) : ℝ) * (2 * Real.pi)) m₀) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmem : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + ((-k_start : ℤ) : ℝ) * (2 * Real.pi)) m₀,
        w - ((-k_start : ℤ) : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun w hw => by
      rw [hsh_eq w]
      refine ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
           linarith [hw.2.2.1, hα_eq],
        by simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
           linarith [hw.2.2.2, hα_eq]⟩
    have h1 := hinj (hmem w₁ hw₁) (hmem w₂ hw₂) heq
    exact sub_left_inj.mp h1
  have hφ_eq : φ_s = fun x : ℝ × ℝ => (Ψ_sh ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) : ℂ) := by
    ext x; dsimp only [φ_s, Ψ_sh]; rw [hsh_eq]; congr 2; push_cast; ring
  have hstrip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φ_s r_E R₂'
      (-Real.pi) ((2 * (m_sub : ℝ) - 1) * Real.pi) := by
    rw [hφ_eq]
    have hmsubR : (1 : ℝ) ≤ (m_sub : ℝ) := by exact_mod_cast hm_sub
    exact cm1_horizontal_multigraph_to_strip hQ hmg_sh hinj_sh hr₂ hrE_lo hrE_hi hR₂'_lt
      (by linarith [hα_eq]) (by nlinarith [Real.pi_pos, hmsubR]) (by linarith [hα_eq])
  -- Glue radial segment `w_η → log r_E + w_η.im * I` and circular arc `log r_E + w_η.im * I → φ_s (r_E, 0)`.
  let seg_r : Set ℂ := (fun t : ℝ => (Ψ_g ((t : ℂ) + (w_η.im : ℂ) * I) : ℂ)) '' Icc w_η.re (Real.log r_E)
  let seg_θ : Set ℂ := (fun θ : ℝ => (Ψ_g ((Real.log r_E : ℂ) + (θ : ℂ) * I) : ℂ)) ''
    uIcc w_η.im (2 * Real.pi * (k_start : ℝ))
  have hreg_r : MapsTo (fun t : ℝ => (t : ℂ) + (w_η.im : ℂ) * I) (Icc w_η.re (Real.log r_E))
      (almostFlatLogRegion r₂ R₂ α m₀) := fun t ht =>
    ⟨by simpa using lt_of_lt_of_le hw_η.1 ht.1,
     by simpa using lt_of_le_of_lt ht.2 (Real.log_lt_log hrE_pos (hrE_hi.trans hR₂'_lt)),
     by simpa using hw_η.2.2.1, by simpa using hw_η.2.2.2⟩
  have hθ_in_α : 2 * Real.pi * (k_start : ℝ) ∈ Ioo α (α + 2 * Real.pi * (m₀ : ℝ)) := by
    have hmsubR : (1 : ℝ) ≤ (m_sub : ℝ) := by exact_mod_cast hm_sub
    exact ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hmsubR]⟩
  have hreg_θ : MapsTo (fun θ : ℝ => (Real.log r_E : ℂ) + (θ : ℂ) * I)
      (uIcc w_η.im (2 * Real.pi * (k_start : ℝ))) (almostFlatLogRegion r₂ R₂ α m₀) := fun θ hθ =>
    ⟨by simpa using Real.log_lt_log hr₂ hrE_lo,
     by simpa using Real.log_lt_log hrE_pos (hrE_hi.trans hR₂'_lt),
     by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact lt_of_lt_of_le (lt_min hw_η.2.2.1 hθ_in_α.1) hθ.1,
     by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact lt_of_le_of_lt hθ.2 (max_lt hw_η.2.2.2 hθ_in_α.2)⟩
  have hcont_r : ContinuousOn (fun t : ℝ => (Ψ_g ((t : ℂ) + (w_η.im : ℂ) * I) : ℂ)) (Icc w_η.re (Real.log r_E)) :=
    continuous_subtype_val.comp_continuousOn
      (mg_g.continuous.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hreg_r)
  have hcont_θ : ContinuousOn (fun θ : ℝ => (Ψ_g ((Real.log r_E : ℂ) + (θ : ℂ) * I) : ℂ))
      (uIcc w_η.im (2 * Real.pi * (k_start : ℝ))) :=
    continuous_subtype_val.comp_continuousOn
      (mg_g.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hreg_θ)
  have hconn_r : IsPreconnected seg_r := isPreconnected_Icc.image _ hcont_r
  have hconn_θ : IsPreconnected seg_θ := isPreconnected_uIcc.image _ hcont_θ
  have hw_re_eq : (w_η.re : ℂ) + (w_η.im : ℂ) * I = w_η := by apply Complex.ext <;> simp
  have hmid_r : (Ψ_g w_η : ℂ) ∈ seg_r :=
    ⟨w_η.re, left_mem_Icc.mpr hw_η.2.1.le, by dsimp only; rw [hw_re_eq]⟩
  have hmid_r2 : (Ψ_g ((Real.log r_E : ℂ) + (w_η.im : ℂ) * I) : ℂ) ∈ seg_r :=
    ⟨Real.log r_E, right_mem_Icc.mpr hw_η.2.1.le, rfl⟩
  have hmid_θ1 : (Ψ_g ((Real.log r_E : ℂ) + (w_η.im : ℂ) * I) : ℂ) ∈ seg_θ :=
    ⟨w_η.im, left_mem_uIcc, rfl⟩
  have hmid_θ2 : φ_s (r_E, 0) ∈ seg_θ :=
    ⟨2 * Real.pi * (k_start : ℝ), right_mem_uIcc, by simp [φ_s]⟩
  let K_ext : Set ℂ := (K ∪ seg_r) ∪ seg_θ
  have hKext_conn : IsPreconnected K_ext :=
    (hK_conn.union' ⟨_, hK_start, hmid_r⟩ hconn_r).union' ⟨_, Or.inr hmid_r2, hmid_θ1⟩ hconn_θ
  have hseg_ball : ∀ z ∈ seg_r ∪ seg_θ, z ∈ ball (0 : ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r_E := by
    rintro z (⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · refine ⟨barrierRegularLocus_inside Q (Ψ_g _).2, ?_⟩
      have hg : regularLocusCartesian Q (Ψ_g ((t : ℂ) + (w_η.im : ℂ) * I)) =
          logarithmicGraph u_g ((t : ℂ) + (w_η.im : ℂ) * I) := by simpa using mg_g.graph _ (hreg_r ht)
      change ‖spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ_g _))‖ ≤ r_E
      rw [hg]
      have hp : spatialGraphProjection 0 1 (logarithmicGraph u_g ((t : ℂ) + (w_η.im : ℂ) * I)) =
          Complex.exp ((t : ℂ) + (w_η.im : ℂ) * I) := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [hp, Complex.norm_exp]
      simpa using (Real.exp_le_exp.mpr ht.2).trans_eq (Real.exp_log hrE_pos)
    · refine ⟨barrierRegularLocus_inside Q (Ψ_g _).2, ?_⟩
      have hg : regularLocusCartesian Q (Ψ_g ((Real.log r_E : ℂ) + (θ : ℂ) * I)) =
          logarithmicGraph u_g ((Real.log r_E : ℂ) + (θ : ℂ) * I) := by simpa using mg_g.graph _ (hreg_θ hθ)
      change ‖spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ_g _))‖ ≤ r_E
      rw [hg]
      have hp : spatialGraphProjection 0 1 (logarithmicGraph u_g ((Real.log r_E : ℂ) + (θ : ℂ) * I)) =
          Complex.exp ((Real.log r_E : ℂ) + (θ : ℂ) * I) := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [hp, Complex.norm_exp]
      simp [Real.exp_log hrE_pos]
  refine ⟨hstrip, K_ext, hKext_conn, Or.inr hmid_θ2, Or.inl (Or.inl he_K), ?_, ?_⟩
  · rintro z ((hzK | hzr) | hzθ)
    · exact hK_sub hzK
    · exact ⟨ball_subset_closedBall (hseg_ball z (Or.inl hzr)).1, (hseg_ball z (Or.inl hzr)).2⟩
    · exact ⟨ball_subset_closedBall (hseg_ball z (Or.inr hzθ)).1, (hseg_ball z (Or.inr hzθ)).2⟩
  · rintro z ⟨(hzK | hzr) | hzθ, hzS⟩
    · exact hK_near ⟨hzK, hzS⟩
    · exfalso; have h1 := mem_ball_zero_iff.mp (hseg_ball z (Or.inl hzr)).1
      rw [mem_sphere_zero_iff_norm.mp hzS] at h1; exact lt_irrefl _ h1
    · exfalso; have h1 := mem_ball_zero_iff.mp (hseg_ball z (Or.inr hzθ)).1
      rw [mem_sphere_zero_iff_norm.mp hzS] at h1; exact lt_irrefl _ h1

/-! ## 3. Shifted circle normal curve feeding directly into `cm1_f6_corII123_on_crosscut_region` -/

/-- Translation invariance of `AlmostFlatNormalCurve` and `almostFlatGeodesicCurvature`. -/
private theorem cm1_normal_curve_shift
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M} {Y : M → Fin 3 → ℝ}
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) (s₀ : ℝ) :
    AlmostFlatNormalCurve g (fun s => ν (s + s₀)) ∧
    ∀ s, almostFlatGeodesicCurvature Y (fun τ => ν (τ + s₀)) s =
      almostFlatGeodesicCurvature Y ν (s + s₀) := by
  have hvel : ∀ s, almostFlatCurveVelocity (fun τ => ν (τ + s₀)) s = almostFlatCurveVelocity ν (s + s₀) := by
    intro s
    unfold almostFlatCurveVelocity
    have hcomp := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ)) (I'' := 𝓘(ℝ,ℂ)) s
      (((contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))).comp curve.smooth).mdifferentiable (by simp) (s + s₀))
      (mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add (differentiableAt_const s₀)))
    have h1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (ν (s + s₀)).proj => L (1 : ℝ)) hcomp
    have hadd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun τ : ℝ => τ + s₀) s (1 : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]; exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) ((hasFDerivAt_id s).add_const s₀).fderiv
    refine h1.trans ?_
    exact congrArg (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (ν τ).proj) (s + s₀)) hadd
  refine ⟨⟨curve.smooth.comp (contMDiff_id.add contMDiff_const),
    fun s => by rw [hvel s]; exact curve.speed (s + s₀),
    fun s => curve.unit (s + s₀),
    fun s => by rw [hvel s]; exact curve.normal (s + s₀)⟩, ?_⟩
  intro s
  unfold almostFlatGeodesicCurvature
  have hd1 : deriv (fun τ => Y (ν (τ + s₀)).proj) = fun τ => deriv (fun r => Y (ν r).proj) (τ + s₀) :=
    funext fun τ => deriv_comp_add_const (fun r => Y (ν r).proj) s₀ τ
  rw [hd1, deriv_comp_add_const (deriv (fun r => Y (ν r).proj)) s₀ s]

/-- Side-entry helper at a single point `p = φ_s (ρ, θ)` (`θ ∈ (2π iL + π, 2π iR - π)`) with
strictly positive outward radial pushforward component. Factored out to keep heartbeats low. -/
private theorem cm1_crosscut_circle_side_entry
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (regularLocusCartesian Q))
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₂ r_E R₂ R₂' ρ α τ₁ : ℝ} {m₀ m_sub : ℕ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hr₂ : 0 < r₂) (hρ_lo : r₂ < ρ / 3) (hR₂'_lt : R₂' < R₂) {k_start : ℤ}
    {θη : ℝ} {K_ext Near : Set ℂ} {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ}
    {α_arc : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting (fun w => surfaceCartesianEquiv (Q w : 𝔼))
      (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
      r_E R₂' ρ m_sub θη K_ext Near e σ z θ' α_arc)
    {iL iR : ℤ} (low : 0 ≤ iL) (hLR : iL < iR) (high : iR ≤ (m_sub : ℤ) - 1)
    (hk_lo : α < 2 * Real.pi * (k_start : ℝ) - Real.pi)
    (hk_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi < α + 2 * Real.pi * (m₀ : ℝ))
    {p : barrierRegularLocus Q} {v : TangentSpace 𝓘(ℝ,ℂ) p} {θ : ℝ}
    (hθ_lo : 2 * Real.pi * (iL : ℝ) + Real.pi < θ) (hθ_hi : θ < 2 * Real.pi * (iR : ℝ) - Real.pi)
    (hp_eq : (p : ℂ) = (Ψ_g ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
    (hrad_pos : 0 < (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ regularLocusCartesian Q) p v).ofLp 0 * Real.cos θ +
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ regularLocusCartesian Q) p v).ofLp 1 * Real.sin θ) :
    let φ_s : ℝ × ℝ → ℂ := fun x =>
      (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
    ∃ δ₀ > (0 : ℝ),
      (∀ t ∈ Ioo 0 δ₀,
        t • v ∈ Exponential.expDomain (barrierRegularMetric hQ) p ∧
        (Exponential.expMap (barrierRegularMetric hQ) p (t • v)).1 ∈
          param_disk_minp_inside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR) ∧
        (Exponential.expMap (barrierRegularMetric hQ) p (t • v)).1 ∈
          φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi))) ∧
      (∀ t ∈ Ioo (-δ₀) 0,
        t • v ∈ Exponential.expDomain (barrierRegularMetric hQ) p ∧
        (Exponential.expMap (barrierRegularMetric hQ) p (t • v)).1 ∈
          param_disk_minp_outside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR)) := by
  intro φ_s
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  set ε_s : ℝ := min (min (Real.pi / 4) ((ρ - r_E) / 2)) (min ((R₂' - ρ) / 2) (min (ρ / 2)
    (min (θ - (2 * Real.pi * (iL : ℝ) + Real.pi)) ((2 * Real.pi * (iR : ℝ) - Real.pi) - θ))))
  have hεs_pos : 0 < ε_s := lt_min (lt_min (by positivity) (by linarith [H.inner, H.strip.pos]))
    (lt_min (by linarith [H.outer]) (lt_min (half_pos ρpos) (lt_min (by linarith) (by linarith))))
  have hsides := param_disk_cross_region_sides H low hLR high hθ_lo.le hθ_hi.le hεs_pos
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith [hpi]))
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [H.inner, H.strip.pos]))
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [H.outer]))
  let V_rect : Set ℂ := {w : ℂ | (Real.log (ρ - ε_s) < w.re ∧ w.re < Real.log (ρ + ε_s)) ∧
    (θ - ε_s + 2 * Real.pi * (k_start : ℝ) < w.im ∧ w.im < θ + ε_s + 2 * Real.pi * (k_start : ℝ))}
  have hρε_pos : 0 < ρ - ε_s := by
    have : ε_s ≤ ρ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hVrect_open : IsOpen V_rect :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  have hVrect_sub : V_rect ⊆ almostFlatLogRegion r₂ R₂ α m₀ := by
    intro w hw
    have hρε_gt : r₂ < ρ - ε_s := by
      have h4 : ε_s ≤ ρ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hρ_lo]
    have hρε_lt : ρ + ε_s < R₂ := by
      have h1 : ε_s ≤ (R₂' - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [H.outer, hR₂'_lt]
    have him_lo : α < θ - ε_s + 2 * Real.pi * (k_start : ℝ) := by
      have h1 : ε_s ≤ θ - (2 * Real.pi * (iL : ℝ) + Real.pi) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast low
      nlinarith only [h1, hk_lo, hiL0, hpi]
    have him_hi : θ + ε_s + 2 * Real.pi * (k_start : ℝ) < α + 2 * Real.pi * (m₀ : ℝ) := by
      have h1 : ε_s ≤ (2 * Real.pi * (iR : ℝ) - Real.pi) - θ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hiR : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast high
      nlinarith only [h1, hk_hi, hiR, hpi]
    exact ⟨(Real.log_lt_log hr₂ hρε_gt).trans hw.1.1, hw.1.2.trans (Real.log_lt_log (by positivity) hρε_lt),
      him_lo.trans hw.2.1, hw.2.2.trans him_hi⟩
  have hopen_img : IsOpen ((fun w => (Ψ_g w : ℂ)) '' V_rect) :=
    cm1_multigraph_isOpen_image hQ mg_g hVrect_open hVrect_sub
  have hw0_in : (Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I ∈ V_rect :=
    ⟨⟨by simpa using Real.log_lt_log hρε_pos (by linarith),
      by simpa using Real.log_lt_log ρpos (by linarith)⟩,
     ⟨by simp; linarith, by simp; linarith⟩⟩
  have hmem_img : (p : ℂ) ∈ (fun w => (Ψ_g w : ℂ)) '' V_rect := ⟨_, hw0_in, hp_eq.symm⟩
  have hdom0 : (0 : ℝ) • v ∈ Exponential.expDomain (barrierRegularMetric hQ) p := by
    rw [zero_smul]; exact Exponential.zero_mem_expDomain _ _
  have hopen_dom : IsOpen {t : ℝ | t • v ∈ Exponential.expDomain (barrierRegularMetric hQ) p} :=
    (Exponential.isOpen_expDomain (barrierRegularMetric hQ) p).preimage (continuous_id.smul continuous_const)
  let γ_e : ℝ → barrierRegularLocus Q := fun t => Exponential.expMap (barrierRegularMetric hQ) p (t • v)
  let ν_c : ℝ → TangentBundle 𝓘(ℝ,ℂ) (barrierRegularLocus Q) := fun _ => TotalSpace.mk' ℂ p v
  have hγe_sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ_e 0 := by
    have hz : polarParameterCLM (0, 0) ∈ almostFlatFermiChartDomain (barrierRegularMetric hQ) ν_c := by
      rw [almost_flat_fermi_chart_mem_domain_iff]; exact hdom0
    exact almost_flat_fermi_chart_ray_smooth (barrierRegularMetric hQ) contMDiff_const hz
  have hγe_0 : γ_e 0 = p := by dsimp only [γ_e]; rw [zero_smul, Exponential.expMap_zero]
  have hγe_vel : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_e 0 : ℝ →L[ℝ] ℂ) 1 = v :=
    radialCurve_launch_velocity (barrierRegularMetric hQ) p v
  let Y_e : ℝ → SurfaceEuclideanSpace := fun t => coordinateToEuclidean (regularLocusCartesian Q (γ_e t))
  have hYe_diff : DifferentiableAt ℝ Y_e 0 :=
    (((coordinateToEuclidean.contDiff.contMDiff.comp smooth).mdifferentiable (by simp) (γ_e 0)).comp 0
      (hγe_sm.mdifferentiableAt (by simp))).differentiableAt
  have hYe_deriv : deriv Y_e 0 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ regularLocusCartesian Q) p v := by
    have h1 : deriv Y_e 0 = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
        ((coordinateToEuclidean ∘ regularLocusCartesian Q) ∘ γ_e) 0 (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]; rfl
    have hcomp := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace)) 0
      ((coordinateToEuclidean.contDiff.contMDiff.comp smooth).mdifferentiable (by simp) (γ_e 0))
      (hγe_sm.mdifferentiableAt (by simp))
    have h2 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
        ((coordinateToEuclidean ∘ regularLocusCartesian Q) ∘ γ_e) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ regularLocusCartesian Q) (γ_e 0)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_e 0 (1 : ℝ)) :=
      congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L (1 : ℝ)) hcomp
    have h3 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ regularLocusCartesian Q) (γ_e 0)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_e 0 (1 : ℝ)) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ regularLocusCartesian Q) p v := by
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ regularLocusCartesian Q) (γ_e 0)
        ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_e 0 : ℝ →L[ℝ] ℂ) 1) = _
      rw [hγe_vel, hγe_0]
    exact h1.trans (h2.trans h3)
  let rsq : ℝ → ℝ := fun t => (Y_e t).ofLp 0 ^ 2 + (Y_e t).ofLp 1 ^ 2
  have hYe0_eq : (Y_e 0).ofLp 0 = ρ * Real.cos θ ∧ (Y_e 0).ofLp 1 = ρ * Real.sin θ := by
    have h1 : regularLocusCartesian Q (γ_e 0) =
        logarithmicGraph u_g ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) := by
      rw [hγe_0, show p = Ψ_g ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) from Subtype.ext hp_eq]
      simpa using mg_g.graph _ (hVrect_sub hw0_in)
    have hexp : Complex.exp ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) =
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      rw [show (Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I =
        (Real.log ρ : ℂ) + (θ : ℂ) * I + (k_start : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log ρpos]
    change (coordinateToEuclidean (regularLocusCartesian Q (γ_e 0))).ofLp 0 = _ ∧
      (coordinateToEuclidean (regularLocusCartesian Q (γ_e 0))).ofLp 1 = _
    rw [h1]; simp only [coordinateToEuclidean_apply, logarithmicGraph, hexp, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  have hrsq_0 : rsq 0 = ρ ^ 2 := by
    dsimp only [rsq]; rw [hYe0_eq.1, hYe0_eq.2]; nlinarith [Real.cos_sq_add_sin_sq θ]
  have hrsq_deriv : HasDerivAt rsq
      (2 * ρ * ((deriv Y_e 0).ofLp 0 * Real.cos θ + (deriv Y_e 0).ofLp 1 * Real.sin θ)) 0 := by
    let p0 : SurfaceEuclideanSpace →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
    let p1 : SurfaceEuclideanSpace →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    have hd0 : HasDerivAt (fun t => (Y_e t).ofLp 0) ((deriv Y_e 0).ofLp 0) 0 :=
      p0.hasFDerivAt.comp_hasDerivAt 0 hYe_diff.hasDerivAt
    have hd1 : HasDerivAt (fun t => (Y_e t).ofLp 1) ((deriv Y_e 0).ofLp 1) 0 :=
      p1.hasFDerivAt.comp_hasDerivAt 0 hYe_diff.hasDerivAt
    have hsum : HasDerivAt rsq
        (((2 : ℕ) : ℝ) * (Y_e 0).ofLp 0 ^ (2 - 1) * (deriv Y_e 0).ofLp 0 +
          ((2 : ℕ) : ℝ) * (Y_e 0).ofLp 1 ^ (2 - 1) * (deriv Y_e 0).ofLp 1) 0 :=
      (hd0.pow 2).add (hd1.pow 2)
    have heq : ((2 : ℕ) : ℝ) * (Y_e 0).ofLp 0 ^ (2 - 1) * (deriv Y_e 0).ofLp 0 +
        ((2 : ℕ) : ℝ) * (Y_e 0).ofLp 1 ^ (2 - 1) * (deriv Y_e 0).ofLp 1 =
        2 * ρ * ((deriv Y_e 0).ofLp 0 * Real.cos θ + (deriv Y_e 0).ofLp 1 * Real.sin θ) := by
      rw [hYe0_eq.1, hYe0_eq.2]; norm_num; ring
    rwa [heq] at hsum
  have hrsq_pos_d : 0 < 2 * ρ * ((deriv Y_e 0).ofLp 0 * Real.cos θ + (deriv Y_e 0).ofLp 1 * Real.sin θ) := by
    rw [hYe_deriv]; exact mul_pos (by positivity) hrad_pos
  have hev_dom : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ Exponential.expDomain (barrierRegularMetric hQ) p :=
    hopen_dom.mem_nhds hdom0
  have hev_img : ∀ᶠ t in 𝓝 (0 : ℝ), (γ_e t).1 ∈ (fun w => (Ψ_g w : ℂ)) '' V_rect :=
    (continuous_subtype_val.continuousAt.comp hγe_sm.continuousAt).eventually
      (by change (fun w => (Ψ_g w : ℂ)) '' V_rect ∈ 𝓝 (γ_e 0).1; rw [hγe_0]; exact hopen_img.mem_nhds hmem_img)
  have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), rsq 0 < rsq t := by
    filter_upwards [hrsq_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hrsq_pos_d),
      self_mem_nhdsWithin] with t ht htp
    have hpos : 0 < t⁻¹ * (rsq t - rsq 0) := by simpa [smul_eq_mul] using ht
    linarith [(mul_pos_iff_of_pos_left (inv_pos.mpr htp)).mp hpos]
  have hev_lt : ∀ᶠ t in 𝓝[<] (0 : ℝ), rsq t < rsq 0 := by
    filter_upwards [hrsq_deriv.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hrsq_pos_d),
      self_mem_nhdsWithin] with t ht htn
    have hpos : 0 < t⁻¹ * (rsq t - rsq 0) := by simpa [smul_eq_mul] using ht
    have hneg_inv : t⁻¹ < 0 := inv_lt_zero.mpr htn
    nlinarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (hev_dom.and hev_img)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), ?_, ?_⟩
  · intro t ht
    have hball1 : t ∈ ball (0 : ℝ) δ₁ := mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _))
    have hball2 : t ∈ ball (0 : ℝ) δ₂ := mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hdom_t, ⟨w, hwV, hw_eq⟩⟩ := hδ₁ hball1
    have hgt_t : ρ ^ 2 < rsq t := hrsq_0 ▸ hδ₂ ⟨hball2, ht.1⟩
    have hr_eq : rsq t = Real.exp w.re ^ 2 := by
      have hg : regularLocusCartesian Q (γ_e t) = logarithmicGraph u_g w := by
        rw [show γ_e t = Ψ_g w from Subtype.ext hw_eq.symm]; simpa using mg_g.graph w (hVrect_sub hwV)
      dsimp only [rsq, Y_e]; rw [hg]
      simp only [coordinateToEuclidean_apply, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]
    have hrad_gt : ρ < Real.exp w.re := by rw [hr_eq] at hgt_t; exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hgt_t
    have hrad_lt : Real.exp w.re < ρ + ε_s := by
      have h1 := Real.exp_lt_exp.mpr hwV.1.2; rwa [Real.exp_log (by positivity)] at h1
    have hφw : φ_s (Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)) = (γ_e t).1 := by
      dsimp only [φ_s]; rw [Real.log_exp, sub_add_cancel]
      have heqw : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
      rw [heqw]; exact hw_eq
    refine ⟨hdom_t, ?_, ?_⟩
    · rw [← hφw]
      exact hsides.2.2.2 ⟨(Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)),
        ⟨⟨hrad_gt, hrad_lt⟩, ⟨by linarith [hwV.2.1], by linarith [hwV.2.2]⟩⟩, rfl⟩
    · have hε_R₂' : ε_s ≤ (R₂' - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_L : ε_s ≤ θ - (2 * Real.pi * (iL : ℝ) + Real.pi) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hε_R : ε_s ≤ (2 * Real.pi * (iR : ℝ) - Real.pi) - θ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact ⟨(Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)),
        ⟨⟨hrad_gt, by linarith [hrad_lt, hε_R₂', H.outer]⟩,
         ⟨by linarith [hwV.2.1, hε_L], by linarith [hwV.2.2, hε_R]⟩⟩, hφw⟩
  · intro t ht
    have hball1 : t ∈ ball (0 : ℝ) δ₁ := mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_neg ht.2]; linarith [ht.1, min_le_left δ₁ (min δ₂ δ₃)])
    have hball3 : t ∈ ball (0 : ℝ) δ₃ := mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_neg ht.2]
      linarith [ht.1, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)])
    obtain ⟨hdom_t, ⟨w, hwV, hw_eq⟩⟩ := hδ₁ hball1
    have hlt_t : rsq t < ρ ^ 2 := hrsq_0 ▸ hδ₃ ⟨hball3, ht.2⟩
    have hr_eq : rsq t = Real.exp w.re ^ 2 := by
      have hg : regularLocusCartesian Q (γ_e t) = logarithmicGraph u_g w := by
        rw [show γ_e t = Ψ_g w from Subtype.ext hw_eq.symm]; simpa using mg_g.graph w (hVrect_sub hwV)
      dsimp only [rsq, Y_e]; rw [hg]
      simp only [coordinateToEuclidean_apply, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]
    have hrad_lt : Real.exp w.re < ρ := by rw [hr_eq] at hlt_t; exact lt_of_pow_lt_pow_left₀ 2 ρpos.le hlt_t
    have hrad_gt : ρ - ε_s < Real.exp w.re := by
      have h1 := Real.exp_lt_exp.mpr hwV.1.1; rwa [Real.exp_log hρε_pos] at h1
    have hφw : φ_s (Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)) = (γ_e t).1 := by
      dsimp only [φ_s]; rw [Real.log_exp, sub_add_cancel]
      have heqw : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
      rw [heqw]; exact hw_eq
    refine ⟨hdom_t, ?_⟩; rw [← hφw]
    exact hsides.2.2.1 ⟨(Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)),
      ⟨⟨hrad_gt, hrad_lt⟩, ⟨by linarith [hwV.2.1], by linarith [hwV.2.2]⟩⟩, rfl⟩

/-- Builds a translated circle `AlmostFlatNormalCurve` satisfying ALL curve, range, curvature,
and radial side-entry hypotheses of `cm1_f6_corII123_on_crosscut_region`. -/
theorem cm1_crosscut_circle_normal_curve
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
    {γU : freeLoop U} {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₂ r_E R₂ R₂' ρ α τ₁ : ℝ} {m₀ m_sub m₁ : ℕ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hτ0 : 0 ≤ τ₁) (hτ : τ₁ ≤ 1 / 1000)
    (hr₂ : 0 < r₂) (hρ_lo : r₂ < ρ / 3) (hρ_hi : 3 * ρ < R₂) (hR₂'_lt : R₂' < R₂)
    (hm₁ : 0 < m₁) {k_start : ℤ}
    {θη : ℝ} {K_ext Near : Set ℂ} {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ}
    {α_arc : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting (fun w => surfaceCartesianEquiv (Q w : 𝔼))
      (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
      r_E R₂' ρ m_sub θη K_ext Near e σ z θ' α_arc)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 2 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (hMP : kM + 16 * (m₁ : ℤ) + 1 ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m_sub : ℤ) - 1)
    (hk_lo : α < 2 * Real.pi * (k_start : ℝ) - Real.pi)
    (hk_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi < α + 2 * Real.pi * (m₀ : ℝ)) :
    let φ_s : ℝ × ℝ → ℂ := fun x =>
      (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
    ∃ (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (barrierRegularLocus Q)) (a b : ℝ),
      AlmostFlatNormalCurve (barrierRegularMetric hQ) ν ∧
      a < b ∧ a < 0 ∧ 32 * Real.pi * (m₁ : ℝ) * ρ < b ∧
      InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b) ∧
      (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
        φ_s '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) ∧
      (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆
        φ_s '' ({ρ} ×ˢ Icc (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) ∧
      (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
        ∃ θ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP), ((ν s).proj : ℂ) = φ_s (ρ, θ)) ∧
      (∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s) ∧
      (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
        1 / (2 * ρ) ≤ almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ∧
          almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ≤ 2 / ρ) ∧
      (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ), ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
        t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          param_disk_minp_inside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR) ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi))) ∧
      (∀ s ∈ Ioo a b, ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo (-δ₀) 0,
        t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          param_disk_minp_outside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR)) := by
  intro φ_s
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hLR : iL < iR := by omega
  obtain ⟨smooth, isometric, reg, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  set θ₀ : ℝ := 2 * Real.pi * ((iL + k_start : ℤ) : ℝ) + Real.pi
  set T_ang : ℝ := 2 * Real.pi * ((iR - iL : ℤ) : ℝ) - 2 * Real.pi
  have hT_pos : 0 < T_ang := by
    have h2 : (2 : ℝ) ≤ ((iR - iL : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ iR - iL by omega)
    dsimp only [T_ang]; nlinarith only [h2, hpi]
  have hθ_lo : α + 2 < θ₀ := by
    have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast low
    dsimp only [θ₀]; push_cast; nlinarith only [hk_lo, hiL0, hpi3]
  have hθ_hi : θ₀ + T_ang + 2 < α + 2 * Real.pi * (m₀ : ℝ) := by
    have hiR : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast high
    dsimp only [θ₀, T_ang]; push_cast; nlinarith only [hk_hi, hiR, hpi3]
  obtain ⟨ν₀, τ_arc, s_end, hcurve₀, _, hτ_strict, hτ_cont, hτ0, hτend, hspeed, hseg₀, hcurv₀, hrad₀⟩ :=
    cm1_circle_arclength_normal_curve_full (barrierRegularMetric hQ) smooth isometric reg mg_g
      hτ0 hτ hr₂ hρ_lo hρ_hi hT_pos hθ_lo hθ_hi
  have hs_end_pos : 0 < s_end := by
    by_contra hle; push Not at hle
    have := hτ_strict.monotone hle; rw [hτ0, hτend] at this; linarith
  -- Locate `s_kM, s_kP ∈ (0, s_end)` with `τ_arc s_kM = 2π(kM - iL) - π` and `τ_arc s_kP = 2π(kP - iL) - π`.
  set tM : ℝ := 2 * Real.pi * ((kM - iL : ℤ) : ℝ) - Real.pi
  set tP : ℝ := 2 * Real.pi * ((kP - iL : ℤ) : ℝ) - Real.pi
  have htM_mem : tM ∈ Ioo (0 : ℝ) T_ang := by
    have h1 : (2 : ℝ) ≤ ((kM - iL : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ kM - iL by omega)
    have h2 : ((kM - iL : ℤ) : ℝ) + 2 ≤ ((iR - iL : ℤ) : ℝ) := by exact_mod_cast (show kM - iL + 2 ≤ iR - iL by omega)
    dsimp only [tM, T_ang]; exact ⟨by nlinarith only [h1, hpi], by nlinarith only [h2, hpi]⟩
  have htP_mem : tP ∈ Ioo (0 : ℝ) T_ang := by
    have h1 : (2 : ℝ) ≤ ((kP - iL : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ kP - iL by omega)
    have h2 : ((kP - iL : ℤ) : ℝ) + 2 ≤ ((iR - iL : ℤ) : ℝ) := by exact_mod_cast (show kP - iL + 2 ≤ iR - iL by omega)
    dsimp only [tP, T_ang]; exact ⟨by nlinarith only [h1, hpi], by nlinarith only [h2, hpi]⟩
  have hivt := intermediate_value_Icc hs_end_pos.le hτ_cont.continuousOn
  rw [hτ0, hτend] at hivt
  obtain ⟨sM, hsM_Icc, hsM_eq⟩ := hivt (Ioo_subset_Icc_self htM_mem)
  obtain ⟨sP, hsP_Icc, hsP_eq⟩ := hivt (Ioo_subset_Icc_self htP_mem)
  have hsM_pos : 0 < sM := by
    rcases hsM_Icc.1.eq_or_lt with rfl | hlt
    · exfalso; rw [hτ0] at hsM_eq; linarith [htM_mem.1]
    · exact hlt
  have hsP_lt : sP < s_end := by
    rcases hsP_Icc.2.eq_or_lt with rfl | hlt
    · exfalso; rw [hτend] at hsP_eq; linarith [htP_mem.2]
    · exact hlt
  have htMP : 32 * Real.pi * (m₁ : ℝ) < tP - tM := by
    have h1 : 16 * (m₁ : ℝ) + 1 ≤ ((kP - kM : ℤ) : ℝ) := by exact_mod_cast (show 16 * (m₁ : ℤ) + 1 ≤ kP - kM by omega)
    have h2 : ((kP - iL : ℤ) : ℝ) - ((kM - iL : ℤ) : ℝ) = ((kP - kM : ℤ) : ℝ) := by push_cast; ring
    dsimp only [tP, tM]; nlinarith only [h1, h2, hpi]
  have hsM_lt_sP : sM < sP := by
    by_contra hle; push Not at hle
    have := hτ_strict.monotone hle; rw [hsM_eq, hsP_eq] at this
    have hm1 : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
    nlinarith only [this, htMP, hpi, hm1]
  have hL_lt_gap : 32 * Real.pi * (m₁ : ℝ) * ρ < sP - sM := by
    have hsp := (hspeed sM sP hsM_Icc.1 hsM_lt_sP.le hsP_Icc.2).1
    rw [hsM_eq, hsP_eq] at hsp
    nlinarith only [hsp, htMP, ρpos]
  let ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (barrierRegularLocus Q) := fun s => ν₀ (s + sM)
  set a : ℝ := -sM
  set b : ℝ := s_end - sM
  obtain ⟨hcurve, hcurv_shift⟩ := cm1_normal_curve_shift (Y := regularLocusCartesian Q) hcurve₀ sM
  have hseg_φ : ∀ s ∈ Icc a b,
      ((ν s).proj : ℂ) = φ_s (ρ, 2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM)) := by
    intro s hs
    have hs' : s + sM ∈ Icc (0 : ℝ) s_end := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := congrArg Subtype.val (hseg₀ (s + sM) hs')
    dsimp only [ν, φ_s]; rw [h1]; congr 2; dsimp only [θ₀]; push_cast; ring
  have hrange_Ioo : (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
      φ_s '' ({ρ} ×ˢ Ioo (2 * Real.pi * (iL : ℝ) + Real.pi) (2 * Real.pi * (iR : ℝ) - Real.pi)) := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : s + sM ∈ Ioo (0 : ℝ) s_end := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨(ρ, 2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM)),
        ⟨mem_singleton ρ, ?_, ?_⟩, (hseg_φ s (Ioo_subset_Icc_self hs)).symm⟩
      · have hgt := hτ_strict hs'.1; rw [hτ0] at hgt; linarith
      · have hlt := hτ_strict hs'.2; rw [hτend] at hlt; dsimp only [T_ang] at hlt; push_cast at hlt; linarith
    · rintro ⟨⟨r', θ⟩, ⟨hr', hθ1, hθ2⟩, rfl⟩
      rw [mem_singleton_iff] at hr'; subst hr'
      set t : ℝ := θ - (2 * Real.pi * (iL : ℝ) + Real.pi)
      have ht_Ioo : t ∈ Ioo (0 : ℝ) T_ang := by
        dsimp only [t, T_ang]; push_cast; exact ⟨by linarith, by linarith⟩
      obtain ⟨s', hs'_Icc, hs'_eq⟩ := hivt (Ioo_subset_Icc_self ht_Ioo)
      have hs'_Ioo : s' ∈ Ioo (0 : ℝ) s_end := by
        refine ⟨?_, ?_⟩
        · rcases hs'_Icc.1.eq_or_lt with h0 | hlt
          · exfalso; rw [← h0, hτ0] at hs'_eq; linarith [ht_Ioo.1]
          · exact hlt
        · rcases hs'_Icc.2.eq_or_lt with he | hlt
          · exfalso; rw [he, hτend] at hs'_eq; linarith [ht_Ioo.2]
          · exact hlt
      refine ⟨s' - sM, ⟨by linarith [hs'_Ioo.1], by linarith [hs'_Ioo.2]⟩, ?_⟩
      dsimp only
      rw [hseg_φ (s' - sM) ⟨by linarith [hs'_Ioo.1], by linarith [hs'_Ioo.2]⟩, sub_add_cancel, hs'_eq]
      congr 1; exact Prod.ext rfl (by dsimp only [t]; ring)
  -- Radial side entry lemma for ANY `s ∈ Ioo a b`, delegating to `cm1_crosscut_circle_side_entry`!
  have hside : ∀ s ∈ Ioo a b, ∃ δ₀ > (0 : ℝ),
      (∀ t ∈ Ioo 0 δ₀,
        t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          param_disk_minp_inside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR) ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi))) ∧
      (∀ t ∈ Ioo (-δ₀) 0,
        t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
        (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
          param_disk_minp_outside (param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR)) := by
    intro s hs
    have hs' : s + sM ∈ Ioo (0 : ℝ) s_end := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    set θ : ℝ := 2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM)
    have hθ_lo' : 2 * Real.pi * (iL : ℝ) + Real.pi < θ := by
      have hgt := hτ_strict hs'.1; rw [hτ0] at hgt; dsimp only [θ]; linarith
    have hθ_hi' : θ < 2 * Real.pi * (iR : ℝ) - Real.pi := by
      have hlt := hτ_strict hs'.2; rw [hτend] at hlt; dsimp only [θ, T_ang] at *; push_cast at hlt; linarith
    have hrad_pos : 0 < (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ regularLocusCartesian Q) (ν s).proj (ν s).snd).ofLp 0 * Real.cos θ +
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ regularLocusCartesian Q) (ν s).proj (ν s).snd).ofLp 1 * Real.sin θ := by
      have hrad := hrad₀ (s + sM) (Ioo_subset_Icc_self hs')
      have hcos : Real.cos (θ₀ + τ_arc (s + sM)) = Real.cos θ := by
        rw [show θ₀ + τ_arc (s + sM) = θ + (k_start : ℤ) * (2 * Real.pi) by dsimp only [θ, θ₀]; push_cast; ring]
        exact Real.cos_add_int_mul_two_pi θ k_start
      have hsin : Real.sin (θ₀ + τ_arc (s + sM)) = Real.sin θ := by
        rw [show θ₀ + τ_arc (s + sM) = θ + (k_start : ℤ) * (2 * Real.pi) by dsimp only [θ, θ₀]; push_cast; ring]
        exact Real.sin_add_int_mul_two_pi θ k_start
      rwa [hcos, hsin] at hrad
    exact cm1_crosscut_circle_side_entry hQ smooth mg_g hr₂ hρ_lo hR₂'_lt H low hLR high hk_lo hk_hi
      hθ_lo' hθ_hi' (hseg_φ s (Ioo_subset_Icc_self hs)) hrad_pos
  refine ⟨ν, a, b, hcurve, by linarith [hs_end_pos], by linarith [hsM_pos],
    by linarith [hL_lt_gap, hsP_lt], ?_, hrange_Ioo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `InjOn` on `Icc a b`
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    rw [hseg_φ s₁ hs₁, hseg_φ s₂ hs₂] at heq
    have hdom : ∀ s ∈ Icc a b, (ρ, 2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM)) ∈
        Icc r_E R₂' ×ˢ Icc (-Real.pi) ((2 * (m_sub : ℝ) - 1) * Real.pi) := fun s hs => by
      have hs' : s + sM ∈ Icc (0 : ℝ) s_end := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 := hτ_strict.monotone hs'.1; rw [hτ0] at h1
      have h2 := hτ_strict.monotone hs'.2; rw [hτend] at h2
      have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast low
      have hiR : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast high
      dsimp only [T_ang] at h2; push_cast at h2
      exact ⟨⟨by linarith [H.inner, H.strip.pos], H.outer.le⟩,
        ⟨by nlinarith only [h1, hiL0, hpi], by nlinarith only [h2, hiR, hpi]⟩⟩
    have hpair := H.strip.inj (hdom s₁ hs₁) (hdom s₂ hs₂) heq
    have hτeq : τ_arc (s₁ + sM) = τ_arc (s₂ + sM) := by
      have h2 := congrArg Prod.snd hpair; linarith
    have := hτ_strict.injective hτeq
    linarith
  · -- `Icc` subset
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s + sM ∈ Icc (0 : ℝ) s_end := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hτ_strict.monotone hs'.1; rw [hτ0] at h1
    have h2 := hτ_strict.monotone hs'.2; rw [hτend] at h2
    dsimp only [T_ang] at h2; push_cast at h2
    exact ⟨(ρ, 2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM)),
      ⟨mem_singleton ρ, by linarith, by linarith⟩, (hseg_φ s hs).symm⟩
  · -- `Icc 0 (32 π m₁ ρ)` lies in `[2π kM, 2π kP]`
    intro s hs
    have hs_ab : s ∈ Icc a b := ⟨by linarith [hs.1, hsM_pos], by linarith [hs.2, hL_lt_gap, hsP_lt]⟩
    have h1 := hτ_strict.monotone (show sM ≤ s + sM by linarith [hs.1])
    have h2 := hτ_strict.monotone (show s + sM ≤ sP by linarith [hs.2, hL_lt_gap])
    rw [hsM_eq] at h1; rw [hsP_eq] at h2
    dsimp only [tM, tP] at h1 h2; push_cast at h1 h2
    exact ⟨2 * Real.pi * (iL : ℝ) + Real.pi + τ_arc (s + sM),
      ⟨by linarith, by linarith⟩, hseg_φ s hs_ab⟩
  · -- `0 < k_g` on `Ioo a b`
    intro s hs
    rw [hcurv_shift s]
    have hge := (hcurv₀ (s + sM) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
    exact lt_of_lt_of_le (by positivity) hge
  · -- `1/(2ρ) ≤ k_g ≤ 2/ρ` on `[0, 32 π m₁ ρ]`
    intro s hs
    rw [hcurv_shift s]
    exact hcurv₀ (s + sM) ⟨by linarith [hs.1, hsM_pos], by linarith [hs.2, hL_lt_gap, hsP_lt]⟩
  · -- `hpos_inW` on `[0, 32 π m₁ ρ]`
    intro s hs
    obtain ⟨δ₀, hδ₀, hpos, _⟩ := hside s ⟨by linarith [hs.1, hsM_pos], by linarith [hs.2, hL_lt_gap, hsP_lt]⟩
    exact ⟨δ₀, hδ₀, hpos⟩
  · -- `hneg_outside` on `Ioo a b`
    intro s hs
    obtain ⟨δ₀, hδ₀, _, hneg⟩ := hside s hs
    exact ⟨δ₀, hδ₀, hneg⟩

/-! ## 4. Common parameter point on the short outward Fermi ray (`t₀ < 2 Ω₁ ρ`) -/

/-- Along an outward curve `γ : [0, t₀] → closedBall 0 1` starting at `φ_s (ρ, θ₀)`
(`θ₀ ∈ [2π kM, 2π kP]`), running inside `W = Σ(iL, iR)` on `(0, t₀]`, entering
`φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2π iL + π) (2π iR - π))` for small `t > 0`, and having Euclidean
variation at most `t₀`, if `2 * ρ + t₀ < R₂'` and `t₀ < 2 * (M - 1) * ρ`, then `γ t₀` lies
inside `φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2π iL + π) (2π iR - π))`! -/
theorem cm1_short_outward_ray_stays_in_strip
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₂ r_E R₂ R₂' ρ α τ₁ : ℝ} {m₀ m_sub : ℕ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hr₂ : 0 < r₂) (hrE_lo : r₂ < r_E) (hR₂'_lt : R₂' < R₂) {k_start : ℤ}
    (hk_lo : α < 2 * Real.pi * (k_start : ℝ) - Real.pi)
    (hk_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi < α + 2 * Real.pi * (m₀ : ℝ))
    {θη : ℝ} {K_ext Near : Set ℂ} {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ}
    {α_arc : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting (fun w => surfaceCartesianEquiv (Q w : 𝔼))
      (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
      r_E R₂' ρ m_sub θη K_ext Near e σ z θ' α_arc)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 2 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m_sub : ℤ) - 1)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    (h0_norm : ‖coordinateToEuclidean (surfaceCartesianEquiv (Q (Ψ_g ((Real.log ρ : ℂ) +
      ((θ₀ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ) : 𝔼))‖ ≤ 2 * ρ)
    {γ : ℝ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hγ_cont : ContinuousOn γ (Icc 0 t₀))
    (hγ0 : γ 0 = (Ψ_g ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
    (hγ_inW : ∀ τ ∈ Ioc 0 t₀,
      γ τ ∈ param_disk_minp_inside (param_disk_cross_loop
        (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ))
        ρ σ θ' α_arc iL iR))
    (hγ_enter : ∃ δ > (0 : ℝ), δ < t₀ ∧ ∀ τ ∈ Ioc 0 δ,
      γ τ ∈ (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)) ''
        (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
    (hγ_var : eVariationOn (fun τ => coordinateToEuclidean (surfaceCartesianEquiv (Q (γ τ) : 𝔼))) (Icc 0 t₀) ≤
      ENNReal.ofReal t₀)
    (ht₀_R₂' : 2 * ρ + t₀ < R₂') (ht₀_M : t₀ < 2 * ((M : ℝ) - 1) * ρ) :
    γ t₀ ∈ (fun x : ℝ × ℝ => (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)) ''
      (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) := by
  let F : ℂ → Fin 3 → ℝ := fun w => surfaceCartesianEquiv (Q w : 𝔼)
  let φ_s : ℝ × ℝ → ℂ := fun x =>
    (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
  let B_open : Set (ℝ × ℝ) := Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * (iL : ℝ) + Real.pi) (2 * Real.pi * (iR : ℝ) - Real.pi)
  let B_closed : Set (ℝ × ℝ) := Icc ρ R₂' ×ˢ Icc (2 * Real.pi * (iL : ℝ) + Real.pi) (2 * Real.pi * (iR : ℝ) - Real.pi)
  let U_strip : Set ℂ := φ_s '' B_open
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hLR : iL < iR := by omega
  have hL1 : iL ≤ (m_sub : ℤ) - 1 := by omega
  have hR0' : (0 : ℤ) ≤ iR := by omega
  have hBclosed_box : B_closed ⊆ Icc r_E R₂' ×ˢ Icc (-Real.pi) ((2 * (m_sub : ℝ) - 1) * Real.pi) := by
    rintro ⟨r, θ⟩ ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩
    have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast low
    have hiR : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast high
    exact ⟨⟨by linarith [H.inner, H.strip.pos], hr2⟩, ⟨by nlinarith only [hθ1, hiL0, hpi], by nlinarith only [hθ2, hiR, hpi]⟩⟩
  have hU_open : IsOpen U_strip := by
    let V_log : Set ℂ := {w : ℂ | (Real.log ρ < w.re ∧ w.re < Real.log R₂') ∧
      (2 * Real.pi * (iL : ℝ) + Real.pi + 2 * Real.pi * (k_start : ℝ) < w.im ∧
      w.im < 2 * Real.pi * (iR : ℝ) - Real.pi + 2 * Real.pi * (k_start : ℝ))}
    have hV_open : IsOpen V_log :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
    have hV_sub : V_log ⊆ almostFlatLogRegion r₂ R₂ α m₀ := by
      intro w hw
      have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast low
      have hiR : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast high
      exact ⟨(Real.log_lt_log hr₂ (by linarith [H.inner, H.strip.pos, hrE_lo])).trans hw.1.1,
        hw.1.2.trans (Real.log_lt_log (by linarith [H.outer, ρpos]) hR₂'_lt),
        by nlinarith only [hw.2.1, hk_lo, hiL0, hpi],
        by nlinarith only [hw.2.2, hk_hi, hiR, hpi]⟩
    have hEq : U_strip = (fun w => (Ψ_g w : ℂ)) '' V_log := by
      ext z; constructor
      · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
        exact ⟨(Real.log r : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I,
          ⟨⟨by simpa using Real.log_lt_log ρpos hr1,
            by simpa using Real.log_lt_log (ρpos.trans hr1) hr2⟩,
           ⟨by simp; linarith, by simp; linarith⟩⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hr1 : ρ < Real.exp w.re := by have := Real.exp_lt_exp.mpr hw.1.1; rwa [Real.exp_log ρpos] at this
        have hr2 : Real.exp w.re < R₂' := by have := Real.exp_lt_exp.mpr hw.1.2; rwa [Real.exp_log (ρpos.trans H.outer)] at this
        refine ⟨(Real.exp w.re, w.im - 2 * Real.pi * (k_start : ℝ)),
          ⟨⟨hr1, hr2⟩, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩, ?_⟩
        dsimp only [φ_s]; rw [Real.log_exp, sub_add_cancel]
        have heqw : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
        rw [heqw]
    rw [hEq]; exact cm1_multigraph_isOpen_image hQ mg_g hV_open hV_sub
  by_contra hnot
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_in⟩ := hγ_enter
  let S_out : Set ℝ := Icc δ t₀ ∩ γ ⁻¹' U_stripᶜ
  have hSout_ne : S_out.Nonempty := ⟨t₀, ⟨hδ_lt.le, le_rfl⟩, hnot⟩
  have hSout_cl : IsClosed S_out := by
    have h1 : S_out = Icc δ t₀ ∩ (Icc 0 t₀ ∩ γ ⁻¹' U_stripᶜ) := by
      ext τ; exact ⟨fun h => ⟨h.1, ⟨⟨hδ_pos.le.trans h.1.1, h.1.2⟩, h.2⟩⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h1]
    exact isClosed_Icc.inter (hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc hU_open.isClosed_compl)
  have hSout_bdd : BddBelow S_out := ⟨δ, fun _ h => h.1.1⟩
  set τ_e : ℝ := sInf S_out
  have hτe_mem : τ_e ∈ S_out := hSout_cl.csInf_mem hSout_ne hSout_bdd
  have hτe_gtδ : δ < τ_e := by
    rcases hτe_mem.1.1.eq_or_lt with hEq | hlt
    · exfalso; exact hτe_mem.2 (hEq ▸ hδ_in δ ⟨hδ_pos, le_rfl⟩)
    · exact hlt
  have hτe_pos : 0 < τ_e := hδ_pos.trans hτe_gtδ
  have hall_U : ∀ τ ∈ Ioo 0 τ_e, γ τ ∈ U_strip := by
    intro τ hτ
    by_cases hle : τ ≤ δ
    · exact hδ_in τ ⟨hτ.1, hle⟩
    · by_contra hn
      have := csInf_le hSout_bdd ⟨⟨not_le.mp hle |>.le, hτ.2.le.trans hτe_mem.1.2⟩, hn⟩
      linarith [hτ.2]
  have hBclosed_comp : IsCompact (φ_s '' B_closed) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (H.strip.cont.mono hBclosed_box)
  have hγ_Bclosed : ∀ τ ∈ Icc 0 τ_e, γ τ ∈ φ_s '' B_closed := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h0 | hgt
    · rw [← h0, hγ0]
      have hθL : 2 * Real.pi * (iL : ℝ) + Real.pi ≤ θ₀ := by
        have h1 : (iL : ℝ) + 1 ≤ (kM : ℝ) := by exact_mod_cast (show iL + 1 ≤ kM by omega)
        nlinarith only [h1, hθ₀.1, hpi]
      have hθR : θ₀ ≤ 2 * Real.pi * (iR : ℝ) - Real.pi := by
        have h1 : (kP : ℝ) + 1 ≤ (iR : ℝ) := by exact_mod_cast (show kP + 1 ≤ iR by omega)
        nlinarith only [h1, hθ₀.2, hpi]
      exact ⟨(ρ, θ₀), ⟨⟨le_rfl, H.outer.le⟩, ⟨hθL, hθR⟩⟩, rfl⟩
    · rcases hτ.2.eq_or_lt with hte | hlt
      · rw [hte]
        have hcont_at : ContinuousWithinAt γ (Iio τ_e) τ_e :=
          (hγ_cont τ_e ⟨hτe_pos.le, hτe_mem.1.2⟩).mono_of_mem_nhdsWithin (by
            filter_upwards [Ioo_mem_nhdsLT hτe_pos] with s hs
            exact ⟨hs.1.le, hs.2.le.trans hτe_mem.1.2⟩)
        refine hBclosed_comp.isClosed.mem_of_tendsto hcont_at ?_
        filter_upwards [Ioo_mem_nhdsLT hτe_pos] with s hs
        obtain ⟨x, hx, hxeq⟩ := hall_U s hs
        exact ⟨x, ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩, hxeq⟩
      · obtain ⟨x, hx, hxeq⟩ := hall_U τ ⟨hgt, hlt⟩
        exact ⟨x, ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩, hxeq⟩
  obtain ⟨⟨r_e, θ_e⟩, ⟨⟨hre1, hre2⟩, ⟨hθe1, hθe2⟩⟩, hγe_eq⟩ := hγ_Bclosed τ_e (right_mem_Icc.mpr hτe_pos.le)
  -- Rule out `r_e = ρ` (`W` is disjoint from `C_big`), `r_e = R₂'` (`2ρ + t₀ < R₂'`), and `θ_e ∈ endpoints` (oscillation).
  have hre_gt : ρ < r_e := by
    rcases hre1.eq_or_lt with heq | hlt
    · exfalso
      dsimp only at heq
      have hCbig : γ τ_e ∈ param_disk_cross_loop φ_s ρ σ θ' α_arc iL iR := by
        rw [← hγe_eq, ← heq]
        have hθL := (H.thetaBounds low hL1).2.1
        have hθR := (H.thetaBounds hR0' high).1
        exact param_disk_cross_mem_loop.mpr (Or.inr (Or.inl ⟨(ρ, θ_e),
          ⟨mem_singleton ρ, by linarith, by linarith⟩, rfl⟩))
      exact param_disk_minp_inside_not_mem (hγ_inW τ_e ⟨hτe_pos, hτe_mem.1.2⟩) hCbig
    · exact hlt
  have hre_lt : r_e < R₂' := by
    rcases hre2.eq_or_lt with heq | hlt
    · exfalso
      dsimp only at heq
      have hed := (eVariationOn.edist_le (fun τ => coordinateToEuclidean (F (γ τ)))
        (left_mem_Icc.mpr ht₀.le) ⟨hτe_pos.le, hτe_mem.1.2⟩).trans hγ_var
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ht₀.le] at hed
      have htri := norm_sub_norm_le (coordinateToEuclidean (F (γ τ_e))) (coordinateToEuclidean (F (γ 0)))
      rw [← dist_eq_norm, dist_comm] at htri
      have h0_norm' : ‖coordinateToEuclidean (F (γ 0))‖ ≤ 2 * ρ := by
        dsimp only [F]; rw [hγ0]; exact h0_norm
      have hrad : R₂' ≤ ‖coordinateToEuclidean (F (γ τ_e))‖ := by
        have h1 : ‖spatialGraphProjection 0 1 (F (γ τ_e))‖ = R₂' := by
          rw [← hγe_eq, param_disk_minp_strip_radius H.strip (hBclosed_box ⟨⟨hre1, hre2⟩, ⟨hθe1, hθe2⟩⟩), heq]
        rw [← h1]
        exact horizontal_complex_projection_norm_le (F (γ τ_e))
      linarith
    · exact hlt
  -- So `θ_e = 2π iL + π` or `θ_e = 2π iR - π`! Extract continuous `(r(τ), θ(τ))` via compact homeomorphism `φ_s`.
  have hθe_bd : θ_e = 2 * Real.pi * (iL : ℝ) + Real.pi ∨ θ_e = 2 * Real.pi * (iR : ℝ) - Real.pi := by
    by_contra hneither; push Not at hneither
    exact hτe_mem.2 ⟨(r_e, θ_e), ⟨⟨hre_gt, hre_lt⟩,
      ⟨lt_of_le_of_ne hθe1 (Ne.symm hneither.1), lt_of_le_of_ne hθe2 hneither.2⟩⟩, hγe_eq⟩
  -- Build continuous inverse `x_of : [0, τ_e] → B_closed` using compactness of `B_closed`.
  have hbij : ∀ τ ∈ Icc 0 τ_e, ∃ x ∈ B_closed, φ_s x = γ τ := fun τ hτ => hγ_Bclosed τ hτ
  let x_of : ℝ → ℝ × ℝ := fun τ => if h : τ ∈ Icc 0 τ_e then Classical.choose (hbij τ h) else (ρ, θ₀)
  have hx_mem : ∀ τ ∈ Icc 0 τ_e, x_of τ ∈ B_closed := fun τ hτ => by
    simp only [x_of, hτ, ↓reduceDIte]; exact (Classical.choose_spec (hbij τ hτ)).1
  have hx_eq : ∀ τ ∈ Icc 0 τ_e, φ_s (x_of τ) = γ τ := fun τ hτ => by
    simp only [x_of, hτ, ↓reduceDIte]; exact (Classical.choose_spec (hbij τ hτ)).2
  have hx_cont : ContinuousOn x_of (Icc 0 τ_e) := by
    let f_sub : B_closed → ℂ := fun p => φ_s p.1
    have hf_cont : Continuous f_sub := (H.strip.cont.mono hBclosed_box).comp_continuous continuous_subtype_val fun p => p.2
    have hf_inj : Function.Injective f_sub := fun p₁ p₂ h =>
      Subtype.ext (H.strip.inj (hBclosed_box p₁.2) (hBclosed_box p₂.2) h)
    have hBcomp : CompactSpace B_closed := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hγ_sub : Continuous (fun s : Icc (0 : ℝ) τ_e => γ s.1) :=
      (hγ_cont.mono (Icc_subset_Icc_right hτe_mem.1.2)).comp_continuous continuous_subtype_val fun s => s.2
    have hsub_cont : Continuous (fun s : Icc (0 : ℝ) τ_e => (⟨x_of s.1, hx_mem s.1 s.2⟩ : B_closed)) := by
      rw [continuous_iff_isClosed]
      intro C hC
      have hC_img_cl : IsClosed (f_sub '' C) := (hC.isCompact.image hf_cont).isClosed
      have hpre_eq : (fun s : Icc (0 : ℝ) τ_e => (⟨x_of s.1, hx_mem s.1 s.2⟩ : B_closed)) ⁻¹' C =
          (fun s : Icc (0 : ℝ) τ_e => γ s.1) ⁻¹' (f_sub '' C) := by
        ext s; constructor
        · intro hs; exact ⟨⟨x_of s.1, hx_mem s.1 s.2⟩, hs, hx_eq s.1 s.2⟩
        · rintro ⟨p, hpC, hpeq⟩
          have hp_eq : p = ⟨x_of s.1, hx_mem s.1 s.2⟩ := hf_inj (hpeq.trans (hx_eq s.1 s.2).symm)
          show (⟨x_of s.1, hx_mem s.1 s.2⟩ : B_closed) ∈ C
          rwa [← hp_eq]
      rw [hpre_eq]
      exact hC_img_cl.preimage hγ_sub
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hsub_cont
  have hx0 : (x_of 0).2 = θ₀ := by
    have h1 := hx_eq 0 (left_mem_Icc.mpr hτe_pos.le)
    rw [hγ0] at h1
    change φ_s (x_of 0) = φ_s (ρ, θ₀) at h1
    have hθL : 2 * Real.pi * (iL : ℝ) + Real.pi ≤ θ₀ := by
      have : (iL : ℝ) + 1 ≤ (kM : ℝ) := by exact_mod_cast (show iL + 1 ≤ kM by omega)
      nlinarith only [this, hθ₀.1, hpi]
    have hθR : θ₀ ≤ 2 * Real.pi * (iR : ℝ) - Real.pi := by
      have : (kP : ℝ) + 1 ≤ (iR : ℝ) := by exact_mod_cast (show kP + 1 ≤ iR by omega)
      nlinarith only [this, hθ₀.2, hpi]
    have hpair := H.strip.inj (hBclosed_box (hx_mem 0 (left_mem_Icc.mpr hτe_pos.le)))
      (hBclosed_box ⟨⟨le_rfl, H.outer.le⟩, ⟨hθL, hθR⟩⟩) h1
    exact congrArg Prod.snd hpair
  have hxe : (x_of τ_e).2 = θ_e := by
    have h1 := hx_eq τ_e (right_mem_Icc.mpr hτe_pos.le)
    rw [← hγe_eq] at h1
    have hpair := H.strip.inj (hBclosed_box (hx_mem τ_e (right_mem_Icc.mpr hτe_pos.le)))
      (hBclosed_box ⟨⟨hre1, hre2⟩, ⟨hθe1, hθe2⟩⟩) h1
    exact congrArg Prod.snd hpair
  -- Oscillation helper: if a continuous curve `x_of : [0, τ_e] → B_closed` crosses `n + 1` consecutive
  -- `π`-multiples monotonically (either increasing or decreasing), Euclidean variation on `[0, τ_e]` is `≥ 2 n ρ`!
  have hosc_inc : ∀ (n : ℕ) (a_ang : ℤ),
      (x_of 0).2 ≤ (a_ang : ℝ) * Real.pi →
      ((a_ang + (n : ℤ) : ℤ) : ℝ) * Real.pi ≤ (x_of τ_e).2 →
      ENNReal.ofReal ((n : ℝ) * (2 * ρ)) ≤
        eVariationOn (fun τ => coordinateToEuclidean (F (γ τ))) (Icc 0 τ_e) := by
    intro n a_ang ha_lo ha_hi
    have hex : ∀ m : ℕ, m ≤ n → ∃ t : ℕ → ℝ,
        (∀ i j, i ≤ j → j ≤ m → t i ≤ t j) ∧
        (∀ i, i ≤ m → t i ∈ Icc 0 τ_e ∧ (x_of (t i)).2 = ((a_ang + (i : ℤ) : ℤ) : ℝ) * Real.pi) := by
      intro m hm
      induction m with
      | zero =>
        have h0 : ((a_ang : ℤ) : ℝ) * Real.pi ∈ Icc (x_of 0).2 (x_of τ_e).2 :=
          ⟨ha_lo, le_trans (by push_cast; nlinarith [hpi, Nat.cast_nonneg (α := ℝ) n]) ha_hi⟩
        obtain ⟨t₀', ht₀', hval⟩ := intermediate_value_Icc hτe_pos.le (continuous_snd.comp_continuousOn hx_cont) h0
        exact ⟨fun _ => t₀', fun _ _ _ _ => le_rfl, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact ⟨ht₀', by simpa using hval⟩⟩
      | succ k ih =>
        obtain ⟨t, ht_mono, ht_spec⟩ := ih (Nat.le_of_succ_le hm)
        have htk := ht_spec k le_rfl
        have hmem : ((a_ang + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi ∈ Icc (x_of (t k)).2 (x_of τ_e).2 := by
          rw [htk.2]
          have hle_n : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
          have hstep_le : ((a_ang + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi ≤
              ((a_ang + (n : ℤ) : ℤ) : ℝ) * Real.pi := by
            push_cast at hle_n ⊢; nlinarith only [hpi, hle_n]
          exact ⟨by push_cast; nlinarith only [hpi], hstep_le.trans ha_hi⟩
        obtain ⟨tn, htn_Icc, htn_val⟩ := intermediate_value_Icc htk.1.2
          ((continuous_snd.comp_continuousOn hx_cont).mono (Icc_subset_Icc_left htk.1.1)) hmem
        refine ⟨fun i => if i ≤ k then t i else tn, ?_, ?_⟩
        · intro i j hij hj
          by_cases hjk : j ≤ k
          · simp only [hij.trans hjk, hjk, ↓reduceIte]; exact ht_mono i j hij hjk
          · by_cases hik : i ≤ k
            · simp only [hik, hjk, ↓reduceIte]; exact (ht_mono i k hik le_rfl).trans htn_Icc.1
            · simp only [hik, hjk, ↓reduceIte]; exact le_rfl
        · intro i hi
          by_cases hik : i ≤ k
          · simp only [hik, ↓reduceIte]; exact ht_spec i hik
          · have hik1 : i = k + 1 := by omega
            subst hik1; simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            exact ⟨⟨htk.1.1.trans htn_Icc.1, htn_Icc.2⟩, htn_val⟩
    obtain ⟨t, ht_mono, ht_spec⟩ := hex n le_rfl
    have hstep : ∀ i : ℕ, i < n →
        ENNReal.ofReal (2 * ρ) ≤ edist (coordinateToEuclidean (F (γ (t (i + 1)))))
          (coordinateToEuclidean (F (γ (t i)))) := by
      intro i hi
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcoord : ∀ j ≤ n, F (γ (t j)) 0 = (x_of (t j)).1 * (-1 : ℝ) ^ (a_ang + (j : ℤ)) := fun j hj => by
        have htj := ht_spec j hj
        rw [← hx_eq (t j) htj.1]
        dsimp only [F, φ_s]
        rw [param_disk_minp_strip_coord0 H.strip (hBclosed_box (hx_mem (t j) htj.1)),
          htj.2, Real.cos_int_mul_pi]
      have hc0 := hcoord i hi.le
      have hc1 := hcoord (i + 1) hi
      have hsign : (-1 : ℝ) ^ (a_ang + ((i + 1 : ℕ) : ℤ)) = -((-1 : ℝ) ^ (a_ang + (i : ℤ))) := by
        rw [show a_ang + ((i + 1 : ℕ) : ℤ) = (a_ang + (i : ℤ)) + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]
        ring
      have hr0 : ρ ≤ (x_of (t i)).1 := (hx_mem (t i) (ht_spec i hi.le).1).1.1
      have hr1 : ρ ≤ (x_of (t (i + 1))).1 := (hx_mem (t (i + 1)) (ht_spec (i + 1) hi).1).1.1
      have habs_diff : 2 * ρ ≤ |F (γ (t (i + 1))) 0 - F (γ (t i)) 0| := by
        rw [hc0, hc1, hsign]
        have hfac : (x_of (t (i + 1))).1 * -((-1 : ℝ) ^ (a_ang + (i : ℤ))) -
            (x_of (t i)).1 * (-1 : ℝ) ^ (a_ang + (i : ℤ)) =
            -((x_of (t (i + 1))).1 + (x_of (t i)).1) * (-1 : ℝ) ^ (a_ang + (i : ℤ)) := by ring
        rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by linarith [ρpos]),
          abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
        linarith
      have hcomp0 : |F (γ (t (i + 1))) 0 - F (γ (t i)) 0| ≤
          dist (coordinateToEuclidean (F (γ (t (i + 1))))) (coordinateToEuclidean (F (γ (t i)))) := by
        rw [dist_eq_norm]
        have := PiLp.norm_apply_le (coordinateToEuclidean (F (γ (t (i + 1)))) - coordinateToEuclidean (F (γ (t i)))) (0 : Fin 3)
        simpa [coordinateToEuclidean_apply, Real.norm_eq_abs] using this
      exact habs_diff.trans hcomp0
    let u : ℕ → ℝ := fun k => t (min k n)
    have hu_mono : Monotone u := fun a b hab => ht_mono _ _ (min_le_min_right n hab) (min_le_right b n)
    have hu_mem : ∀ k, u k ∈ Icc 0 τ_e := fun k => (ht_spec (min k n) (min_le_right k n)).1
    have hsum : ENNReal.ofReal ((n : ℝ) * (2 * ρ)) ≤
        ∑ i ∈ Finset.range n, edist (coordinateToEuclidean (F (γ (u (i + 1)))))
          (coordinateToEuclidean (F (γ (u i)))) := by
      have h1 : ∀ i ∈ Finset.range n, ENNReal.ofReal (2 * ρ) ≤
          edist (coordinateToEuclidean (F (γ (u (i + 1))))) (coordinateToEuclidean (F (γ (u i)))) := fun i hi => by
        have hi' : i < n := Finset.mem_range.mp hi
        have heq1 : u (i + 1) = t (i + 1) := by dsimp only [u]; rw [Nat.min_eq_left hi']
        have heq0 : u i = t i := by dsimp only [u]; rw [Nat.min_eq_left hi'.le]
        rw [heq1, heq0]; exact hstep i hi'
      calc ENNReal.ofReal ((n : ℝ) * (2 * ρ))
          = (n : ENNReal) * ENNReal.ofReal (2 * ρ) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        _ = ∑ _ ∈ Finset.range n, ENNReal.ofReal (2 * ρ) := by simp
        _ ≤ ∑ i ∈ Finset.range n, edist (coordinateToEuclidean (F (γ (u (i + 1)))))
              (coordinateToEuclidean (F (γ (u i)))) := Finset.sum_le_sum h1
    rw [eVariationOn]
    exact le_iSup_of_le ⟨n, u, hu_mono, hu_mem⟩ hsum
  have hosc_dec : ∀ (n : ℕ) (a_ang : ℤ),
      ((a_ang : ℤ) : ℝ) * Real.pi ≤ (x_of 0).2 →
      (x_of τ_e).2 ≤ ((a_ang - (n : ℤ) : ℤ) : ℝ) * Real.pi →
      ENNReal.ofReal ((n : ℝ) * (2 * ρ)) ≤
        eVariationOn (fun τ => coordinateToEuclidean (F (γ τ))) (Icc 0 τ_e) := by
    intro n a_ang ha_hi ha_lo
    have hex : ∀ m : ℕ, m ≤ n → ∃ t : ℕ → ℝ,
        (∀ i j, i ≤ j → j ≤ m → t i ≤ t j) ∧
        (∀ i, i ≤ m → t i ∈ Icc 0 τ_e ∧ (x_of (t i)).2 = ((a_ang - (i : ℤ) : ℤ) : ℝ) * Real.pi) := by
      intro m hm
      induction m with
      | zero =>
        have h0 : ((a_ang : ℤ) : ℝ) * Real.pi ∈ Icc (x_of τ_e).2 (x_of 0).2 :=
          ⟨le_trans ha_lo (by push_cast; nlinarith [hpi, Nat.cast_nonneg (α := ℝ) n]), ha_hi⟩
        obtain ⟨t₀', ht₀', hval⟩ := intermediate_value_Icc' hτe_pos.le (continuous_snd.comp_continuousOn hx_cont) h0
        exact ⟨fun _ => t₀', fun _ _ _ _ => le_rfl, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact ⟨ht₀', by simpa using hval⟩⟩
      | succ k ih =>
        obtain ⟨t, ht_mono, ht_spec⟩ := ih (Nat.le_of_succ_le hm)
        have htk := ht_spec k le_rfl
        have hmem : ((a_ang - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi ∈ Icc (x_of τ_e).2 (x_of (t k)).2 := by
          rw [htk.2]
          have hle_n : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
          have hstep_ge : ((a_ang - (n : ℤ) : ℤ) : ℝ) * Real.pi ≤
              ((a_ang - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi := by
            push_cast at hle_n ⊢; nlinarith only [hpi, hle_n]
          exact ⟨ha_lo.trans hstep_ge, by push_cast; nlinarith only [hpi]⟩
        obtain ⟨tn, htn_Icc, htn_val⟩ := intermediate_value_Icc' htk.1.2
          ((continuous_snd.comp_continuousOn hx_cont).mono (Icc_subset_Icc_left htk.1.1)) hmem
        refine ⟨fun i => if i ≤ k then t i else tn, ?_, ?_⟩
        · intro i j hij hj
          by_cases hjk : j ≤ k
          · simp only [hij.trans hjk, hjk, ↓reduceIte]; exact ht_mono i j hij hjk
          · by_cases hik : i ≤ k
            · simp only [hik, hjk, ↓reduceIte]; exact (ht_mono i k hik le_rfl).trans htn_Icc.1
            · simp only [hik, hjk, ↓reduceIte]; exact le_rfl
        · intro i hi
          by_cases hik : i ≤ k
          · simp only [hik, ↓reduceIte]; exact ht_spec i hik
          · have hik1 : i = k + 1 := by omega
            subst hik1; simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            exact ⟨⟨htk.1.1.trans htn_Icc.1, htn_Icc.2⟩, htn_val⟩
    obtain ⟨t, ht_mono, ht_spec⟩ := hex n le_rfl
    have hstep : ∀ i : ℕ, i < n →
        ENNReal.ofReal (2 * ρ) ≤ edist (coordinateToEuclidean (F (γ (t (i + 1)))))
          (coordinateToEuclidean (F (γ (t i)))) := by
      intro i hi
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcoord : ∀ j ≤ n, F (γ (t j)) 0 = (x_of (t j)).1 * (-1 : ℝ) ^ (a_ang - (j : ℤ)) := fun j hj => by
        have htj := ht_spec j hj
        rw [← hx_eq (t j) htj.1]
        dsimp only [F, φ_s]
        rw [param_disk_minp_strip_coord0 H.strip (hBclosed_box (hx_mem (t j) htj.1)),
          htj.2, Real.cos_int_mul_pi]
      have hc0 := hcoord i hi.le
      have hc1 := hcoord (i + 1) hi
      have hsign : (-1 : ℝ) ^ (a_ang - ((i + 1 : ℕ) : ℤ)) = -((-1 : ℝ) ^ (a_ang - (i : ℤ))) := by
        rw [show a_ang - ((i + 1 : ℕ) : ℤ) = (a_ang - (i : ℤ)) - 1 by push_cast; ring, zpow_sub_one₀ (by norm_num)]
        norm_num
      have hr0 : ρ ≤ (x_of (t i)).1 := (hx_mem (t i) (ht_spec i hi.le).1).1.1
      have hr1 : ρ ≤ (x_of (t (i + 1))).1 := (hx_mem (t (i + 1)) (ht_spec (i + 1) hi).1).1.1
      have habs_diff : 2 * ρ ≤ |F (γ (t (i + 1))) 0 - F (γ (t i)) 0| := by
        rw [hc0, hc1, hsign]
        have hfac : (x_of (t (i + 1))).1 * -((-1 : ℝ) ^ (a_ang - (i : ℤ))) -
            (x_of (t i)).1 * (-1 : ℝ) ^ (a_ang - (i : ℤ)) =
            -((x_of (t (i + 1))).1 + (x_of (t i)).1) * (-1 : ℝ) ^ (a_ang - (i : ℤ)) := by ring
        rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by linarith [ρpos]),
          abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
        linarith
      have hcomp0 : |F (γ (t (i + 1))) 0 - F (γ (t i)) 0| ≤
          dist (coordinateToEuclidean (F (γ (t (i + 1))))) (coordinateToEuclidean (F (γ (t i)))) := by
        rw [dist_eq_norm]
        have := PiLp.norm_apply_le (coordinateToEuclidean (F (γ (t (i + 1)))) - coordinateToEuclidean (F (γ (t i)))) (0 : Fin 3)
        simpa [coordinateToEuclidean_apply, Real.norm_eq_abs] using this
      exact habs_diff.trans hcomp0
    let u : ℕ → ℝ := fun k => t (min k n)
    have hu_mono : Monotone u := fun a b hab => ht_mono _ _ (min_le_min_right n hab) (min_le_right b n)
    have hu_mem : ∀ k, u k ∈ Icc 0 τ_e := fun k => (ht_spec (min k n) (min_le_right k n)).1
    have hsum : ENNReal.ofReal ((n : ℝ) * (2 * ρ)) ≤
        ∑ i ∈ Finset.range n, edist (coordinateToEuclidean (F (γ (u (i + 1)))))
          (coordinateToEuclidean (F (γ (u i)))) := by
      have h1 : ∀ i ∈ Finset.range n, ENNReal.ofReal (2 * ρ) ≤
          edist (coordinateToEuclidean (F (γ (u (i + 1))))) (coordinateToEuclidean (F (γ (u i)))) := fun i hi => by
        have hi' : i < n := Finset.mem_range.mp hi
        have heq1 : u (i + 1) = t (i + 1) := by dsimp only [u]; rw [Nat.min_eq_left hi']
        have heq0 : u i = t i := by dsimp only [u]; rw [Nat.min_eq_left hi'.le]
        rw [heq1, heq0]; exact hstep i hi'
      calc ENNReal.ofReal ((n : ℝ) * (2 * ρ))
          = (n : ENNReal) * ENNReal.ofReal (2 * ρ) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        _ = ∑ _ ∈ Finset.range n, ENNReal.ofReal (2 * ρ) := by simp
        _ ≤ ∑ i ∈ Finset.range n, edist (coordinateToEuclidean (F (γ (u (i + 1)))))
              (coordinateToEuclidean (F (γ (u i)))) := Finset.sum_le_sum h1
    rw [eVariationOn]
    exact le_iSup_of_le ⟨n, u, hu_mono, hu_mem⟩ hsum
  have hvar_le : eVariationOn (fun τ => coordinateToEuclidean (F (γ τ))) (Icc 0 τ_e) ≤ ENNReal.ofReal t₀ :=
    (eVariationOn.mono _ (Icc_subset_Icc_right hτe_mem.1.2)).trans hγ_var
  have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  rcases hθe_bd with hL_hit | hR_hit
  · have hbound := hosc_dec (M - 1) (2 * kM)
      (by rw [hx0]; push_cast; linarith [hθ₀.1])
      (by rw [hxe, hL_hit]; push_cast; rw [hMsub]
          have h1 : (iL : ℝ) + (M : ℝ) ≤ (kM : ℝ) := by exact_mod_cast gap₁
          have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          nlinarith only [h1, h2, hpi])
    have hlt : ENNReal.ofReal t₀ < ENNReal.ofReal (((M - 1 : ℕ) : ℝ) * (2 * ρ)) := by
      rw [hMsub]
      have hpos_rhs : 0 < ((M : ℝ) - 1) * (2 * ρ) := by linarith [ht₀, ht₀_M]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr (by linarith [ht₀_M])
    exact not_le_of_gt hlt (hbound.trans hvar_le)
  · have hbound := hosc_inc (M - 1) (2 * kP)
      (by rw [hx0]; push_cast; linarith [hθ₀.2])
      (by rw [hxe, hR_hit]; push_cast; rw [hMsub]
          have h1 : (kP : ℝ) + (M : ℝ) ≤ (iR : ℝ) := by exact_mod_cast gap₂
          have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          nlinarith only [h1, h2, hpi])
    have hlt : ENNReal.ofReal t₀ < ENNReal.ofReal (((M - 1 : ℕ) : ℝ) * (2 * ρ)) := by
      rw [hMsub]
      have hpos_rhs : 0 < ((M : ℝ) - 1) * (2 * ρ) := by linarith [ht₀, ht₀_M]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr (by linarith [ht₀_M])
    exact not_le_of_gt hlt (hbound.trans hvar_le)

/-! ## 5. Linear height bound across a 2-valued wall from a single anchor -/

/-- Integrating `|∇ u_w| ≤ ε_w` along radial + angular legs from a single anchor `w₀` proves
`|u_w w| ≤ 4 * exp w.re` everywhere on a `2`-valued `AlmostFlatMultigraph` whenever
`|u_w w₀| ≤ ρ₁`, `exp w₀.re ≤ 8 * ρ₁`, and `ε_w ≤ 1 / 100`. -/
theorem cm1_wall_height_bound_from_anchor
    {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ} {κ : P → ℝ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_w : ℂ → P} {u_w : ℂ → ℝ} {ρ₁ ρ₂ α_w ε_w : ℝ}
    (mg_w : AlmostFlatMultigraph X κ T Ψ_w u_w ρ₁ ρ₂ α_w 2 ε_w)
    (hρ₁ : 0 < ρ₁) (hε0 : 0 ≤ ε_w) (hε : ε_w ≤ 1 / 100)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2)
    (hanchor : |u_w w₀| ≤ ρ₁) (hanchor_r : Real.exp w₀.re ≤ 8 * ρ₁) :
    ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2, |u_w w| ≤ 4 * Real.exp w.re := by
  intro w hw
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hre_le : ∀ z ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2,
      |fderiv ℝ u_w z 1| ≤ ε_w * Real.exp z.re ∧ |fderiv ℝ u_w z I| ≤ ε_w * Real.exp z.re := by
    intro z hz
    have hg := mg_w.gradient z hz
    have hexp2 : Real.exp (2 * z.re) = (Real.exp z.re) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hexp2] at hg
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [hg, sq_nonneg (fderiv ℝ u_w z I)]) (by positivity),
      abs_le_of_sq_le_sq (by nlinarith [hg, sq_nonneg (fderiv ℝ u_w z 1)]) (by positivity)⟩
  -- Intermediate point `w_mid = w.re + w₀.im * I` inside the log region!
  let w_mid : ℂ := (w.re : ℂ) + (w₀.im : ℂ) * I
  -- Radial leg: `t ↦ u_w (t + w₀.im * I)` on `uIcc w₀.re w.re`
  have hrad_diff : |u_w w_mid - u_w w₀| ≤ ε_w * (Real.exp w.re + Real.exp w₀.re) := by
    let f : ℝ → ℝ := fun t => u_w ((t : ℂ) + (w₀.im : ℂ) * I)
    have hf_in : ∀ t ∈ uIcc w₀.re w.re, (t : ℂ) + (w₀.im : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2 := fun t ht =>
      ⟨by simpa using lt_of_lt_of_le (lt_min hw₀.1 hw.1) ht.1,
       by simpa using lt_of_le_of_lt ht.2 (max_lt hw₀.2.1 hw.2.1),
       by simpa using hw₀.2.2.1, by simpa using hw₀.2.2.2⟩
    have hf_d : ∀ t ∈ uIcc w₀.re w.re,
        HasDerivAt f (fderiv ℝ u_w ((t : ℂ) + (w₀.im : ℂ) * I) 1) t := fun t ht => by
      have h1 := ((mg_w.smooth _ (hf_in t ht)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) + (w₀.im : ℂ) * I) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((w₀.im : ℂ) * I)
      exact h1.comp_hasDerivAt t h2
    have hmon_sub : ∀ a b : ℝ, a ∈ uIcc w₀.re w.re → b ∈ uIcc w₀.re w.re → a ≤ b →
        |f b - f a| ≤ ε_w * (Real.exp b - Real.exp a) := by
      intro a b ha hb hab
      have hsub_icc : Icc a b ⊆ uIcc w₀.re w.re := fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have hf_cont : ContinuousOn f (Icc a b) :=
        fun t ht => (hf_d t (hsub_icc ht)).continuousAt.continuousWithinAt
      have h1 : (fun t => f t - ε_w * Real.exp t) b ≤ (fun t => f t - ε_w * Real.exp t) a := by
        apply antitoneOn_of_deriv_nonpos (f := fun t => f t - ε_w * Real.exp t) (convex_Icc a b)
        · exact hf_cont.sub (continuous_const.mul Real.continuous_exp).continuousOn
        · exact fun t ht => ((hf_d t (hsub_icc (interior_subset ht))).differentiableAt.sub
            ((differentiableAt_const _).mul (Real.differentiableAt_exp))).differentiableWithinAt
        · intro t ht
          have hdt : HasDerivAt (fun y => f y - ε_w * Real.exp y)
              (fderiv ℝ u_w ((t : ℂ) + (w₀.im : ℂ) * I) 1 - ε_w * Real.exp t) t :=
            (hf_d t (hsub_icc (interior_subset ht))).sub ((Real.hasDerivAt_exp t).const_mul ε_w)
          rw [hdt.deriv]
          have hle := (abs_le.mp (hre_le _ (hf_in t (hsub_icc (interior_subset ht)))).1).2
          have hre_t : ((t : ℂ) + (w₀.im : ℂ) * I).re = t := by simp
          rw [hre_t] at hle; linarith
        · exact left_mem_Icc.mpr hab
        · exact right_mem_Icc.mpr hab
        · exact hab
      have h2 : (fun t => f t + ε_w * Real.exp t) a ≤ (fun t => f t + ε_w * Real.exp t) b := by
        apply monotoneOn_of_deriv_nonneg (f := fun t => f t + ε_w * Real.exp t) (convex_Icc a b)
        · exact hf_cont.add (continuous_const.mul Real.continuous_exp).continuousOn
        · exact fun t ht => ((hf_d t (hsub_icc (interior_subset ht))).differentiableAt.add
            ((differentiableAt_const _).mul (Real.differentiableAt_exp))).differentiableWithinAt
        · intro t ht
          have hdt : HasDerivAt (fun y => f y + ε_w * Real.exp y)
              (fderiv ℝ u_w ((t : ℂ) + (w₀.im : ℂ) * I) 1 + ε_w * Real.exp t) t :=
            (hf_d t (hsub_icc (interior_subset ht))).add ((Real.hasDerivAt_exp t).const_mul ε_w)
          rw [hdt.deriv]
          have hlo := (abs_le.mp (hre_le _ (hf_in t (hsub_icc (interior_subset ht)))).1).1
          have hre_t : ((t : ℂ) + (w₀.im : ℂ) * I).re = t := by simp
          rw [hre_t] at hlo; linarith
        · exact left_mem_Icc.mpr hab
        · exact right_mem_Icc.mpr hab
        · exact hab
      dsimp only at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfw₀ : f w₀.re = u_w w₀ := by
      dsimp only [f]; congr 1; apply Complex.ext <;> simp
    have hfw : f w.re = u_w w_mid := rfl
    rw [← hfw, ← hfw₀]
    rcases le_total w₀.re w.re with hle | hle
    · exact (hmon_sub w₀.re w.re left_mem_uIcc right_mem_uIcc hle).trans
        (by nlinarith [Real.exp_pos w₀.re, hε0])
    · rw [abs_sub_comm]
      exact (hmon_sub w.re w₀.re right_mem_uIcc left_mem_uIcc hle).trans
        (by nlinarith [Real.exp_pos w.re, hε0])
  -- Angular leg: `θ ↦ u_w (w.re + θ * I)` on `uIcc w₀.im w.im`
  have hang_diff : |u_w w - u_w w_mid| ≤ (4 * Real.pi) * (ε_w * Real.exp w.re) := by
    let g : ℝ → ℝ := fun θ => u_w ((w.re : ℂ) + (θ : ℂ) * I)
    have hg_in : ∀ θ ∈ uIcc w₀.im w.im, (w.re : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2 := fun θ hθ =>
      ⟨by simpa using hw.1, by simpa using hw.2.1,
       by simpa using lt_of_lt_of_le (lt_min hw₀.2.2.1 hw.2.2.1) hθ.1,
       by simpa using lt_of_le_of_lt hθ.2 (max_lt hw₀.2.2.2 hw.2.2.2)⟩
    have hg_d : ∀ θ ∈ uIcc w₀.im w.im,
        HasDerivAt g (fderiv ℝ u_w ((w.re : ℂ) + (θ : ℂ) * I) I) θ := fun θ hθ => by
      have h1 := ((mg_w.smooth _ (hg_in θ hθ)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => (w.re : ℂ) + (r : ℂ) * I) I θ := by
        simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (w.re : ℂ)
      exact h1.comp_hasDerivAt θ h2
    have hnorm_b : ∀ θ ∈ uIcc w₀.im w.im, ‖deriv g θ‖ ≤ ε_w * Real.exp w.re := fun θ hθ => by
      rw [Real.norm_eq_abs, (hg_d θ hθ).deriv]
      have h1 := (hre_le _ (hg_in θ hθ)).2
      have hre_eq : ((w.re : ℂ) + (θ : ℂ) * I).re = w.re := by simp
      rwa [hre_eq] at h1
    have hmv := (convex_uIcc w₀.im w.im).norm_image_sub_le_of_norm_deriv_le
      (fun θ hθ => (hg_d θ hθ).differentiableAt) hnorm_b left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hgw : g w.im = u_w w := by dsimp only [g]; congr 1; apply Complex.ext <;> simp
    have hgm : g w₀.im = u_w w_mid := rfl
    rw [hgw, hgm] at hmv
    have hθ_dist : |w.im - w₀.im| ≤ 4 * Real.pi := by
      have h1 := hw.2.2.1; have h2 := hw.2.2.2; have h3 := hw₀.2.2.1; have h4 := hw₀.2.2.2
      norm_num at h2 h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |u_w w - u_w w_mid|
        ≤ ε_w * Real.exp w.re * |w.im - w₀.im| := hmv
      _ ≤ ε_w * Real.exp w.re * (4 * Real.pi) :=
          mul_le_mul_of_nonneg_left hθ_dist (mul_nonneg hε0 (Real.exp_pos w.re).le)
      _ = (4 * Real.pi) * (ε_w * Real.exp w.re) := by ring
  have hexp_ge : ρ₁ < Real.exp w.re := by
    have := Real.exp_lt_exp.mpr hw.1; rwa [Real.exp_log hρ₁] at this
  have htri : |u_w w| ≤ |u_w w - u_w w_mid| + |u_w w_mid - u_w w₀| + |u_w w₀| := by
    have h1 := abs_add_le (u_w w - u_w w_mid) (u_w w_mid - u_w w₀)
    have h2 := abs_add_le ((u_w w - u_w w_mid) + (u_w w_mid - u_w w₀)) (u_w w₀)
    have h3 : (u_w w - u_w w_mid) + (u_w w_mid - u_w w₀) + u_w w₀ = u_w w := by ring
    rw [h3] at h2; linarith
  have hexp_w_pos : 0 < Real.exp w.re := Real.exp_pos w.re
  have hexp_w0_pos : 0 < Real.exp w₀.re := Real.exp_pos w₀.re
  have hang_num : |u_w w - u_w w_mid| ≤ (16 / 100 : ℝ) * Real.exp w.re := by
    have h1 : ε_w * Real.exp w.re ≤ (1 / 100 : ℝ) * Real.exp w.re :=
      mul_le_mul_of_nonneg_right hε hexp_w_pos.le
    have h2 : (4 * Real.pi) * (ε_w * Real.exp w.re) ≤ (4 * 4) * ((1 / 100 : ℝ) * Real.exp w.re) :=
      mul_le_mul (by linarith) h1 (mul_nonneg hε0 hexp_w_pos.le) (by norm_num)
    linarith [hang_diff]
  have hrad_num : |u_w w_mid - u_w w₀| ≤ (1 / 100 : ℝ) * (Real.exp w.re + 8 * ρ₁) := by
    have h1 : ε_w * (Real.exp w.re + Real.exp w₀.re) ≤ (1 / 100 : ℝ) * (Real.exp w.re + 8 * ρ₁) :=
      mul_le_mul hε (by linarith) (by linarith) (by norm_num)
    linarith [hrad_diff]
  linarith [htri, hang_num, hrad_num, hanchor, hexp_ge]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_multigraph_isOpen_image
#print axioms TwoAxisHelicoid.cm1_spacer_strip_and_escape
#print axioms TwoAxisHelicoid.cm1_crosscut_circle_normal_curve
#print axioms TwoAxisHelicoid.cm1_short_outward_ray_stays_in_strip
#print axioms TwoAxisHelicoid.cm1_wall_height_bound_from_anchor
