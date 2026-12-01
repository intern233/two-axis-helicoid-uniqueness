import TwoAxisHelicoid.CM1PropI016NBACaseBSetup
import TwoAxisHelicoid.ThinSlabPropII13CM1Bridge

/-!
# CM I Proposition I.0.16 `(NBA)` Discharge (Case B + Top-Level Assembly)

Unconditionally discharges the unified between-sheets nodal-avoidance hypothesis `hNBA_between`
required by `TwoAxisHelicoid.CM1PropI016.cm1_prop_I016_spacer_disk_package`, parameterized cleanly over
`CM1TheoremIII24Statement`:

1. `cm1_nodal_avoids_between_sheets_caseB`: proof when `Y q ∈ otherHalfBandSpace r₀ r_out (π/2)
   ((2N₁ + 10.5)π) u`, combining `cm1_nba_caseB_setup` with `cm1_green_disk_harmonic_conformal_chart`
   and `cm1_loop_minp_single_crossing_contradiction`.
2. `cm1_prop_I016_nba_of_cm1_thmIII24`: top-level assembly taking `CM1TheoremIII24Statement` and
   producing `hNBA_between` directly for `CM1PropI016.cm1_prop_I016_spacer_disk_package`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 3. Case B: nodal avoidance of non-`Σ_g` points in `otherHalfBandSpace` -/

/-- **Case B**: given `OtherHalfLocalHorizGraph` and non-vertical normal on
`otherHalfBandSpace r₀ r_out (π/2) ((2N₁+10.5)π) u` (supplied by `CM1TheoremIII24Statement`), no
point `q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b` with `‖Π(Y q)‖ < r_out`
can lie strictly between consecutive sheets `k` and `k + 1` (`1 ≤ k ≤ N₁ + 4`) of `Σ_g`. -/
theorem cm1_nodal_avoids_between_sheets_caseB
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_g_in r_g_out : ℝ} {N₁ : ℕ} {ε_g : ℝ}
    (hN₁ : 1 ≤ N₁) (hrg_pos : 0 < r_g_in) (hε_pos : 0 < ε_g) (hε_le : ε_g ≤ otherHalfEpsS)
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N₁ + 8) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) →
      u_g (w + logarithmicGraphStep) < u_g w)
    {r₀ r_box x_P r_out : ℝ}
    (hr₀_in : r_g_in < r₀)
    (hr_conn_box : otherHalfCs * r₀ < r_box)
    (hx_P : r_box < x_P)
    (hrout : r_out < r_g_out)
    (hcone : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), |u_g w| ≤ r₀)
    (haway : ∀ m ∈ frontier U, r_out + r₀ ≤ dist (coordinateToEuclidean (Y m)) 0)
    (hLoc :
      let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
      OtherHalfLocalHorizGraph Y U r₀ r_out (Real.pi / 2)
        ((2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2) u)
    (hNV_ne :
      let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
      ∀ m ∈ U, Y m ∈ otherHalfBandSpace r₀ r_out (Real.pi / 2)
        ((2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2) u →
        euclideanUnitChartNormal (Y ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m) 2 ≠ 0)
    {q : M}
    (hq_comp :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b)
    (hq_rad : ‖spatialGraphProjection 0 1 (Y q)‖ < r_out)
    {k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k ≤ N₁ + 4)
    (hq_lo : u_g ((Real.log ‖spatialGraphProjection 0 1 (Y q)‖ : ℂ) +
      ((2 * ((k + 1 : ℕ) : ℝ) * Real.pi + Complex.arg (spatialGraphProjection 0 1 (Y q)) : ℝ) : ℂ) * I) < Y q 2)
    (hq_hi : Y q 2 < u_g ((Real.log ‖spatialGraphProjection 0 1 (Y q)‖ : ℂ) +
      ((2 * (k : ℝ) * Real.pi + Complex.arg (spatialGraphProjection 0 1 (Y q)) : ℝ) : ℂ) * I)) :
    False := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr₀_pos : 0 < r₀ := hrg_pos.trans hr₀_in
  have hCs_gt3 : 3 < otherHalfCs := by
    unfold otherHalfCs
    have hC := universalStableCurvatureConstant_ge_one; linarith only [hC]
  set r_conn : ℝ := otherHalfCs * r₀
  have hr_conn_gt3 : 3 * r₀ < r_conn := by dsimp [r_conn]; nlinarith only [hCs_gt3, hr₀_pos]
  have hr_box_pos : 0 < r_box := by linarith only [hr_conn_gt3, hr_conn_box, hr₀_pos]
  have hxP_pos : 0 < x_P := hr_box_pos.trans hx_P
  have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN18_cast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
  set ρ_q : ℝ := ‖spatialGraphProjection 0 1 (Y q)‖
  set α_q : ℝ := Complex.arg (spatialGraphProjection 0 1 (Y q))
  set φ_a : ℝ := Real.pi / 2
  set φ_b : ℝ := (2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2
  set φ_q : ℝ := 2 * (k : ℝ) * Real.pi + α_q
  set θ_star : ℝ := (2 * (N₁ : ℝ) + 9) * Real.pi
  set φ_dest : ℝ := (2 * (N₁ : ℝ) + 10) * Real.pi
  let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let Φ_g : ℝ × ℝ → M := fun x => Ψ_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let S_strip : Set (ℝ × ℝ) := otherHalfBandStrip r₀ r_out φ_a φ_b
  obtain ⟨hB, hxP_le_ρq, hcos_α, hφq_lo, hφq_hi, g, Φ_q, β_in, θ_end, σ_U,
      hg_bet, hΦq_spec, hΦq_cont, hΦq_proj, hΦq_inj, hq_eq_Φq, hβ_in, hθend_eq, hcos_end, hσU⟩ :=
    cm1_nba_caseB_setup embedded regular minimal hUopen hUdisk hN₁ hrg_pos hε_pos hε_le mg hΨ_U hdec
      hr₀_in hr_conn_box hx_P hrout hcone haway hLoc hq_comp hq_rad hk_lo hk_hi hq_lo hq_hi
  obtain ⟨D_U, hDU⟩ := hUdisk
  have hρq_pos : 0 < ρ_q := hxP_pos.trans_le hxP_le_ρq
  have hcos_dest : Real.cos φ_dest = 1 := by
    have h := Real.cos_nat_mul_two_pi (N₁ + 5)
    have heq : ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) = φ_dest := by dsimp [φ_dest]; push_cast; ring
    rwa [heq] at h
  have hcos_star : Real.cos θ_star = -1 := by
    have h := Real.cos_add_nat_mul_two_pi Real.pi (N₁ + 4)
    have heq : Real.pi + ((N₁ + 4 : ℕ) : ℝ) * (2 * Real.pi) = θ_star := by dsimp [θ_star]; push_cast; ring
    rw [heq] at h; rw [h, Real.cos_pi]
  have hθend_lo : 2 * Real.pi ≤ θ_end := by
    rcases hθend_eq with rfl | rfl
    · exact le_rfl
    · nlinarith only [hN1_r, hpi]
  have hθend_hi : θ_end ≤ φ_dest := by
    rcases hθend_eq with rfl | rfl
    · dsimp [φ_dest]; nlinarith only [hN1_r, hpi]
    · exact le_rfl
  let δ_nod : ℝ := (x_P - r_box) / 2
  have hlog_mem_band : ∀ x ∈ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
    intro x hx
    have hx1_pos : 0 < x.1 := hr₀_pos.trans_le hx.1.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hrg_pos (lt_of_lt_of_le hr₀_in hx.1.1)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hx1_pos (lt_of_le_of_lt hx.1.2 hrout)
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      dsimp [φ_a] at hx; linarith only [hx.2.1, hpi]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      dsimp [φ_b] at hx; rw [hN18_cast]; nlinarith only [hx.2.2, hpi]
  -- Step 6: Harmonic conformal chart `(W, F, Ψ, N)` covering compact `K ⊆ U`.
  let S_g_box : Set (ℝ × ℝ) := Icc (2 * r₀) x_P ×ˢ Icc (2 * Real.pi) φ_dest
  let S_q_box : Set (ℝ × ℝ) := Icc (3 * r₀ / 2) ρ_q ×ˢ Icc Real.pi φ_dest
  have hSg_sub_band : S_g_box ⊆ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, hr₀_pos], hx.1.2.trans (hxP_le_ρq.trans_lt hq_rad).le⟩,
     ⟨by dsimp [φ_a]; linarith only [hx.2.1, hpi], by dsimp [φ_b, φ_dest] at hx ⊢; linarith only [hx.2.2, hpi]⟩⟩
  have hSq_sub_strip : S_q_box ⊆ S_strip := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, hr₀_pos], lt_of_le_of_lt hx.1.2 hq_rad⟩,
     ⟨by dsimp [φ_a]; linarith only [hx.2.1, hpi], by dsimp [φ_b, φ_dest] at hx ⊢; linarith only [hx.2.2, hpi]⟩⟩
  have hSg_conv : Convex ℝ S_g_box := (convex_Icc _ _).prod (convex_Icc _ _)
  have hSq_conv : Convex ℝ S_q_box := (convex_Icc _ _).prod (convex_Icc _ _)
  have hΦg_cont_Sg : ContinuousOn Φ_g S_g_box := fun x hx => by
    have hlog_c : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (by linarith only [hx.1.1, hr₀_pos] : 0 < x.1).ne').comp continuous_fst.continuousAt)).add
        ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul continuousAt_const)
    have hΨ_at : ContinuousAt Ψ_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
      mg.continuous.continuousAt
        ((cm1_nba_almostFlatLogRegion_isOpen _ _ _ _).mem_nhds (hlog_mem_band x (hSg_sub_band hx)))
    exact (ContinuousAt.comp (g := Ψ_g)
      (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hΨ_at hlog_c).continuousWithinAt
  have hΦg_Y_Sg : ∀ x ∈ S_g_box, Y (Φ_g x) = otherHalfBandMap (x.1, x.2, u x) := fun x hx => by
    have hw := hlog_mem_band x (hSg_sub_band hx)
    have hx1_pos : 0 < x.1 := by linarith only [hx.1.1, hr₀_pos]
    have hgr : Y (Φ_g x) = logarithmicGraph u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) := by
      simpa [Φ_g] using mg.graph _ hw
    rw [hgr]
    have hexp : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1_pos]
    ext j; fin_cases j
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).re = x.1 * Real.cos x.2
      rw [hexp]; simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).im = x.1 * Real.sin x.2
      rw [hexp]; simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rfl
  let K : Set M := (range σ_U ∪ range β_in) ∪ (Φ_g '' S_g_box ∪ Φ_q '' S_q_box)
  have hK_comp : IsCompact K :=
    ((isCompact_range σ_U.continuous).union (isCompact_range β_in.continuous)).union
      (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦg_cont_Sg).union
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hΦq_cont.mono hSq_sub_strip)))
  have hK_U : K ⊆ U := by
    rintro m ((⟨t, rfl⟩ | ⟨t, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩))
    · exact (hσU t).1
    · exact (hβ_in t).1
    · exact hΨ_U _ (hlog_mem_band x (hSg_sub_band hx))
    · exact (hΦq_spec x (hSq_sub_strip hx)).1
  let V_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let T_U : V_U ≃ₜ ℂ := cm1_nba_disk_plane_homeomorph hUopen D_U hDU
  obtain ⟨W, F, Ψ, N, hKW, -, hΨ_sm, -, -, hharm, hΨ_prop⟩ :=
    cm1_green_disk_harmonic_conformal_chart embedded.injective regular minimal T_U hK_comp hK_U
  have hΦg_W : ∀ x ∈ S_g_box, Φ_g x ∈ (W : Set M) := fun x hx => hKW (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  have hΦq_W : ∀ x ∈ S_q_box, Φ_q x ∈ (W : Set M) := fun x hx => hKW (Or.inr (Or.inr ⟨x, hx, rfl⟩))
  have hΨ_F : ∀ (m : M) (hm : m ∈ (W : Set M)), Ψ (F ⟨m, hm⟩).1 = Y m := fun m hm => by
    have h1 := (hΨ_prop (F ⟨m, hm⟩).1 (F ⟨m, hm⟩).2).1
    have h2 : (F.symm (F ⟨m, hm⟩)).1 = m := by simp only [Homeomorph.symm_apply_apply]
    exact h1.trans (congrArg Y h2)
  -- Step 7: Local crossing chart `(ξ, L_ξ, δ₀)` on `Φ_q` at `(r_box, θ_star)` with `sign = 1`.
  let r_lo : ℝ := (r_conn + r_box) / 2
  let r_test : ℝ := (r_box + x_P) / 2
  have hr_conn_lo : r_conn < r_lo := by dsimp [r_lo]; linarith only [hr_conn_box]
  have hr_lo_box : r_lo < r_box := by dsimp [r_lo]; linarith only [hr_conn_box]
  have hr_test_box : r_box < r_test := by dsimp [r_test]; linarith only [hx_P]
  have hr_test_xP : r_test < x_P := by dsimp [r_test]; linarith only [hx_P]
  let S_rect : Set (ℝ × ℝ) := Ioo r_lo r_test ×ˢ Ioo Real.pi φ_dest
  have hSrect_open : IsOpen S_rect := isOpen_Ioo.prod isOpen_Ioo
  have hSrect_sub : S_rect ⊆ S_q_box := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, hr_conn_lo, hr_conn_gt3, hr₀_pos], hx.1.2.le.trans (hr_test_xP.le.trans hxP_le_ρq)⟩,
     ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hcenter : (r_box, θ_star) ∈ S_rect :=
    ⟨⟨hr_lo_box, hr_test_box⟩, ⟨by dsimp [θ_star]; nlinarith only [hN1_r, hpi], by dsimp [θ_star, φ_dest]; linarith only [hpi]⟩⟩
  have hN2 : N (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩).1 2 ≠ 0 := by
    set z_star : ℂ := (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩).1
    have hz_ball : z_star ∈ ball (0 : ℂ) 1 := (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩).2
    have hunit := (hΨ_prop z_star hz_ball).2.2.2.2
    have hsymm : (F.symm ⟨z_star, hz_ball⟩).1 = Φ_q (r_box, θ_star) := by
      change (F.symm (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩)).1 = _
      simp only [Homeomorph.symm_apply_apply]
    rw [hsymm] at hunit
    have hst := hSq_sub_strip (hSrect_sub hcenter)
    have hnv : euclideanUnitChartNormal (Y ∘ (chartAt ℂ (Φ_q (r_box, θ_star))).symm)
        ((chartAt ℂ (Φ_q (r_box, θ_star))) (Φ_q (r_box, θ_star))) 2 ≠ 0 :=
      hNV_ne (Φ_q (r_box, θ_star)) (hΦq_spec _ hst).1
        ⟨_, (hΦq_spec _ hst).2.2, (hΦq_spec _ hst).2.1.symm⟩
    rcases tubeUnitNormalAt_eq (regular (Φ_q (r_box, θ_star)))
        (mem_chart_source ℂ (Φ_q (r_box, θ_star))) hunit with h | h
    · rw [h]; exact hnv
    · rw [h]; exact neg_ne_zero.mpr hnv
  obtain ⟨ξ, L_ξ, δ₀, hδ₀_pos, hξ_fd, hnc, hξ_agree, hξ_inj⟩ :=
    cm1_nba_crossing_chart_of_polar_section hΨ_sm
      (fun w hw => let hp := hΨ_prop w hw; ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩)
      hSrect_open (hΦq_cont.mono (hSrect_sub.trans hSq_sub_strip))
      (fun x hx => hΦq_W x (hSrect_sub hx)) (fun x hx => hΦq_proj x (hSq_sub_strip (hSrect_sub hx)))
      hr_box_pos (Or.inl rfl) hcenter hN2
  -- Step 8: Build the 7-piece loop `γ` (`p₁` = circular arc on `Φ_q`, `p₂` = 6 remaining legs).
  have hq_box_Sq : (r_box, φ_q) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hr₀_pos], hx_P.le.trans hxP_le_ρq⟩,
     ⟨by linarith only [hφq_lo, hpi], by dsimp [φ_dest]; linarith only [hφq_hi, hpi]⟩⟩
  have hdest_box_Sq : (r_box, φ_dest) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hr₀_pos], hx_P.le.trans hxP_le_ρq⟩,
     ⟨by dsimp [φ_dest]; nlinarith only [hN1_r, hpi], le_rfl⟩⟩
  have hdest_in_Sq : (3 * r₀ / 2, φ_dest) ∈ S_q_box :=
    ⟨⟨le_rfl, by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hr₀_pos]⟩,
     ⟨by dsimp [φ_dest]; nlinarith only [hN1_r, hpi], le_rfl⟩⟩
  have hq_ρq_Sq : (ρ_q, φ_q) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hr₀_pos], le_rfl⟩,
     ⟨by linarith only [hφq_lo, hpi], by dsimp [φ_dest]; linarith only [hφq_hi, hpi]⟩⟩
  have hpa_Sg : (2 * r₀, φ_dest) ∈ S_g_box :=
    ⟨⟨le_rfl, by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hr₀_pos]⟩,
     ⟨by dsimp [φ_dest]; nlinarith only [hN1_r, hpi], le_rfl⟩⟩
  have hend_2r0_Sg : (2 * r₀, θ_end) ∈ S_g_box :=
    ⟨⟨le_rfl, by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hr₀_pos]⟩, ⟨hθend_lo, hθend_hi⟩⟩
  have hend_xP_Sg : (x_P, θ_end) ∈ S_g_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hr₀_pos], le_rfl⟩, ⟨hθend_lo, hθend_hi⟩⟩
  let p₁ : Path (F ⟨Φ_q (r_box, φ_q), hΦq_W _ hq_box_Sq⟩).1
      (F ⟨Φ_q (r_box, φ_dest), hΦq_W _ hdest_box_Sq⟩).1 :=
    cm1_nba_polar_segment_path hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_box_Sq hdest_box_Sq
  let leg1 : Path (F ⟨Φ_q (r_box, φ_dest), hΦq_W _ hdest_box_Sq⟩).1
      (F ⟨Φ_q (3 * r₀ / 2, φ_dest), hΦq_W _ hdest_in_Sq⟩).1 :=
    cm1_nba_polar_segment_path hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hdest_box_Sq hdest_in_Sq
  let leg2 : Path (F ⟨Φ_q (3 * r₀ / 2, φ_dest), hΦq_W _ hdest_in_Sq⟩).1
      (F ⟨Φ_g (2 * r₀, φ_dest), hΦg_W _ hpa_Sg⟩).1 :=
    { toFun := fun t => (F ⟨β_in.symm t, hKW (Or.inl (Or.inr ⟨unitInterval.symm t, rfl⟩))⟩).1
      continuous_toFun := continuous_subtype_val.comp
        (F.continuous.comp (β_in.symm.continuous.subtype_mk fun t => hKW (Or.inl (Or.inr ⟨unitInterval.symm t, rfl⟩))))
      source' := by congr 1; apply congrArg F; apply Subtype.ext; exact β_in.symm.source
      target' := by congr 1; apply congrArg F; apply Subtype.ext; exact β_in.symm.target }
  let leg3 : Path (F ⟨Φ_g (2 * r₀, φ_dest), hΦg_W _ hpa_Sg⟩).1
      (F ⟨Φ_g (2 * r₀, θ_end), hΦg_W _ hend_2r0_Sg⟩).1 :=
    cm1_nba_polar_segment_path hSg_conv hΦg_cont_Sg hΦg_W hpa_Sg hend_2r0_Sg
  let leg4 : Path (F ⟨Φ_g (2 * r₀, θ_end), hΦg_W _ hend_2r0_Sg⟩).1
      (F ⟨Φ_g (x_P, θ_end), hΦg_W _ hend_xP_Sg⟩).1 :=
    cm1_nba_polar_segment_path hSg_conv hΦg_cont_Sg hΦg_W hend_2r0_Sg hend_xP_Sg
  let leg5 : Path (F ⟨Φ_g (x_P, θ_end), hΦg_W _ hend_xP_Sg⟩).1
      (F ⟨Φ_q (ρ_q, φ_q), hΦq_W _ hq_ρq_Sq⟩).1 :=
    { toFun := fun t => (F ⟨σ_U t, hKW (Or.inl (Or.inl ⟨t, rfl⟩))⟩).1
      continuous_toFun := continuous_subtype_val.comp
        (F.continuous.comp (σ_U.continuous.subtype_mk fun t => hKW (Or.inl (Or.inl ⟨t, rfl⟩))))
      source' := by congr 1; apply congrArg F; apply Subtype.ext; exact σ_U.source
      target' := by congr 1; apply congrArg F; apply Subtype.ext; exact σ_U.target.trans hq_eq_Φq }
  let leg6 : Path (F ⟨Φ_q (ρ_q, φ_q), hΦq_W _ hq_ρq_Sq⟩).1
      (F ⟨Φ_q (r_box, φ_q), hΦq_W _ hq_box_Sq⟩).1 :=
    cm1_nba_polar_segment_path hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_ρq_Sq hq_box_Sq
  let p₂ := (((leg1.trans leg2).trans (leg3.trans leg4)).trans (leg5.trans leg6))
  have hleg2_val : ∀ u : unitInterval, leg2 u = (F ⟨β_in.symm u, hKW (Or.inl (Or.inr ⟨unitInterval.symm u, rfl⟩))⟩).1 := fun _ => rfl
  have hleg5_val : ∀ u : unitInterval, leg5 u = (F ⟨σ_U u, hKW (Or.inl (Or.inl ⟨u, rfl⟩))⟩).1 := fun _ => rfl
  have hp₂_cases : ∀ s : unitInterval,
      (∃ u, p₂ s = leg1 u) ∨ (∃ u, p₂ s = leg2 u) ∨ (∃ u, p₂ s = leg3 u) ∨
      (∃ u, p₂ s = leg4 u) ∨ (∃ u, p₂ s = leg5 u) ∨ (∃ u, p₂ s = leg6 u) := fun s => by
    dsimp only [p₂]
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply]
        split_ifs
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · rw [Path.trans_apply]
        split_ifs
        · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
    · rw [Path.trans_apply]
      split_ifs
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))
  obtain ⟨γ, hγ_cont, hγ_per, hγ_p1, hγ_p2, hγ_cases⟩ := cm1_nba_periodic_loop_of_paths p₁ p₂
  have hcos_φq : 0 < Real.cos φ_q := by
    dsimp [φ_q]; rw [add_comm]
    have h1 := Real.cos_add_nat_mul_two_pi α_q k
    have h2 : Real.cos (α_q + 2 * (k : ℝ) * Real.pi) = Real.cos α_q := by
      simpa only [mul_comm, mul_assoc, mul_left_comm] using h1
    rwa [h2]
  have hp1_ball : ∀ s : unitInterval, p₁ s ∈ ball (0 : ℂ) 1 := fun s => by
    obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_box_Sq hdest_box_Sq s
    rw [hEq]; exact (F ⟨Φ_q _, hΦq_W _ hx⟩).2
  have hp2_ball : ∀ s : unitInterval, p₂ s ∈ ball (0 : ℂ) 1 := fun s => by
    rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hdest_box_Sq hdest_in_Sq u
      rw [hu, hEq]; exact (F ⟨Φ_q _, hΦq_W _ hx⟩).2
    · rw [hu, hleg2_val]; exact (F ⟨β_in.symm u, _⟩).2
    · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hpa_Sg hend_2r0_Sg u
      rw [hu, hEq]; exact (F ⟨Φ_g _, hΦg_W _ hx⟩).2
    · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hend_2r0_Sg hend_xP_Sg u
      rw [hu, hEq]; exact (F ⟨Φ_g _, hΦg_W _ hx⟩).2
    · rw [hu, hleg5_val]; exact (F ⟨σ_U u, _⟩).2
    · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_ρq_Sq hq_box_Sq u
      rw [hu, hEq]; exact (F ⟨Φ_q _, hΦq_W _ hx⟩).2
  have hγ_ball : ∀ t : ℝ, γ t ∈ ball (0 : ℂ) 1 := fun t => by
    rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]; exact hp1_ball s
    · rw [hs]; exact hp2_ball s
  have hγ_ge : ∀ t : ℝ, -r_box ≤ Ψ (γ t) 0 := fun t => by
    rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]
      obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_box_Sq hdest_box_Sq s
      rw [hEq, hΨ_F, (hΦq_spec _ (hSq_sub_strip hx)).2.1]
      have hr_eq : (1 - (s : ℝ)) * r_box + (s : ℝ) * r_box = r_box := by ring
      change -r_box ≤ ((1 - (s : ℝ)) * r_box + (s : ℝ) * r_box) * Real.cos _
      rw [hr_eq]; nlinarith only [Real.neg_one_le_cos ((1 - (s : ℝ)) * φ_q + (s : ℝ) * φ_dest), hr_box_pos]
    · rw [hs]
      rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hdest_box_Sq hdest_in_Sq u
        rw [hu, hEq, hΨ_F, (hΦq_spec _ (hSq_sub_strip hx)).2.1]
        have hφ' : (1 - (u : ℝ)) * φ_dest + (u : ℝ) * φ_dest = φ_dest := by ring
        change -r_box ≤ ((1 - (u : ℝ)) * r_box + (u : ℝ) * (3 * r₀ / 2)) * Real.cos _
        rw [hφ', hcos_dest, mul_one]; nlinarith only [u.2.1, u.2.2, hr_box_pos, hr₀_pos]
      · rw [hu, hleg2_val, hΨ_F]
        have hdist : ‖coordinateToEuclidean (Y (β_in (unitInterval.symm u)))‖ < r_conn := by
          simpa [dist_zero_right] using (hβ_in (unitInterval.symm u)).2
        have h0_le : |Y (β_in (unitInterval.symm u)) 0| ≤ ‖coordinateToEuclidean (Y (β_in (unitInterval.symm u)))‖ := by
          have hsq : (Y (β_in (unitInterval.symm u)) 0) ^ 2 ≤ ‖coordinateToEuclidean (Y (β_in (unitInterval.symm u)))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
            change (Y (β_in (unitInterval.symm u)) 0) ^ 2 ≤
              (Y (β_in (unitInterval.symm u)) 0) ^ 2 + (Y (β_in (unitInterval.symm u)) 1) ^ 2 + (Y (β_in (unitInterval.symm u)) 2) ^ 2
            nlinarith only [sq_nonneg (Y (β_in (unitInterval.symm u)) 1), sq_nonneg (Y (β_in (unitInterval.symm u)) 2)]
          exact le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)
        have := (abs_le.mp h0_le).1
        change -r_box ≤ Y (β_in (unitInterval.symm u)) 0
        linarith only [this, hdist, hr_conn_box]
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hpa_Sg hend_2r0_Sg u
        rw [hu, hEq, hΨ_F, hΦg_Y_Sg _ hx]
        have hr' : (1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * (2 * r₀) = 2 * r₀ := by ring
        change -r_box ≤ ((1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * (2 * r₀)) * Real.cos _
        rw [hr']
        have h1 : -(2 * r₀) ≤ 2 * r₀ * Real.cos ((1 - (u : ℝ)) * φ_dest + (u : ℝ) * θ_end) := by
          nlinarith only [Real.neg_one_le_cos ((1 - (u : ℝ)) * φ_dest + (u : ℝ) * θ_end), hr₀_pos]
        linarith only [h1, hr_conn_gt3, hr_conn_box, hr₀_pos]
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hend_2r0_Sg hend_xP_Sg u
        rw [hu, hEq, hΨ_F, hΦg_Y_Sg _ hx]
        have hφ' : (1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end = θ_end := by ring
        change -r_box ≤ ((1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * x_P) * Real.cos _
        rw [hφ', hcos_end, mul_one]; nlinarith only [u.2.1, u.2.2, hr₀_pos, hxP_pos, hr_box_pos]
      · rw [hu, hleg5_val, hΨ_F]
        have h1 := (hσU u).2.1; dsimp [δ_nod] at h1; linarith only [h1, hr_box_pos, hx_P]
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_ρq_Sq hq_box_Sq u
        rw [hu, hEq, hΨ_F, (hΦq_spec _ (hSq_sub_strip hx)).2.1]
        have hφ' : (1 - (u : ℝ)) * φ_q + (u : ℝ) * φ_q = φ_q := by ring
        change -r_box ≤ ((1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box) * Real.cos _
        rw [hφ']
        have hprod : 0 ≤ ((1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box) * Real.cos φ_q :=
          mul_nonneg (by nlinarith only [u.2.1, u.2.2, hρq_pos, hr_box_pos]) hcos_φq.le
        linarith only [hprod, hr_box_pos]
  -- Step 9: Crossing parameters & single-crossing check!
  let D_ang : ℝ := φ_dest - φ_q
  have hD_pos : 0 < D_ang := by dsimp [D_ang, φ_dest]; linarith only [hφq_hi, hpi]
  let t_mid : ℝ := (θ_star - φ_q) / (2 * D_ang)
  let α_s : ℝ := 1 / (2 * D_ang)
  have hα_s_pos : 0 < α_s := div_pos one_pos (by linarith only [hD_pos])
  have ht_mid_pos : 0 < t_mid :=
    div_pos (by dsimp [θ_star]; linarith only [hφq_hi, hpi]) (by linarith only [hD_pos])
  have ht_mid_lt : t_mid < 1 / 2 := by
    dsimp [t_mid, D_ang]; rw [div_lt_div_iff₀ (by linarith only [hD_pos]) two_pos]
    dsimp [θ_star, φ_dest]; linarith only [hpi]
  let δ₀' : ℝ := min δ₀ (min (r_test - r_box) (min (r_box - r_lo)
    (min (t_mid / (2 * α_s)) ((1 / 2 - t_mid) / (2 * α_s)))))
  have hδ₀'_pos : 0 < δ₀' := lt_min hδ₀_pos (lt_min (sub_pos.mpr hr_test_box)
    (lt_min (sub_pos.mpr hr_lo_box) (lt_min (div_pos ht_mid_pos (by positivity))
      (div_pos (sub_pos.mpr ht_mid_lt) (by positivity)))))
  have hδ'_le : δ₀' ≤ δ₀ := min_le_left _ _
  have ht_lo : 0 < t_mid - α_s * δ₀' := by
    have h1 : δ₀' ≤ t_mid / (2 * α_s) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : α_s * δ₀' ≤ t_mid / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α_s)).mp h1; linarith only [this]
    linarith only [ht_mid_pos, h2]
  have ht_hi_half : t_mid + α_s * δ₀' < 1 / 2 := by
    have h1 : δ₀' ≤ (1 / 2 - t_mid) / (2 * α_s) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : α_s * δ₀' ≤ (1 / 2 - t_mid) / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α_s)).mp h1; linarith only [this]
    linarith only [ht_mid_lt, h2]
  have ht_hi : t_mid + α_s * δ₀' < 1 := by linarith only [ht_hi_half]
  have hγ_cross : ∀ s ∈ Icc (-δ₀') δ₀', γ (t_mid + α_s * s) = ξ ((s : ℂ) * I) := by
    intro s hs
    have ht_mem : t_mid + α_s * s ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by nlinarith only [ht_lo, hα_s_pos, hs.1], by nlinarith only [ht_hi_half, hα_s_pos, hs.2]⟩
    rw [hγ_p1 _ ht_mem]
    obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W
      hq_box_Sq hdest_box_Sq ⟨2 * (t_mid + α_s * s), by linarith only [ht_mem.1], by linarith only [ht_mem.2]⟩
    have hs_cb : (s : ℂ) * I ∈ closedBall (0 : ℂ) δ₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
      exact (abs_le.mpr hs).trans hδ'_le
    obtain ⟨hx2, hEq2⟩ := hξ_agree ((s : ℂ) * I) hs_cb
    rw [hEq1, hEq2]
    have hr_eq : (1 - 2 * (t_mid + α_s * s)) * r_box + 2 * (t_mid + α_s * s) * r_box =
        r_box + ((s : ℂ) * I).re := by simp; ring
    have hφ_eq : (1 - 2 * (t_mid + α_s * s)) * φ_q + 2 * (t_mid + α_s * s) * φ_dest =
        θ_star + 1 * ((s : ℂ) * I).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, one_mul]
      have hD_ne : φ_dest - φ_q ≠ 0 := hD_pos.ne'
      dsimp only [t_mid, α_s, D_ang]; field_simp [hD_ne]; ring
    congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_q
    exact Prod.ext hr_eq hφ_eq
  have hξ_inj' : ∀ s ∈ Icc (-δ₀') δ₀', s ≠ 0 → ξ ((s : ℂ) * I) ≠ ξ 0 := by
    intro s hs hs0 hEq
    have hs_cb : (s : ℂ) * I ∈ closedBall (0 : ℂ) δ₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
      exact (abs_le.mpr hs).trans hδ'_le
    have h := hξ_inj hs_cb (mem_closedBall_self hδ₀_pos.le) hEq
    have him := congrArg Complex.im h; simp at him; exact hs0 him
  have hξ0_val : ξ 0 = (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩).1 := by
    obtain ⟨_, hEq0⟩ := hξ_agree 0 (mem_closedBall_self hδ₀_pos.le)
    rw [hEq0]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_q; simp
  -- Unified disjointness check for any `(r, φ) ∈ S_q_box` with `r_lo ≤ r`, `φ ≤ θ_star`, and `r ≠ r_box ∨ φ = π`.
  have hmiss_p2 : ∀ (r φ : ℝ) (hx : (r, φ) ∈ S_q_box),
      r_lo ≤ r → φ ≤ θ_star → (r < r_box ∨ Real.cos φ < 0) →
      ∀ s : unitInterval, p₂ s ≠ (F ⟨Φ_q (r, φ), hΦq_W _ hx⟩).1 := by
    intro r φ hx hr_ge hφ_le hcase s hEq
    have hr_pos : 0 < r := by linarith only [hr_ge, hr_conn_lo, hr_conn_gt3, hr₀_pos]
    rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hdest_box_Sq hdest_in_Sq u
      rw [hu, hEq1] at hEq
      have hpair := hΦq_inj (hSq_sub_strip hx1) (hSq_sub_strip hx)
        (congrArg Subtype.val (F.injective (Subtype.ext hEq)))
      have hφ1 : φ = φ_dest := by have := (congrArg Prod.snd hpair).symm; dsimp only at this; linarith only [this]
      dsimp [θ_star, φ_dest] at hφ_le hφ1; linarith only [hφ_le, hφ1, hpi]
    · rw [hu] at hEq; dsimp only [leg2] at hEq
      have hm_eq : β_in (unitInterval.symm u) = Φ_q (r, φ) :=
        congrArg Subtype.val (F.injective (Subtype.ext hEq))
      have hdist : ‖coordinateToEuclidean (Y (Φ_q (r, φ)))‖ < r_conn := by
        rw [← hm_eq]; simpa [dist_zero_right] using (hβ_in (unitInterval.symm u)).2
      have hproj_le : r ≤ ‖coordinateToEuclidean (Y (Φ_q (r, φ)))‖ := by
        have h1 := otherHalfHorizProj_norm_le (coordinateToEuclidean (Y (Φ_q (r, φ))))
        have h2 : otherHalfHorizProj (coordinateToEuclidean (Y (Φ_q (r, φ)))) =
            (r : ℂ) * Complex.exp ((φ : ℂ) * I) := by
          rw [(hΦq_spec _ (hSq_sub_strip hx)).2.1]; exact otherHalfHorizProj_bandMap _
        rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1
      linarith only [hr_ge, hr_conn_lo, hdist, hproj_le]
    · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hpa_Sg hend_2r0_Sg u
      rw [hu, hEq1] at hEq
      have hm_eq : Φ_g ((1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * (2 * r₀),
          (1 - (u : ℝ)) * φ_dest + (u : ℝ) * θ_end) = Φ_q (r, φ) :=
        congrArg Subtype.val (F.injective (Subtype.ext hEq))
      have hπ := congrArg (fun m => ‖spatialGraphProjection 0 1 (Y m)‖) hm_eq
      rw [hΦg_Y_Sg _ hx1, (hΦq_spec _ (hSq_sub_strip hx)).2.1] at hπ
      dsimp only at hπ
      have hr1 : (1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * (2 * r₀) = 2 * r₀ := by ring
      rw [hr1, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hr₀_pos]),
        norm_spatialGraphProjection_otherHalfBandMap hr_pos.le] at hπ
      linarith only [hπ, hr_ge, hr_conn_lo, hr_conn_gt3, hr₀_pos]
    · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSg_conv hΦg_cont_Sg hΦg_W hend_2r0_Sg hend_xP_Sg u
      rw [hu, hEq1] at hEq
      have hm_eq : Φ_g ((1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * x_P,
          (1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end) = Φ_q (r, φ) :=
        congrArg Subtype.val (F.injective (Subtype.ext hEq))
      have hY_eq := congrArg Y hm_eq
      rw [hΦg_Y_Sg _ hx1, (hΦq_spec _ (hSq_sub_strip hx)).2.1] at hY_eq
      dsimp only at hY_eq
      set r_u : ℝ := (1 - (u : ℝ)) * (2 * r₀) + (u : ℝ) * x_P
      have hru_pos : 0 < r_u := by
        dsimp [r_u]
        rcases lt_or_ge (u : ℝ) 1 with hu1 | hu1
        · nlinarith only [u.2.1, hu1, hr₀_pos, hxP_pos]
        · nlinarith only [u.2.2, hu1, hr₀_pos, hxP_pos]
      have hφ_u : (1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end = θ_end := by ring
      rw [hφ_u] at hY_eq
      have hg_b := hg_bet (r, φ) (hSq_sub_strip hx)
      exact cm1_nba_caseB_leg4_miss hB rfl rfl hru_pos hr_pos
        ⟨(hSq_sub_strip hx).1.1.le, (hSq_sub_strip hx).1.2.le⟩ hx.2.1 hφ_le
        (hSq_sub_strip hx).2.1 hθend_eq hY_eq hg_b.1 hg_b.2
    · rw [hu] at hEq; dsimp only [leg5] at hEq
      have hm_eq : σ_U u = Φ_q (r, φ) := congrArg Subtype.val (F.injective (Subtype.ext hEq))
      have h0_gt : (x_P + r_box) / 2 < Y (Φ_q (r, φ)) 0 := by
        rw [← hm_eq]; have := (hσU u).2.1; dsimp [δ_nod] at this; linarith only [this]
      rw [(hΦq_spec _ (hSq_sub_strip hx)).2.1] at h0_gt
      change (x_P + r_box) / 2 < r * Real.cos φ at h0_gt
      rcases hcase with hr_lt | hcos_neg
      · have hle : r * Real.cos φ ≤ r := by nlinarith only [Real.cos_le_one φ, hr_pos]
        linarith only [h0_gt, hle, hr_lt, hx_P]
      · have hle : r * Real.cos φ < 0 := mul_neg_of_pos_of_neg hr_pos hcos_neg
        linarith only [h0_gt, hle, hr_box_pos, hx_P]
    · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hq_ρq_Sq hq_box_Sq u
      rw [hu, hEq1] at hEq
      have hpair := hΦq_inj (hSq_sub_strip hx1) (hSq_sub_strip hx)
        (congrArg Subtype.val (F.injective (Subtype.ext hEq)))
      have hr1 : r = (1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box := (congrArg Prod.fst hpair).symm
      have hφ1 : φ = φ_q := by have := (congrArg Prod.snd hpair).symm; dsimp only at this; linarith only [this]
      rcases hcase with hr_lt | hcos_neg
      · nlinarith only [hr_lt, hr1, u.2.1, u.2.2, hx_P, hxP_le_ρq]
      · rw [hφ1] at hcos_neg; linarith only [hcos_neg, hcos_φq]
  have hγ_away : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (t_mid - α_s * δ₀') (t_mid + α_s * δ₀') → γ t ≠ ξ 0 := by
    intro t ht hnot hEq
    by_cases ht_half : t ≤ 1 / 2
    · rw [hγ_p1 t ⟨ht.1, ht_half⟩, hξ0_val] at hEq
      obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W
        hq_box_Sq hdest_box_Sq ⟨2 * t, by linarith only [ht.1], by linarith only [ht_half]⟩
      rw [hEq1] at hEq
      have hpair := hΦq_inj (hSq_sub_strip hx1) (hSq_sub_strip (hSrect_sub hcenter))
        (congrArg Subtype.val (F.injective (Subtype.ext hEq)))
      have hφ_eq := congrArg Prod.snd hpair; dsimp only at hφ_eq
      have ht_eq : t = t_mid := by
        have hD_ne : φ_dest - φ_q ≠ 0 := hD_pos.ne'
        dsimp only [t_mid, D_ang]
        rw [eq_div_iff (mul_ne_zero two_ne_zero hD_ne)]
        linear_combination hφ_eq
      exact hnot ⟨by rw [ht_eq]; linarith only [mul_pos hα_s_pos hδ₀'_pos],
        by rw [ht_eq]; linarith only [mul_pos hα_s_pos hδ₀'_pos]⟩
    · push Not at ht_half
      rw [hγ_p2 t ⟨ht_half.le, ht.2⟩, hξ0_val] at hEq
      exact hmiss_p2 r_box θ_star (hSrect_sub hcenter) hr_lo_box.le le_rfl
        (Or.inr (by rw [hcos_star]; norm_num)) ⟨2 * t - 1, by linarith only [ht_half], by linarith only [ht.2]⟩ hEq
  have hmiss_γ : ∀ (r φ : ℝ) (hx : (r, φ) ∈ S_q_box),
      r_lo ≤ r → φ ≤ θ_star → (r ≠ r_box ∨ φ = Real.pi) → (r < r_box ∨ Real.cos φ < 0) →
      (F ⟨Φ_q (r, φ), hΦq_W _ hx⟩).1 ∈ ball (0 : ℂ) 1 \ range γ := by
    intro r φ hx hr_ge hφ_le hnot_arc hcase
    refine ⟨(F ⟨Φ_q (r, φ), hΦq_W _ hx⟩).2, ?_⟩
    rintro ⟨t, ht⟩
    rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs] at ht
      obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W
        hq_box_Sq hdest_box_Sq s
      rw [hEq1] at ht
      have hpair := hΦq_inj (hSq_sub_strip hx1) (hSq_sub_strip hx)
        (congrArg Subtype.val (F.injective (Subtype.ext ht)))
      have hr1 : r = r_box := by have := (congrArg Prod.fst hpair).symm; dsimp only at this; linarith only [this]
      have hφ1 : φ = (1 - (s : ℝ)) * φ_q + (s : ℝ) * φ_dest := (congrArg Prod.snd hpair).symm
      rcases hnot_arc with hne | hpi_eq
      · exact hne hr1
      · have hdest_gt : 3 * Real.pi / 2 < φ_dest := by dsimp [φ_dest]; nlinarith only [hN1_r, hpi]
        rcases lt_or_ge (s : ℝ) 1 with hs1 | hs1
        · nlinarith only [hpi_eq, hφ1, s.2.1, hs1, hφq_lo, hdest_gt, hpi]
        · nlinarith only [hpi_eq, hφ1, s.2.2, hs1, hφq_lo, hdest_gt, hpi]
    · rw [hs] at ht
      exact hmiss_p2 r φ hx hr_ge hφ_le hcase s ht
  -- Step 10: Outer and inner escapes!
  have hx_test_star : (r_test, θ_star) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hr_test_box, hr₀_pos], hr_test_xP.le.trans hxP_le_ρq⟩,
     ⟨by dsimp [θ_star]; nlinarith only [hN1_r, hpi], by dsimp [θ_star, φ_dest]; linarith only [hpi]⟩⟩
  have hx_lo_star : (r_lo, θ_star) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_lo, hr₀_pos], (hr_lo_box.trans (hx_P.trans_le hxP_le_ρq)).le⟩,
     ⟨by dsimp [θ_star]; nlinarith only [hN1_r, hpi], by dsimp [θ_star, φ_dest]; linarith only [hpi]⟩⟩
  have hx_lo_pi : (r_lo, Real.pi) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_lo, hr₀_pos], (hr_lo_box.trans (hx_P.trans_le hxP_le_ρq)).le⟩,
     ⟨le_rfl, by dsimp [φ_dest]; nlinarith only [hN1_r, hpi]⟩⟩
  have hx_test_pi : (r_test, Real.pi) ∈ S_q_box :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hr_test_box, hr₀_pos], hr_test_xP.le.trans hxP_le_ρq⟩,
     ⟨le_rfl, by dsimp [φ_dest]; nlinarith only [hN1_r, hpi]⟩⟩
  have hesc_pos : ∀ ε ∈ Ioc (0 : ℝ) (δ₀' / 4),
      ∃ w ∈ ball (0 : ℂ) 1, Ψ w 0 < -r_box ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (ε : ℂ)) w := by
    intro ε ⟨hε_p, hε_le⟩
    have hε_cb : (ε : ℂ) ∈ closedBall (0 : ℂ) δ₀ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε_p.le]
      linarith only [hε_le, hδ'_le, hδ₀'_pos]
    obtain ⟨hx_e, hξ_e⟩ := hξ_agree (ε : ℂ) hε_cb
    have hx_e' : (r_box + ε, θ_star) ∈ S_q_box := by have := hSrect_sub hx_e; simpa using this
    let seg := cm1_nba_polar_segment_path (F := F) hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_e' hx_test_star
    refine ⟨(F ⟨Φ_q (r_test, θ_star), hΦq_W _ hx_test_star⟩).1,
      (F ⟨Φ_q (r_test, θ_star), hΦq_W _ hx_test_star⟩).2, ?_, ?_⟩
    · rw [hΨ_F, (hΦq_spec _ (hSq_sub_strip hx_test_star)).2.1]
      change r_test * Real.cos θ_star < -r_box; rw [hcos_star]; linarith only [hr_test_box]
    · have hstart : ξ (ε : ℂ) = (F ⟨Φ_q (r_box + ε, θ_star), hΦq_W _ hx_e'⟩).1 := by
        rw [hξ_e]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_q; simp
      rw [hstart]
      refine ⟨seg, fun u => ?_⟩
      obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W
        hx_e' hx_test_star u
      rw [hEq_u]
      have hr_gt : r_box < (1 - (u : ℝ)) * (r_box + ε) + (u : ℝ) * r_test := by
        rcases lt_or_ge (u : ℝ) 1 with hu1 | hu1
        · nlinarith only [u.2.1, hu1, hε_p, hr_test_box]
        · nlinarith only [u.2.2, hu1, hε_p, hr_test_box]
      have hφ_eq : (1 - (u : ℝ)) * θ_star + (u : ℝ) * θ_star = θ_star := by ring
      exact hmiss_γ _ _ hx_u (by linarith only [hr_lo_box, hr_gt]) hφ_eq.le
        (Or.inl hr_gt.ne') (Or.inr (by rw [hφ_eq, hcos_star]; norm_num))
  have hesc_neg : ∀ ε ∈ Ioc (0 : ℝ) (δ₀' / 4),
      ∃ w ∈ ball (0 : ℂ) 1, Ψ w 0 < -r_box ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (-(ε : ℂ))) w := by
    intro ε ⟨hε_p, hε_le⟩
    have hε_cb : -(ε : ℂ) ∈ closedBall (0 : ℂ) δ₀ := by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_p.le]
      linarith only [hε_le, hδ'_le, hδ₀'_pos]
    obtain ⟨hx_e, hξ_e⟩ := hξ_agree (-(ε : ℂ)) hε_cb
    have hx_e' : (r_box - ε, θ_star) ∈ S_q_box := by
      have := hSrect_sub hx_e; simpa [sub_eq_add_neg] using this
    have hδ'_lo : δ₀' ≤ r_box - r_lo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    let s1 := cm1_nba_polar_segment_path (F := F) hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_e' hx_lo_star
    let s2 := cm1_nba_polar_segment_path (F := F) hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_lo_star hx_lo_pi
    let s3 := cm1_nba_polar_segment_path (F := F) hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_lo_pi hx_test_pi
    have hj1 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_q (r_box - ε, θ_star), hΦq_W _ hx_e'⟩).1
        (F ⟨Φ_q (r_lo, θ_star), hΦq_W _ hx_lo_star⟩).1 := ⟨s1, fun u => by
      obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_e' hx_lo_star u
      rw [hEq_u]
      have hr_lt : (1 - (u : ℝ)) * (r_box - ε) + (u : ℝ) * r_lo < r_box := by
        rcases lt_or_ge (u : ℝ) 1 with hu1 | hu1
        · nlinarith only [u.2.1, hu1, hε_p, hr_lo_box]
        · nlinarith only [u.2.2, hu1, hε_p, hr_lo_box]
      have hr_ge : r_lo ≤ (1 - (u : ℝ)) * (r_box - ε) + (u : ℝ) * r_lo := by
        nlinarith only [u.2.1, u.2.2, hε_le, hδ'_lo, hδ₀'_pos]
      have hφ_eq : (1 - (u : ℝ)) * θ_star + (u : ℝ) * θ_star = θ_star := by ring
      exact hmiss_γ _ _ hx_u hr_ge hφ_eq.le (Or.inl hr_lt.ne) (Or.inl hr_lt)⟩
    have hj2 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_q (r_lo, θ_star), hΦq_W _ hx_lo_star⟩).1
        (F ⟨Φ_q (r_lo, Real.pi), hΦq_W _ hx_lo_pi⟩).1 := ⟨s2, fun u => by
      obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_lo_star hx_lo_pi u
      rw [hEq_u]
      have hr_eq : (1 - (u : ℝ)) * r_lo + (u : ℝ) * r_lo = r_lo := by ring
      have hφ_le : (1 - (u : ℝ)) * θ_star + (u : ℝ) * Real.pi ≤ θ_star := by
        have hlt : Real.pi ≤ θ_star := by dsimp [θ_star]; nlinarith only [hN1_r, hpi]
        nlinarith only [u.2.1, u.2.2, hlt]
      exact hmiss_γ _ _ hx_u hr_eq.ge hφ_le (Or.inl (by rw [hr_eq]; exact hr_lo_box.ne))
        (Or.inl (by rw [hr_eq]; exact hr_lo_box))⟩
    have hj3 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_q (r_lo, Real.pi), hΦq_W _ hx_lo_pi⟩).1
        (F ⟨Φ_q (r_test, Real.pi), hΦq_W _ hx_test_pi⟩).1 := ⟨s3, fun u => by
      obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSq_conv (hΦq_cont.mono hSq_sub_strip) hΦq_W hx_lo_pi hx_test_pi u
      rw [hEq_u]
      have hr_ge : r_lo ≤ (1 - (u : ℝ)) * r_lo + (u : ℝ) * r_test := by
        nlinarith only [u.2.1, u.2.2, hr_lo_box, hr_test_box]
      have hφ_eq : (1 - (u : ℝ)) * Real.pi + (u : ℝ) * Real.pi = Real.pi := by ring
      exact hmiss_γ _ _ hx_u hr_ge (by rw [hφ_eq]; dsimp [θ_star]; nlinarith only [hN1_r, hpi])
        (Or.inr hφ_eq) (Or.inr (by rw [hφ_eq, Real.cos_pi]; norm_num))⟩
    refine ⟨(F ⟨Φ_q (r_test, Real.pi), hΦq_W _ hx_test_pi⟩).1,
      (F ⟨Φ_q (r_test, Real.pi), hΦq_W _ hx_test_pi⟩).2, ?_, ?_⟩
    · rw [hΨ_F, (hΦq_spec _ (hSq_sub_strip hx_test_pi)).2.1]
      change r_test * Real.cos Real.pi < -r_box; rw [Real.cos_pi]; linarith only [hr_test_box]
    · have hstart : ξ (-(ε : ℂ)) = (F ⟨Φ_q (r_box - ε, θ_star), hΦq_W _ hx_e'⟩).1 := by
        rw [hξ_e]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_q
        simp [sub_eq_add_neg]
      rw [hstart]
      exact (hj1.trans hj2).trans hj3
  exact cm1_loop_minp_single_crossing_contradiction (hharm 0)
    (F ⟨Φ_q (r_box, θ_star), hΦq_W _ (hSrect_sub hcenter)⟩).2 hnc
    hγ_cont hγ_per hγ_ball hγ_ge hξ_fd hδ₀'_pos hα_s_pos ht_lo ht_hi
    hγ_cross hξ_inj' hγ_away hesc_pos hesc_neg

/-! ### 4. Top-level `(NBA)` discharge from `CM1TheoremIII24Statement` -/

/-- Finite strict-decrease dichotomy between consecutive sheet heights `s 1 > s 2 > … > s (M + 1)`. -/
private lemma cm1_nba_sheet_dichotomy {s : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    {z : ℝ} (hlo : s (M + 1) < z) (hhi : z < s 1) :
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ M ∧ z = s k) ∨
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ s (k + 1) < z ∧ z < s k) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact Or.inr ⟨1, le_rfl, le_rfl, hlo, hhi⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rcases lt_trichotomy z (s (m + 1)) with hlt | heq | hgt
      · exact Or.inr ⟨m + 1, by omega, le_rfl, hlo, hlt⟩
      · exact Or.inl ⟨m + 1, by omega, le_rfl, heq⟩
      · rcases ih hm1 hgt with ⟨k, hk1, hk2, hzk⟩ | ⟨k, hk1, hk2, h1, h2⟩
        · exact Or.inl ⟨k, hk1, by omega, hzk⟩
        · exact Or.inr ⟨k, hk1, by omega, h1, h2⟩

/-- **Complete unconditional `(NBA)` discharge from `CM1TheoremIII24Statement`!**
Produces universal constants `d₁ ≥ 8` and `0 < d₂ ≤ 1` such that on any closed embedded regular
minimal disk `U ⊆ M` containing an injective strictly decreasing `(N₁ + 8)`-valued
`AlmostFlatMultigraph` `(Ψ_g, u_g)` over `(r_g_in, r_g_out) × (-π, (2N₁ + 15)π)` with gradient
`ε_g ≤ min (d₂ / 100) otherHalfEpsS`, height `|u_g| ≤ r₀`, radii
`r_g_in < (2/5) * r₀`, `otherHalfCs * r₀ < r_box < x_P`, `(8/5) * r_out < r_g_out`, and boundary
clearance `(d₁ / 5) * r_out + r₀ ≤ dist (X m) 0` on `frontier U`, the exact `hNBA_between`
hypothesis consumed by `CM1PropI016.cm1_prop_I016_spacer_disk_package` holds! -/
theorem cm1_prop_I016_nba_of_cm1_thmIII24 (hIII24 : CM1TheoremIII24Statement) :
    ∃ (d₁ d₂ : ℝ), 8 ≤ d₁ ∧ 0 < d₂ ∧ d₂ ≤ 1 ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
        IsClosedEmbedding Y →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        ∀ (U : Set M), IsOpen U →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        ∀ (Ψ_g : ℂ → M) (u_g : ℂ → ℝ) (r_g_in r_g_out : ℝ) (N₁ : ℕ) (ε_g : ℝ),
          1 ≤ N₁ → 0 < r_g_in → 0 < ε_g → ε_g ≤ d₂ / 100 → ε_g ≤ otherHalfEpsS →
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N₁ + 8) ε_g →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), Ψ_g w ∈ U) →
          InjOn Ψ_g (almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8)) →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8),
            w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) →
            u_g (w + logarithmicGraphStep) < u_g w) →
          ∀ (r₀ r_box x_P r_out : ℝ),
            r_g_in < (2 / 5 : ℝ) * r₀ →
            otherHalfCs * r₀ < r_box →
            r_box < x_P →
            (8 / 5 : ℝ) * r_out < r_g_out →
            (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), |u_g w| ≤ r₀) →
            (∀ m ∈ frontier U, (d₁ / 5) * r_out + r₀ ≤ dist (coordinateToEuclidean (Y m)) 0) →
            let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
            let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
            let N_x := {m ∈ closure U | Y m 0 = x_P}
            ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
              ‖spatialGraphProjection 0 1 (Y q)‖ < r_out →
              let ρ_q := ‖spatialGraphProjection 0 1 (Y q)‖
              let α_q := Complex.arg (spatialGraphProjection 0 1 (Y q))
              ¬ (u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) < Y q 2 ∧
                 Y q 2 < u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I)) := by
  obtain ⟨d₁, d₂, hd₁, hd₂_pos, hd₂_le, hIII24_body⟩ := hIII24
  refine ⟨d₁, d₂, hd₁, hd₂_pos, hd₂_le, ?_⟩
  intro M _ _ _ _ Y embedded regular minimal U hUopen hUdisk
    Ψ_g u_g r_g_in r_g_out N₁ ε_g hN₁ hrg_pos hε_pos hε_d₂ hε_epsS
    mg hΨ_U hΨ_inj hdec r₀ r_box x_P r_out hr₀_margin hr_conn_box hx_P hrout_margin hcone hfr_away
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr₀_pos : 0 < r₀ := by linarith only [hrg_pos, hr₀_margin]
  have hr₀_in : r_g_in < r₀ := by linarith only [hr₀_margin, hr₀_pos]
  have hCs_gt3 : 3 < otherHalfCs := by
    unfold otherHalfCs; have hC := universalStableCurvatureConstant_ge_one; linarith only [hC]
  have hr_box_pos : 0 < r_box := by nlinarith only [hCs_gt3, hr₀_pos, hr_conn_box]
  have hxP_pos : 0 < x_P := hr_box_pos.trans hx_P
  have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN18_cast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
  intro y_t y_b N_x q hq_comp hq_rad ρ_q α_q ⟨hq_lo_all, hq_hi_all⟩
  have hq_Nx : q ∈ N_x := by
    rcases hq_comp with h | h
    · exact connectedComponentIn_subset N_x _ h
    · exact connectedComponentIn_subset N_x _ h
  have hxP_le_ρq : x_P ≤ ρ_q := by
    have hre : (spatialGraphProjection 0 1 (Y q)).re = x_P := hq_Nx.2
    exact hre ▸ Complex.re_le_norm _
  have hrout_pos : 0 < r_out := lt_of_lt_of_le hxP_pos (hxP_le_ρq.trans hq_rad.le)
  have hrout_lt : r_out < r_g_out := by linarith only [hrout_margin, hrout_pos]
  -- Dichotomy on `s k := u_g (log ρ_q + (2 k π + α_q) i)` for `1 ≤ k ≤ N₁ + 5`.
  let s : ℕ → ℝ := fun k =>
    u_g ((Real.log ρ_q : ℂ) + ((2 * (k : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I)
  have hhi1 : Y q 2 < s 1 := by simpa [s] using hq_hi_all
  have hlo1 : s ((N₁ + 4) + 1) < Y q 2 := by simpa [s, Nat.add_assoc] using hq_lo_all
  rcases cm1_nba_sheet_dichotomy (s := s) (M := N₁ + 4) (by omega) hlo1 hhi1 with
    ⟨k, hk_lo, hk_hi, hzk⟩ | ⟨k, hk_lo, hk_hi, hzk_lo, hzk_hi⟩
  · -- Case A: `q` lies on an interior sheet `k ∈ {2, …, N₁ + 4}` of `Σ_g`!
    exact cm1_nodal_avoids_between_sheets_caseA embedded regular minimal hUopen hUdisk hN₁ hrg_pos
      mg hΨ_U hΨ_inj (by nlinarith only [hr₀_in, hr_conn_box, hCs_gt3, hr₀_pos]) hx_P hrout_lt
      hq_comp hq_rad hk_lo hk_hi hzk
  · -- Case B: `Y q` lies strictly between sheet `k` and sheet `k + 1`; apply `thinSlab_local_horiz_graph_of_cm1_thmIII24`!
    obtain ⟨D_U, hDU⟩ := hUdisk
    let N_V : M → 𝔼 := fun m => euclideanUnitChartNormal (Y ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m)
    have hNV_unit : ∀ m ∈ U, TubeUnitNormalAt Y m (N_V m) := fun m _ =>
      tubeUnitNormalAt_chart (regular m) (mem_chart_source ℂ m)
    have hε_milli : ε_g ≤ 1 / 1000 := hε_epsS.trans (by unfold otherHalfEpsS; norm_num)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hfr_bridge : ∀ ρ ∈ Ioo r₀ r_out,
        ∀ φ ∈ Ioo (Real.pi / 2) ((2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2),
        let z_mid := (u_g ((Real.log ρ : ℂ) + (φ : ℂ) * I) +
          u_g ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I)) / 2
        ∀ m ∈ frontier U, (d₁ / 5) * ρ ≤ dist (coordinateToEuclidean (Y m))
          (coordinateToEuclidean ![0, 0, z_mid]) := by
      intro ρ hρ φ hφ z_mid m hm
      have hρ_pos : 0 < ρ := hr₀_pos.trans hρ.1
      have hw1 : (Real.log ρ : ℂ) + (φ : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
        refine ⟨?_, ?_, by simp; linarith only [hφ.1, hpi], by simp; nlinarith only [hφ.2, hpi]⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact Real.log_lt_log hrg_pos (hr₀_in.trans hρ.1)
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact Real.log_lt_log hρ_pos (hρ.2.trans hrout_lt)
      have hw2 : (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I ∈
          almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
        refine ⟨?_, ?_, by simp; linarith only [hφ.1, hpi], by simp; nlinarith only [hφ.2, hpi]⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact Real.log_lt_log hrg_pos (hr₀_in.trans hρ.1)
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact Real.log_lt_log hρ_pos (hρ.2.trans hrout_lt)
      have hzmid_le : |z_mid| ≤ r₀ := by
        have h1 := abs_le.mp (hcone _ hw1)
        have h2 := abs_le.mp (hcone _ hw2)
        exact abs_le.mpr ⟨by dsimp [z_mid]; linarith only [h1.1, h2.1],
          by dsimp [z_mid]; linarith only [h1.2, h2.2]⟩
      have hshift_norm : dist (coordinateToEuclidean ![0, 0, z_mid]) 0 = |z_mid| := by
        rw [dist_zero_right, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
      have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean ![0, 0, z_mid]) 0
      have hfm := hfr_away m hm
      have hρ_le : (d₁ / 5) * ρ ≤ (d₁ / 5) * r_out :=
        mul_le_mul_of_nonneg_left hρ.2.le (by linarith only [hd₁])
      linarith only [htri, hshift_norm, hzmid_le, hfm, hρ_le]
    obtain ⟨hLoc, hNV_ne⟩ := thinSlab_local_horiz_graph_of_cm1_thmIII24
      embedded regular minimal hUopen D_U hDU hNV_unit hrg_pos mg hΨ_U hdec
      hr₀_pos hr₀_margin hrout_margin
      (by linarith only [hpi3])
      (by rw [hN18_cast]; nlinarith only [hpi3])
      hd₁ hd₂_pos hIII24_body hε_pos hε_d₂ hε_milli hfr_bridge
    have haway_out : ∀ m ∈ frontier U, r_out + r₀ ≤ dist (coordinateToEuclidean (Y m)) 0 := fun m hm => by
      have hfm := hfr_away m hm
      have h1 : r_out ≤ (d₁ / 5) * r_out := by nlinarith only [hd₁, hrout_pos]
      linarith only [hfm, h1]
    exact cm1_nodal_avoids_between_sheets_caseB embedded regular minimal hUopen ⟨D_U, hDU⟩
      hN₁ hrg_pos hε_pos hε_epsS mg hΨ_U hdec hr₀_in hr_conn_box hx_P hrout_lt hcone haway_out
      hLoc hNV_ne hq_comp hq_rad hk_lo hk_hi hzk_lo hzk_hi

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_nodal_avoids_between_sheets_caseB
#print axioms TwoAxisHelicoid.cm1_prop_I016_nba_of_cm1_thmIII24

