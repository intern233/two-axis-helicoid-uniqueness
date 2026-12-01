import TwoAxisHelicoid.CM1PushoffLoopSlab
import TwoAxisHelicoid.CM1PushoffNodal

/-!
# CM I Push-off 4-Region Smooth Loop

Assembles the smooth embedded 4-region push-off loop `(φ, n)` around a strictly decreasing
`(N₁ + 6)`-valued horizontal `AlmostFlatMultigraph` `(Ψ_g, u_g)` inside a transverse closed
minimal disk `U ⊆ M`:

1. `cm1PushoffInnerStrip`: canonical interior strip `K_in_M ⊆ U` connecting
   `y_t = Ψ_g(log x_P + 2πi)` and `y_b = Ψ_g(log x_P + 2(N₁+5)πi)`.
2. `cm1_pushoff_four_region_loop`: builds the conformal sub-disk `D_sub ⊂ W ⊆ U`, applies
   `cm1_harmonic_disjoint_nodal_branches` + `cm1_four_region_loop_with_slab` to obtain
   `(φ, n)` inside `X '' U` with strict positive margins `(δ_g, δ_sign, δ_hf, δ_av, δ_rad, δ_slab)`
   for `(P_side)`, connected near-slab arc `[t_far, 1]`, and arbitrary closed-set avoidance `S_av`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Modular sub-disk conformal chart and radial non-criticality helpers -/

/-- Builds the conformal sub-disk `(W, F, Ψ_c, N_c)` and closed topological disk `D ⊂ ball 0 1`
containing `K_in_M` in its interior and mapping `frontier D` outside `R_F'`. -/
private theorem cm1_pushoff_subdisk_chart
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_S R_F' : ℝ} (hRF'_hi : R_F' < R_S)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S)
    {K_in_M : Set M} (hKinM_comp : IsCompact K_in_M) (hKinM_conn : IsConnected K_in_M)
    (hKinM_U : K_in_M ⊆ U) :
    ∃ (W : TopologicalSpace.Opens M) (F : W ≃ₜ ball (0 : ℂ) 1) (Ψ_c : ℂ → Fin 3 → ℝ) (N_c : ℂ → 𝔼)
      (D : Set ℂ) (H_D : closedBall (0 : ℂ) 1 ≃ₜ D),
      K_in_M ⊆ (W : Set M) ∧ (W : Set M) ⊆ U ∧
      ContDiffOn ℝ ∞ Ψ_c (ball (0 : ℂ) 1) ∧ ContDiffOn ℝ ∞ N_c (ball (0 : ℂ) 1) ∧
      InjOn Ψ_c (ball (0 : ℂ) 1) ∧
      (∀ i : Fin 3, HarmonicOnNhd (fun w => Ψ_c w i) (ball (0 : ℂ) 1)) ∧
      (∀ w (hw : w ∈ ball (0 : ℂ) 1),
        Ψ_c w = Y (F.symm ⟨w, hw⟩).1 ∧ Injective (fderiv ℝ Ψ_c w) ∧ ‖N_c w‖ = 1 ∧
        (∀ v : ℂ, ⟪N_c w, coordinateToEuclidean (fderiv ℝ Ψ_c w v)⟫ = 0) ∧
        TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N_c w)) ∧
      IsCompact D ∧ D ⊆ ball (0 : ℂ) 1 ∧
      (∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H_D z).1 ∈ interior D) ∧
      IsPreconnected Dᶜ ∧ IsConnected (frontier D) ∧
      (∀ z ∈ frontier D, R_F' < ‖coordinateToEuclidean (Ψ_c z)‖) ∧
      let K_in : Set ℂ := (Subtype.val ∘ F) '' {m : W | m.1 ∈ K_in_M}
      K_in ⊆ interior D ∧ IsCompact K_in ∧ IsConnected K_in := by
  classical
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp embedded.continuous
  obtain ⟨D_U, hDU⟩ := hUdisk
  let V_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let e_ball_U : ball (0 : ℂ) 1 ≃ₜ V_U :=
    { toFun := fun z => ⟨(D_U ⟨z.1, ball_subset_closedBall z.2⟩).1, (hDU ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2⟩
      invFun := fun m => ⟨(D_U.symm ⟨m.1, subset_closure m.2⟩).1,
        (hDU (D_U.symm ⟨m.1, subset_closure m.2⟩)).mpr (by
          have hmU : m.1 ∈ U := m.2
          have h := congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure hmU⟩)
          simpa only [h] using hmU)⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (D_U.symm ⟨(D_U ⟨z.1, ball_subset_closedBall z.2⟩).1, _⟩).1 = z.1
        exact congrArg Subtype.val (D_U.symm_apply_apply ⟨z.1, ball_subset_closedBall z.2⟩)
      right_inv := fun m => by
        apply Subtype.ext
        have hmU : m.1 ∈ U := m.2
        change (D_U ⟨(D_U.symm ⟨m.1, subset_closure hmU⟩).1, _⟩).1 = m.1
        exact congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure hmU⟩)
      continuous_toFun := (continuous_subtype_val.comp (D_U.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (D_U.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let T_U : V_U ≃ₜ ℂ := e_ball_U.symm.trans cm1BallHomeomorphComplex
  have hr_cut_ex : ∃ r_cut ∈ Ioo (0 : ℝ) 1,
      (∀ z : closedBall (0 : ℂ) 1, r_cut ≤ ‖z.1‖ → R_F' < ‖X (D_U z).1‖) ∧
      (∀ m (hm : m ∈ K_in_M), ‖(D_U.symm ⟨m, subset_closure (hKinM_U hm)⟩).1‖ < r_cut) := by
    have hK_ball : ∀ m (hm : m ∈ K_in_M), ‖(D_U.symm ⟨m, subset_closure (hKinM_U hm)⟩).1‖ < 1 := fun m hm => by
      have hmU := hKinM_U hm
      have h1 := (hDU (D_U.symm ⟨m, subset_closure hmU⟩)).mpr (by
        have := congrArg Subtype.val (D_U.apply_symm_apply ⟨m, subset_closure hmU⟩)
        simpa only [this] using hmU)
      exact mem_ball_zero_iff.mp h1
    let g_r : closedBall (0 : ℂ) 1 → ℝ := fun z => ‖X (D_U z).1‖
    have hg_r_cont : Continuous g_r := hXcont.norm.comp (continuous_subtype_val.comp D_U.continuous)
    have hcomp_bad : IsCompact {z : closedBall (0 : ℂ) 1 | g_r z ≤ R_F'} := by
      have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
      exact (isClosed_le hg_r_cont continuous_const).isCompact
    have hbad_lt1 : ∀ z : closedBall (0 : ℂ) 1, g_r z ≤ R_F' → ‖z.1‖ < 1 := by
      intro z hz
      by_contra hge; push Not at hge
      have h1 : ‖z.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.2) hge
      have hnotU : (D_U z).1 ∉ U := fun hU => by
        have := mem_ball_zero_iff.mp ((hDU z).mpr hU); linarith
      have hfr : (D_U z).1 ∈ frontier U := ⟨(D_U z).2, by rw [hUopen.interior_eq]; exact hnotU⟩
      have hnorm : ‖X (D_U z).1‖ = R_S := by
        change ‖coordinateToEuclidean (Y (D_U z).1)‖ = R_S
        exact mem_sphere_zero_iff_norm.mp (hUfr _ hfr)
      change ‖X (D_U z).1‖ ≤ R_F' at hz
      linarith
    have hmax_bad : ∃ r₁ < (1 : ℝ), 0 ≤ r₁ ∧ ∀ z : closedBall (0 : ℂ) 1, g_r z ≤ R_F' → ‖z.1‖ ≤ r₁ := by
      by_cases hne : ({z : closedBall (0 : ℂ) 1 | g_r z ≤ R_F'}).Nonempty
      · obtain ⟨z₀, hz₀, hmax⟩ := hcomp_bad.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
        exact ⟨‖z₀.1‖, hbad_lt1 z₀ hz₀, norm_nonneg _, fun z hz => hmax hz⟩
      · exact ⟨0, zero_lt_one, le_rfl, fun z hz => absurd ⟨z, hz⟩ hne⟩
    have hmax_K : ∃ r₂ < (1 : ℝ), 0 ≤ r₂ ∧
        ∀ m (hm : m ∈ K_in_M), ‖(D_U.symm ⟨m, subset_closure (hKinM_U hm)⟩).1‖ ≤ r₂ := by
      let fK : K_in_M → ℝ := fun m => ‖(D_U.symm ⟨m.1, subset_closure (hKinM_U m.2)⟩).1‖
      have hfK_cont : Continuous fK :=
        continuous_subtype_val.norm.comp (D_U.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
      have : CompactSpace K_in_M := isCompact_iff_compactSpace.mp hKinM_comp
      obtain ⟨m₀, hm₀⟩ := hKinM_conn.nonempty
      obtain ⟨m_max, -, hm_max⟩ := isCompact_univ.exists_isMaxOn ⟨⟨m₀, hm₀⟩, mem_univ _⟩ hfK_cont.continuousOn
      exact ⟨fK m_max, hK_ball m_max.1 m_max.2, norm_nonneg _, fun m hm => hm_max (mem_univ ⟨m, hm⟩)⟩
    obtain ⟨r₁, hr₁_lt, hr₁_nn, hr₁⟩ := hmax_bad
    obtain ⟨r₂, hr₂_lt, hr₂_nn, hr₂⟩ := hmax_K
    let r_cut : ℝ := (max r₁ r₂ + 1) / 2
    have hrmax_lt : max r₁ r₂ < 1 := max_lt hr₁_lt hr₂_lt
    have hrmax_nn : 0 ≤ max r₁ r₂ := le_trans hr₁_nn (le_max_left _ _)
    refine ⟨r_cut, ⟨by dsimp [r_cut]; linarith, by dsimp [r_cut]; linarith⟩, fun z hz => ?_, fun m hm => ?_⟩
    · by_contra hle; push Not at hle
      have := hr₁ z hle
      have := le_max_left r₁ r₂
      dsimp [r_cut] at hz; linarith
    · have := hr₂ m hm
      have := le_max_right r₁ r₂
      dsimp [r_cut]; linarith
  obtain ⟨r_cut, hr_cut, hrcut_far, hrcut_K⟩ := hr_cut_ex
  let D_sub : Set M := (fun z : closedBall (0 : ℂ) 1 => (D_U z).1) '' {z | ‖z.1‖ ≤ r_cut}
  have hDsub_comp : IsCompact D_sub := by
    have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (continuous_subtype_val.comp D_U.continuous)
  have hDsub_U : D_sub ⊆ (V_U : Set M) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hDU z).mp (mem_ball_zero_iff.mpr (hz.trans_lt hr_cut.2))
  obtain ⟨W, F, Ψ_c, N_c, hDsub_W, hW_U, hΨc_sm, hNc_sm, hΨc_inj, hΨc_harm, hΨc_prop⟩ :=
    cm1_green_disk_harmonic_conformal_chart embedded.injective regular minimal T_U hDsub_comp hDsub_U
  let toD : closedBall (0 : ℂ) 1 → ℂ := fun z =>
    let w_r : closedBall (0 : ℂ) 1 := ⟨(r_cut : ℂ) * z.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
      have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      nlinarith [hr_cut.1, hr_cut.2]⟩
    (F ⟨(D_U w_r).1, hDsub_W ⟨w_r, by
      show ‖(r_cut : ℂ) * z.1‖ ≤ r_cut
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
      have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      nlinarith [hr_cut.1], rfl⟩⟩).1
  let D : Set ℂ := range toD
  have htoD_cont : Continuous toD := by
    refine continuous_subtype_val.comp (F.continuous.comp (Continuous.subtype_mk ?_ _))
    refine continuous_subtype_val.comp (D_U.continuous.comp (Continuous.subtype_mk ?_ _))
    exact continuous_const.mul continuous_subtype_val
  have htoD_inj : Injective toD := by
    intro z₁ z₂ heq
    have hF := F.injective (Subtype.ext heq)
    have hval : (D_U ⟨(r_cut : ℂ) * z₁.1, _⟩).1 = (D_U ⟨(r_cut : ℂ) * z₂.1, _⟩).1 :=
      congrArg (Subtype.val : W → M) hF
    have hDU_eq := D_U.injective (Subtype.ext hval)
    have hmul : (r_cut : ℂ) * z₁.1 = (r_cut : ℂ) * z₂.1 := congrArg Subtype.val hDU_eq
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_cut.1.ne') hmul)
  have hD_comp : IsCompact D := by
    have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact isCompact_range htoD_cont
  have hD_sub_ball : D ⊆ ball (0 : ℂ) 1 := by rintro _ ⟨z, rfl⟩; exact (F _).2
  let eD : closedBall (0 : ℂ) 1 ≃ D := Equiv.ofBijective (fun z => ⟨toD z, ⟨z, rfl⟩⟩)
    ⟨fun _ _ h => htoD_inj (congrArg (Subtype.val : D → ℂ) h), fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  let H_D : closedBall (0 : ℂ) 1 ≃ₜ D :=
    have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    Continuous.homeoOfEquivCompactToT2 (f := eD) (htoD_cont.subtype_mk _)
  have hH_D : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H_D z).1 ∈ interior D := by
    let O_sub : Set W := {m : W | ‖(D_U.symm ⟨m.1, subset_closure (hW_U m.2)⟩).1‖ < r_cut}
    have hOsub_open : IsOpen O_sub :=
      isOpen_lt (continuous_subtype_val.norm.comp
        (D_U.symm.continuous.comp (continuous_subtype_val.subtype_mk _))) continuous_const
    have hF_img_open : IsOpen ((Subtype.val ∘ F) '' O_sub) := by
      rw [Set.image_comp]
      obtain ⟨T, hT, hEqT⟩ := isOpen_induced_iff.mp (F.isOpenMap _ hOsub_open)
      rw [← hEqT, Set.image_preimage_eq_inter_range, Subtype.range_coe]
      exact hT.inter isOpen_ball
    have hEq_int : toD '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ ball (0 : ℂ) 1} = (Subtype.val ∘ F) '' O_sub := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz_lt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp hz
        let w_r : closedBall (0 : ℂ) 1 := ⟨(r_cut : ℂ) * z.1, by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
          nlinarith [hr_cut.1, hr_cut.2]⟩
        have hwr_le : ‖w_r.1‖ ≤ r_cut := by
          show ‖(r_cut : ℂ) * z.1‖ ≤ r_cut
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]; nlinarith [hr_cut.1]
        let m : W := ⟨(D_U w_r).1, hDsub_W ⟨w_r, hwr_le, rfl⟩⟩
        refine ⟨m, ?_, rfl⟩
        show ‖(D_U.symm ⟨(D_U w_r).1, subset_closure (hW_U m.2)⟩).1‖ < r_cut
        have hsym : D_U.symm ⟨(D_U w_r).1, subset_closure (hW_U m.2)⟩ = w_r := by
          have : (⟨(D_U w_r).1, subset_closure (hW_U m.2)⟩ : closure U) = D_U w_r := rfl
          rw [this, D_U.symm_apply_apply]
        rw [hsym]
        show ‖(r_cut : ℂ) * z.1‖ < r_cut
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
        nlinarith [hr_cut.1]
      · rintro ⟨m, hm, rfl⟩
        let w_r := D_U.symm ⟨m.1, subset_closure (hW_U m.2)⟩
        have hwr_lt : ‖w_r.1‖ < r_cut := hm
        let z0 : ℂ := w_r.1 / (r_cut : ℂ)
        have hz0_lt : ‖z0‖ < 1 := by
          dsimp only [z0]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
          exact (div_lt_one hr_cut.1).mpr hwr_lt
        refine ⟨⟨z0, ball_subset_closedBall (mem_ball_zero_iff.mpr hz0_lt)⟩, mem_ball_zero_iff.mpr hz0_lt, ?_⟩
        dsimp only [toD]
        have hmul : (r_cut : ℂ) * z0 = w_r.1 := mul_div_cancel₀ w_r.1 (Complex.ofReal_ne_zero.mpr hr_cut.1.ne')
        have hw_eq : (⟨(r_cut : ℂ) * z0, by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
            nlinarith [hr_cut.1, hr_cut.2, hz0_lt]⟩ : closedBall (0 : ℂ) 1) = w_r := Subtype.ext hmul
        refine congrArg (fun x : W => (F x).1) (Subtype.ext ?_)
        change (D_U _).1 = m.1
        rw [hw_eq]
        exact congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure (hW_U m.2)⟩)
    have hD_int_open : IsOpen (toD '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ ball (0 : ℂ) 1}) :=
      hEq_int ▸ hF_img_open
    intro z; constructor
    · intro hz
      exact interior_maximal (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩) hD_int_open ⟨z, hz, rfl⟩
    · intro hint
      by_contra hnot
      have hz1 : ‖z.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.2)
        (le_of_not_gt (by rwa [← mem_ball_zero_iff]))
      let w0 : closedBall (0 : ℂ) 1 := ⟨(r_cut : ℂ) * z.1, by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le, hz1, mul_one]
        exact hr_cut.2.le⟩
      have hm0_W : (D_U w0).1 ∈ (W : Set M) := hDsub_W ⟨w0, by
        show ‖(r_cut : ℂ) * z.1‖ ≤ r_cut
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le, hz1, mul_one], rfl⟩
      let ray : ℝ → closedBall (0 : ℂ) 1 := fun t =>
        ⟨((min (r_cut + max t 0) ((r_cut + 1) / 2) : ℝ) : ℂ) * z.1, by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, hz1, mul_one,
            Real.norm_of_nonneg (le_min (by linarith [le_max_right t 0, hr_cut.1]) (by linarith [hr_cut.1]))]
          exact (min_le_right _ _).trans (by linarith [hr_cut.2])⟩
      have hray_cont : Continuous ray := by
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_id.max continuous_const)).min continuous_const)).mul continuous_const
      have hray0 : ray 0 = w0 := by
        apply Subtype.ext; dsimp only [ray, w0]
        rw [max_self, add_zero, min_eq_left (by linarith [hr_cut.2])]
      have h0mem : (0 : ℝ) ∈ {t | (D_U (ray t)).1 ∈ (W : Set M)} := by
        show (D_U (ray 0)).1 ∈ (W : Set M); rw [hray0]; exact hm0_W
      have hopen_set : IsOpen {t | (D_U (ray t)).1 ∈ (W : Set M)} :=
        W.isOpen.preimage (continuous_subtype_val.comp (D_U.continuous.comp hray_cont))
      have hray_W : ∀ᶠ t in 𝓝[>] (0 : ℝ), (D_U (ray t)).1 ∈ (W : Set M) :=
        nhdsWithin_le_nhds (hopen_set.mem_nhds h0mem)
      have hray_inD : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∃ hw : (D_U (ray t)).1 ∈ (W : Set M), (F ⟨(D_U (ray t)).1, hw⟩).1 ∈ D := by
        have hcontF : ContinuousOn (fun t => if hw : (D_U (ray t)).1 ∈ (W : Set M) then (F ⟨(D_U (ray t)).1, hw⟩).1 else 0)
            {t | (D_U (ray t)).1 ∈ (W : Set M)} := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h1 : Continuous (fun t : {t | (D_U (ray t)).1 ∈ (W : Set M)} =>
              (F ⟨(D_U (ray t.1)).1, t.2⟩).1) :=
            continuous_subtype_val.comp (F.continuous.comp
              ((continuous_subtype_val.comp (D_U.continuous.comp (hray_cont.comp continuous_subtype_val))).subtype_mk _))
          refine h1.congr fun t => ?_
          have htW : (D_U (ray t.1)).1 ∈ (W : Set M) := t.2
          change (F ⟨(D_U (ray t.1)).1, htW⟩).1 =
            if hw : (D_U (ray t.1)).1 ∈ (W : Set M) then (F ⟨(D_U (ray t.1)).1, hw⟩).1 else 0
          rw [dite_eq_left htW]
        have hca := hcontF.continuousAt (hopen_set.mem_nhds h0mem)
        have hval0 : (if hw : (D_U (ray 0)).1 ∈ (W : Set M) then (F ⟨(D_U (ray 0)).1, hw⟩).1 else 0) = (H_D z).1 := by
          have h0W : (D_U (ray 0)).1 ∈ (W : Set M) := h0mem
          rw [dite_eq_left h0W]
          change (F ⟨(D_U (ray 0)).1, _⟩).1 = toD z
          dsimp only [toD]
          refine congrArg (fun x : W => (F x).1) (Subtype.ext ?_)
          change (D_U (ray 0)).1 = (D_U w0).1; rw [hray0]
        have hpre := hca.preimage_mem_nhds (by rw [hval0]; exact isOpen_interior.mem_nhds hint)
        filter_upwards [hray_W, nhdsWithin_le_nhds hpre] with t htW htInt
        refine ⟨htW, ?_⟩
        change (if hw : (D_U (ray t)).1 ∈ (W : Set M) then (F ⟨(D_U (ray t)).1, hw⟩).1 else 0) ∈ interior D at htInt
        rw [dite_eq_left htW] at htInt
        exact interior_subset htInt
      have hlt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 - r_cut) / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [hr_cut.2]))
      have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < (1 - r_cut) / 2 :=
        Filter.inter_mem self_mem_nhdsWithin hlt_ev
      obtain ⟨t, ⟨ht_pos, ht_lt⟩, hw_t, z', hz'eq⟩ := (hsmall.and hray_inD).exists
      have hF_eq : (⟨(D_U (ray t)).1, hw_t⟩ : W) = ⟨(D_U ⟨(r_cut : ℂ) * z'.1, _⟩).1, _⟩ :=
        F.injective (Subtype.ext hz'eq.symm)
      have hval_t : (D_U (ray t)).1 = (D_U ⟨(r_cut : ℂ) * z'.1, _⟩).1 :=
        congrArg (Subtype.val : W → M) hF_eq
      have hDU_eq : ray t = ⟨(r_cut : ℂ) * z'.1, _⟩ := D_U.injective (Subtype.ext hval_t)
      have hnorm_eq := congrArg (fun u : closedBall (0 : ℂ) 1 => ‖u.1‖) hDU_eq
      have hL : ‖(ray t).1‖ = r_cut + t := by
        dsimp only [ray]
        rw [max_eq_left ht_pos.le, min_eq_left (by linarith), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hr_cut.1]), hz1, mul_one]
      have hR : ‖(r_cut : ℂ) * z'.1‖ ≤ r_cut := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
        have := mem_closedBall_zero_iff.mp z'.2; nlinarith [hr_cut.1]
      linarith
  have hDc : IsPreconnected Dᶜ := cm1_closed_disk_complement_preconnected H_D hH_D
  have hfrD_eq : frontier D = toD '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ sphere (0 : ℂ) 1} := by
    rw [hD_comp.isClosed.frontier_eq]
    ext w; constructor
    · rintro ⟨⟨z, rfl⟩, hnotInt⟩
      have hnotb : z.1 ∉ ball (0 : ℂ) 1 := fun hb => hnotInt ((hH_D z).mp hb)
      refine ⟨z, ?_, rfl⟩
      show z.1 ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp z.2) (le_of_not_gt (by rwa [← mem_ball_zero_iff]))
    · rintro ⟨z, hz_sph, rfl⟩
      refine ⟨⟨z, rfl⟩, fun hint => ?_⟩
      have h1 := mem_ball_zero_iff.mp ((hH_D z).mpr hint)
      have h2 := mem_sphere_zero_iff_norm.mp hz_sph
      linarith
  have hfrD_conn : IsConnected (frontier D) := by
    let g_sph : ℂ → closedBall (0 : ℂ) 1 := fun z =>
      if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
    have hEq : frontier D = (toD ∘ g_sph) '' sphere (0 : ℂ) 1 := by
      rw [hfrD_eq, Set.image_comp]; congr 1
      ext z; constructor
      · intro hz; refine ⟨z.1, hz, ?_⟩; dsimp only [g_sph]; rw [dite_eq_left z.2]
      · rintro ⟨w, hw, rfl⟩; dsimp only [g_sph]; rw [dite_eq_left (sphere_subset_closedBall hw)]; exact hw
    rw [hEq]
    have hsph_conn : IsConnected (sphere (0 : ℂ) 1) :=
      isConnected_sphere (by
        rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
        exact_mod_cast (by norm_num : (1 : ℕ) < 2)) (0 : ℂ) zero_le_one
    refine hsph_conn.image _ (htoD_cont.continuousOn.comp ?_ (mapsTo_univ _ _))
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun w : sphere (0 : ℂ) 1 => (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1)) :=
      continuous_subtype_val.subtype_mk _
    refine h1.congr fun w => ?_
    change (⟨w.1, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1) = g_sph w.1
    dsimp only [g_sph]; rw [dite_eq_left (sphere_subset_closedBall w.2)]
  have hfrD_far : ∀ z ∈ frontier D, R_F' < ‖coordinateToEuclidean (Ψ_c z)‖ := by
    intro z hz
    rw [hfrD_eq] at hz
    obtain ⟨w, hw_sph, rfl⟩ := hz
    have hmem : toD w ∈ ball (0 : ℂ) 1 := hD_sub_ball ⟨w, rfl⟩
    have hΨ := (hΨc_prop (toD w) hmem).1
    have hwr_mem : (r_cut : ℂ) * w.1 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le,
        mem_sphere_zero_iff_norm.mp hw_sph, mul_one]
      exact hr_cut.2.le
    let w_r : closedBall (0 : ℂ) 1 := ⟨(r_cut : ℂ) * w.1, hwr_mem⟩
    have hFsym : (F.symm ⟨toD w, hmem⟩).1 = (D_U w_r).1 := by
      have : (⟨toD w, hmem⟩ : ball (0 : ℂ) 1) = F ⟨(D_U w_r).1, hDsub_W ⟨w_r, by
        show ‖(r_cut : ℂ) * w.1‖ ≤ r_cut
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le,
          mem_sphere_zero_iff_norm.mp hw_sph, mul_one], rfl⟩⟩ := rfl
      rw [this, F.symm_apply_apply]
    rw [hΨ, hFsym]
    refine hrcut_far w_r ?_
    show r_cut ≤ ‖(r_cut : ℂ) * w.1‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le, mem_sphere_zero_iff_norm.mp hw_sph, mul_one]
  have hKinM_W : K_in_M ⊆ (W : Set M) := fun m hm => by
    have hlt := hrcut_K m hm
    refine hDsub_W ⟨D_U.symm ⟨m, subset_closure (hKinM_U hm)⟩, hlt.le, ?_⟩
    exact congrArg Subtype.val (D_U.apply_symm_apply ⟨m, subset_closure (hKinM_U hm)⟩)
  let K_in : Set ℂ := (Subtype.val ∘ F) '' {m : W | m.1 ∈ K_in_M}
  have hKin_int : K_in ⊆ interior D := by
    rintro _ ⟨m, hm, rfl⟩
    let w_r := D_U.symm ⟨m.1, subset_closure (hKinM_U hm)⟩
    have hlt : ‖w_r.1‖ < r_cut := hrcut_K m.1 hm
    let z0 : ℂ := w_r.1 / (r_cut : ℂ)
    have hz0 : ‖z0‖ < 1 := by
      dsimp only [z0]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_cut.1.le]
      exact (div_lt_one hr_cut.1).mpr hlt
    have heq : (F m).1 = toD ⟨z0, ball_subset_closedBall (mem_ball_zero_iff.mpr hz0)⟩ := by
      dsimp only [toD]
      refine congrArg (fun x : W => (F x).1) (Subtype.ext ?_)
      have hmul : (r_cut : ℂ) * z0 = w_r.1 := mul_div_cancel₀ w_r.1 (Complex.ofReal_ne_zero.mpr hr_cut.1.ne')
      have hw_eq : (⟨(r_cut : ℂ) * z0, hmul.symm ▸ w_r.2⟩ : closedBall (0 : ℂ) 1) = w_r := Subtype.ext hmul
      change m.1 = (D_U _).1; rw [hw_eq]
      exact (congrArg Subtype.val (D_U.apply_symm_apply ⟨m.1, subset_closure (hKinM_U hm)⟩)).symm
    show (F m).1 ∈ interior D
    rw [heq]; exact (hH_D ⟨z0, ball_subset_closedBall (mem_ball_zero_iff.mpr hz0)⟩).mp (mem_ball_zero_iff.mpr hz0)
  have hKin_comp : IsCompact K_in := by
    have hpre : IsCompact {m : W | m.1 ∈ K_in_M} :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKinM_W)).mpr hKinM_comp
    exact hpre.image (continuous_subtype_val.comp F.continuous)
  have hKin_conn : IsConnected K_in := by
    obtain ⟨m₀, hm₀⟩ := hKinM_conn.nonempty
    have hpre_conn : IsConnected {m : W | m.1 ∈ K_in_M} := by
      refine ⟨⟨⟨m₀, hKinM_W hm₀⟩, hm₀⟩, ?_⟩
      intro A B hA hB hcov hneA hneB
      let A' : Set M := (Subtype.val : W → M) '' A
      let B' : Set M := (Subtype.val : W → M) '' B
      have hA' : IsOpen A' := by
        obtain ⟨T, hT, hEqT⟩ := isOpen_induced_iff.mp hA
        change IsOpen ((Subtype.val : W → M) '' A)
        rw [← hEqT, Set.image_preimage_eq_inter_range, Subtype.range_coe]
        exact hT.inter W.isOpen
      have hB' : IsOpen B' := by
        obtain ⟨T, hT, hEqT⟩ := isOpen_induced_iff.mp hB
        change IsOpen ((Subtype.val : W → M) '' B)
        rw [← hEqT, Set.image_preimage_eq_inter_range, Subtype.range_coe]
        exact hT.inter W.isOpen
      have hcov' : K_in_M ⊆ A' ∪ B' := fun m hm => by
        rcases hcov (show (⟨m, hKinM_W hm⟩ : W) ∈ {m : W | m.1 ∈ K_in_M} from hm) with h1 | h2
        · exact Or.inl ⟨⟨m, hKinM_W hm⟩, h1, rfl⟩
        · exact Or.inr ⟨⟨m, hKinM_W hm⟩, h2, rfl⟩
      obtain ⟨m, hmK, ⟨a, haA, hma⟩, ⟨b, hbB, hmb⟩⟩ := hKinM_conn.isPreconnected A' B' hA' hB' hcov'
        (by obtain ⟨x, hx1, hx2⟩ := hneA; exact ⟨x.1, hx1, ⟨x, hx2, rfl⟩⟩)
        (by obtain ⟨x, hx1, hx2⟩ := hneB; exact ⟨x.1, hx1, ⟨x, hx2, rfl⟩⟩)
      have hab : a = b := Subtype.ext (hma.trans hmb.symm)
      have haK : a.1 ∈ K_in_M := by rw [hma]; exact hmK
      exact ⟨a, haK, haA, hab ▸ hbB⟩
    exact hpre_conn.image _ (continuous_subtype_val.comp F.continuous).continuousOn
  exact ⟨W, F, Ψ_c, N_c, D, H_D, hKinM_W, hW_U, hΨc_sm, hNc_sm, hΨc_inj, hΨc_harm, hΨc_prop,
    hD_comp, hD_sub_ball, hH_D, hDc, hfrD_conn, hfrD_far, hKin_int, hKin_comp, hKin_conn⟩

/-- Radial non-criticality of `z ↦ Ψ_c z 0 - x_P` at a sheet point `Ψ_g (log x_P + 2πk i)`. -/
private theorem cm1_pushoff_sheet_noncrit
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0 : ℂ) 1)
    {Ψ_c : ℂ → Fin 3 → ℝ} (hΨc_sm : ContDiffOn ℝ ∞ Ψ_c (ball (0 : ℂ) 1))
    (hΨc_prop : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      Ψ_c w = Y (F.symm ⟨w, hw⟩).1 ∧ Injective (fderiv ℝ Ψ_c w))
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε_g x_P : ℝ} {N_tot k : ℕ}
    (hx_P : 0 < x_P)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N_tot ε_g)
    (hwk0 : (Real.log x_P : ℂ) + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * I ∈
      almostFlatLogRegion r_in r_out (-Real.pi) N_tot)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hz₀_eq : (F.symm ⟨z₀, hz₀⟩).1 = Ψ_g ((Real.log x_P : ℂ) + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * I)) :
    fderiv ℝ (fun z => Ψ_c z 0 - x_P) z₀ ≠ 0 := by
  classical
  let w_k : ℝ → ℂ := fun t => (Real.log (x_P + t) : ℂ) + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * I
  have hwk0_eq : w_k 0 = (Real.log x_P : ℂ) + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * I := by simp [w_k]
  have hwk0_mem : w_k 0 ∈ almostFlatLogRegion r_in r_out (-Real.pi) N_tot := hwk0_eq.symm ▸ hwk0
  have hwk_cont : ContinuousAt w_k 0 :=
    (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (by linarith : x_P + 0 ≠ 0)).comp
        (continuous_const.add continuous_id).continuousAt)).add continuousAt_const
  have hwk_sm : ContDiffAt ℝ ∞ w_k 0 :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((Real.contDiffAt_log.mpr (by linarith : x_P + 0 ≠ 0)).comp 0
        (contDiffAt_const.add contDiffAt_id))).add contDiffAt_const
  have hwk_ev : ∀ᶠ t in 𝓝 (0 : ℝ), w_k t ∈ almostFlatLogRegion r_in r_out (-Real.pi) N_tot :=
    hwk_cont.preimage_mem_nhds ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hwk0_mem)
  have hΨg_cont0 : ContinuousAt (fun t => Ψ_g (w_k t)) 0 :=
    (hmg.continuous.continuousAt ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hwk0_mem)).comp hwk_cont
  have hΨg0_W : Ψ_g (w_k 0) ∈ (W : Set M) := by
    have : Ψ_g (w_k 0) = (F.symm ⟨z₀, hz₀⟩).1 := by rw [hwk0_eq, hz₀_eq]
    rw [this]; exact (F.symm ⟨z₀, hz₀⟩).2
  have hΨg_W_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ_g (w_k t) ∈ (W : Set M) :=
    hΨg_cont0.preimage_mem_nhds (W.isOpen.mem_nhds hΨg0_W)
  let γ_k : ℝ → ℂ := fun t => if hw : Ψ_g (w_k t) ∈ (W : Set M) then (F ⟨Ψ_g (w_k t), hw⟩).1 else z₀
  have hγk0 : γ_k 0 = z₀ := by
    dsimp only [γ_k]; rw [dite_eq_left hΨg0_W]
    have : (⟨Ψ_g (w_k 0), hΨg0_W⟩ : W) = F.symm ⟨z₀, hz₀⟩ :=
      Subtype.ext (by change Ψ_g (w_k 0) = (F.symm ⟨z₀, hz₀⟩).1; rw [hwk0_eq, hz₀_eq])
    rw [this, F.apply_symm_apply]
  have hγk_cont : ContinuousAt γ_k 0 := by
    have hpos0 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < x_P + t :=
      (continuous_const.add continuous_id).continuousAt.tendsto (Ioi_mem_nhds (by linarith : (0 : ℝ) < x_P + 0))
    have hpair : ∀ᶠ t in 𝓝 (0 : ℝ), w_k t ∈ almostFlatLogRegion r_in r_out (-Real.pi) N_tot ∧
        Ψ_g (w_k t) ∈ (W : Set M) ∧ 0 < x_P + t :=
      hwk_ev.and (hΨg_W_ev.and hpos0)
    obtain ⟨δ_k, hδk_pos, hδk_sub⟩ := Metric.eventually_nhds_iff.mp hpair
    have hcont_ball : ContinuousOn γ_k (ball (0 : ℝ) δ_k) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hwk_c : Continuous (fun t : ball (0 : ℝ) δ_k => w_k t.1) := by
        have hpos : ∀ t : ball (0 : ℝ) δ_k, x_P + t.1 ≠ 0 := fun t => (hδk_sub (mem_ball.mp t.2)).2.2.ne'
        exact (Complex.continuous_ofReal.comp
          (Continuous.log (continuous_const.add continuous_subtype_val) hpos)).add continuous_const
      have hΨg_c : Continuous (fun t : ball (0 : ℝ) δ_k => Ψ_g (w_k t.1)) :=
        hmg.continuous.comp_continuous hwk_c fun t => (hδk_sub (mem_ball.mp t.2)).1
      have h1 : Continuous (fun t : ball (0 : ℝ) δ_k =>
          (F ⟨Ψ_g (w_k t.1), (hδk_sub (mem_ball.mp t.2)).2.1⟩).1) :=
        continuous_subtype_val.comp (F.continuous.comp (hΨg_c.subtype_mk _))
      refine h1.congr fun t => ?_
      change (F ⟨Ψ_g (w_k t.1), _⟩).1 = γ_k t.1
      dsimp only [γ_k]; rw [dite_eq_left (hδk_sub (mem_ball.mp t.2)).2.1]
    exact hcont_ball.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδk_pos))
  have hu_comp_sm : ContDiffAt ℝ ∞ (fun t => u_g (w_k t)) 0 :=
    (hmg.smooth (w_k 0) hwk0_mem).comp 0 hwk_sm
  let L_u : ℝ := |deriv (fun t => u_g (w_k t)) 0| + 2
  have hLu_pos : 0 < L_u := by dsimp [L_u]; positivity
  have hu_lip : ∀ᶠ t in 𝓝[>] (0 : ℝ), |u_g (w_k t) - u_g (w_k 0)| ≤ L_u * t := by
    have hd : HasDerivAt (fun t => u_g (w_k t)) (deriv (fun t => u_g (w_k t)) 0) 0 :=
      (hu_comp_sm.differentiableAt (by simp)).hasDerivAt
    have hlo := (Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO) zero_lt_one
    filter_upwards [self_mem_nhdsWithin, hlo.filter_mono nhdsWithin_le_nhds] with t ht_pos hlt
    have ht0 : 0 < t := ht_pos
    simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos ht0, one_mul] at hlt
    have htri := abs_sub_abs_le_abs_sub (u_g (w_k t) - u_g (w_k 0)) (t * deriv (fun s => u_g (w_k s)) 0)
    rw [abs_mul, abs_of_pos ht0] at htri
    dsimp only [L_u]; nlinarith [ht0, abs_nonneg (deriv (fun s => u_g (w_k s)) 0)]
  have hcos_k : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
    rw [show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring]; exact Real.cos_nat_mul_two_pi k
  have hsin_k : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  have hΨ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Ψ_c (γ_k t) = ![x_P + t, 0, u_g (w_k t)] := by
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < x_P + t :=
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.tendsto
        (Ioi_mem_nhds (by linarith : (0 : ℝ) < x_P + 0)))
    filter_upwards [hwk_ev.filter_mono nhdsWithin_le_nhds, hΨg_W_ev.filter_mono nhdsWithin_le_nhds,
      hpos_ev] with t hwk hW hpos
    have hγ_eq : γ_k t = (F ⟨Ψ_g (w_k t), hW⟩).1 := by dsimp only [γ_k]; rw [dite_eq_left hW]
    have hγ_ball : γ_k t ∈ ball (0 : ℂ) 1 := hγ_eq.symm ▸ (F ⟨Ψ_g (w_k t), hW⟩).2
    have hΨ1 := (hΨc_prop (γ_k t) hγ_ball).1
    have hFsym : (F.symm ⟨γ_k t, hγ_ball⟩).1 = Ψ_g (w_k t) := by
      have : (⟨γ_k t, hγ_ball⟩ : ball (0 : ℂ) 1) = F ⟨Ψ_g (w_k t), hW⟩ := Subtype.ext hγ_eq
      rw [this, F.symm_apply_apply]
    have hgraph : Y (Ψ_g (w_k t)) = logarithmicGraph u_g (w_k t) := by simpa using hmg.graph (w_k t) hwk
    rw [hΨ1, hFsym, hgraph]
    ext i; fin_cases i
    · change (Complex.exp (w_k t)).re = x_P + t
      simp only [w_k, Complex.exp_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, Real.exp_log hpos, hcos_k]
    · change (Complex.exp (w_k t)).im = 0
      simp only [w_k, Complex.exp_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, hsin_k]
    · rfl
  have hΨ_z0 : Ψ_c z₀ = ![x_P, 0, u_g (w_k 0)] := by
    rw [(hΨc_prop z₀ hz₀).1, hz₀_eq, ← hwk0_eq]
    have hgraph : Y (Ψ_g (w_k 0)) = logarithmicGraph u_g (w_k 0) := by simpa using hmg.graph (w_k 0) hwk0_mem
    rw [hgraph]
    ext i; fin_cases i
    · change (Complex.exp (w_k 0)).re = x_P
      simp only [w_k, add_zero, Complex.exp_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
        Complex.add_im, Complex.mul_im, zero_add, Real.exp_log hx_P, hcos_k]
    · change (Complex.exp (w_k 0)).im = 0
      simp only [w_k, add_zero, Complex.exp_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
        Complex.add_im, Complex.mul_im, zero_add, hsin_k]
    · rfl
  refine cm1_immersion_noncrit_along_radial (hΨc_sm.contDiffAt (isOpen_ball.mem_nhds hz₀))
    (hΨc_prop z₀ hz₀).2 hγk_cont hγk0 (show 0 < L_u + 1 by linarith) ?_ ?_
  · filter_upwards [hΨ_ev] with t ht; rw [ht]; rfl
  · filter_upwards [self_mem_nhdsWithin, hΨ_ev, hu_lip] with t ht_pos ht hlip
    have ht0 : 0 < t := ht_pos
    rw [ht, hΨ_z0, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change |(x_P + t) - x_P| ≤ (L_u + 1) * t
      rw [add_sub_cancel_left, abs_of_pos ht0]; nlinarith [hLu_pos, ht0]
    · change |(0 : ℝ) - 0| ≤ (L_u + 1) * t; rw [sub_self, abs_zero]; positivity
    · change |u_g (w_k t) - u_g (w_k 0)| ≤ (L_u + 1) * t; nlinarith [hlip, ht0]

/-! ### 2. 4-Region Smooth Embedded Push-off Loop -/

/-- Canonical interior strip `K_in_M ⊆ U` connecting `y_t = Ψ_g(log x_P + 2πi)` to
`y_b = Ψ_g(log x_P + 2(N₁+5)πi)` via `(r_box, 2π)` and `(r_box, 2(N₁+5)π)`. -/
def cm1PushoffInnerStrip {M : Type*} (Ψ_g : ℂ → M) (r_box x_P : ℝ) (N₁ : ℕ) : Set M :=
  Ψ_g '' (
    (fun s : ℝ => (Real.log s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) '' Icc r_box x_P ∪
    (fun φ : ℝ => (Real.log r_box : ℂ) + (φ : ℂ) * I) '' Icc (2 * Real.pi) (2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi) ∪
    (fun s : ℝ => (Real.log s : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I) '' Icc r_box x_P)

set_option maxHeartbeats 400000 in
/-- **4-region smooth embedded push-off loop `(φ, n)` inside `U`** around a strictly decreasing
`(N₁ + 6)`-valued horizontal `AlmostFlatMultigraph` `(Ψ_g, u_g)` under chart-free Nodal-Band
Avoidance `(NBA)` and closed-set avoidance `S_av`. -/
theorem cm1_pushoff_four_region_loop
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_S : ℝ} (_hR_S : 0 < R_S)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε_g M_u : ℝ} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁) (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {r_box x_P ρ ρ_plus r₀_II R_F H η a_slab : ℝ}
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hρ : x_P < ρ)
    (hρ_plus : ρ < ρ_plus) (hr₀_II : ρ_plus < r₀_II) (hr_out : r₀_II < r_out)
    (hR_F_pos : 0 < R_F) (hR_F_lt : R_F < R_S)
    (hH : 2 * M_u < H) (hη : 0 < η)
    (ha_slab : x_P < a_slab)
    (hR_F_box : r₀_II ^ 2 + (H + η) ^ 2 < R_F ^ 2)
    (hNBA :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
        ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ_plus → |Y q 2| ≤ H + η →
        Y q 2 ≠ cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 (Y q)))
    {S_av : Set 𝔼} (hSav_closed : IsClosed S_av)
    (hSav_ball : ∀ y ∈ S_av, ‖y‖ < R_F)
    (hSav_Kin : Disjoint S_av ((coordinateToEuclidean ∘ Y) '' cm1PushoffInnerStrip Ψ_g r_box x_P N₁))
    (hSav_nodal :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      Disjoint S_av ((coordinateToEuclidean ∘ Y) '' (connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b))) :
    let g : (Fin 3 → ℝ) → ℝ := fun x => max (‖spatialGraphProjection 0 1 x‖ - ρ) (|x 2| - H)
    let hf : (Fin 3 → ℝ) → ℝ := fun x =>
      x 2 - cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 x)
    ∃ (φ n : ℂ → 𝔼) (t_far t₀ t₁ δ_g δ_sign δ_hf δ_av δ_rad δ_slab : ℝ),
      0 < t_far ∧ t_far < t₀ ∧ t₀ < t₁ ∧ t₁ < 1 ∧
      0 < δ_g ∧ 0 < δ_sign ∧ 0 < δ_hf ∧ 0 < δ_av ∧ 0 < δ_rad ∧ 0 < δ_slab ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∃ m ∈ U,
        φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball (0 : 𝔼) R_S) ∧
      InjOn φ (sphere (0 : ℂ) 1) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0) ∧
      (∀ t ∈ Icc t₀ t₁, g (surfaceCartesianEquiv (φ (complexCircleTraversal t))) ≤ -δ_g) ∧
      hf (surfaceCartesianEquiv (φ (complexCircleTraversal t₀))) ≤ -δ_sign ∧
      δ_sign ≤ hf (surfaceCartesianEquiv (φ (complexCircleTraversal t₁))) ∧
      (∀ t ∈ Icc t₁ (t₀ + 1),
        (R_F + δ_rad ≤ ‖φ (complexCircleTraversal t)‖) ∨
        ((‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal t)))‖ ≤ ρ_plus ∧
          |surfaceCartesianEquiv (φ (complexCircleTraversal t)) 2| ≤ H + η) →
          δ_hf ≤ |hf (surfaceCartesianEquiv (φ (complexCircleTraversal t)))|)) ∧
      (∀ t ∈ Icc t_far 1,
        |surfaceCartesianEquiv (φ (complexCircleTraversal t)) 0| ≤ a_slab - δ_slab) ∧
      (∀ t ∈ Icc 0 t_far, R_F + δ_rad ≤ ‖φ (complexCircleTraversal t)‖) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ∀ y ∈ S_av, δ_av ≤ dist (φ w) y) := by
  classical
  intro g hf
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  -- Iterated strict decrease of `u_g` in `2π`-steps.
  have hu_step : ∀ {w : ℂ} {k : ℕ}, 1 ≤ k →
      w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + (k : ℂ) * logarithmicGraphStep) < u_g w := by
    intro w k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      intro hw hw1
      have h1 : w + ((1 : ℕ) : ℂ) * logarithmicGraphStep = w + logarithmicGraphStep := by simp
      rw [h1] at hw1 ⊢; exact hdec w hw hw1
    | succ m ih =>
      intro hw hwm1
      have hre : (w + (((m + 1 : ℕ) : ℂ) * logarithmicGraphStep)).re = w.re := by simp [logarithmicGraphStep]
      have him : (w + (((m + 1 : ℕ) : ℂ) * logarithmicGraphStep)).im =
          w.im + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [logarithmicGraphStep]
      have him1 : (w + (((m + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep)).im =
          w.im + (((m + 1 + 1 : ℕ) : ℝ)) * (2 * Real.pi) := by simp [logarithmicGraphStep]
      have hwm : w + ((m + 1 : ℕ) : ℂ) * logarithmicGraphStep ∈
          almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
        refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1, ?_, ?_⟩
        · rw [him]; nlinarith [hw.2.2.1, Real.pi_pos]
        · have h2 := hwm1.2.2.2; rw [him1] at h2; rw [him]
          have : ((m + 1 : ℕ) : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (m + 1)
          nlinarith [Real.pi_pos]
      have hadd : w + ((m + 1 : ℕ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
          w + (((m + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep) := by push_cast; ring
      have hlast : u_g (w + (((m + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep)) <
          u_g (w + ((m + 1 : ℕ) : ℂ) * logarithmicGraphStep) := by
        rw [← hadd]; exact hdec _ hwm (hadd.symm ▸ hwm1)
      exact hlast.trans (ih (by omega) hw hwm)
  -- Properties of `K_in_M`.
  let S_log_top : Set ℂ := (fun s : ℝ => (Real.log s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) '' Icc r_box x_P
  let S_log_mid : Set ℂ := (fun φ : ℝ => (Real.log r_box : ℂ) + (φ : ℂ) * I) ''
    Icc (2 * Real.pi) (2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi)
  let S_log_bot : Set ℂ := (fun s : ℝ => (Real.log s : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I) '' Icc r_box x_P
  let S_log : Set ℂ := S_log_top ∪ S_log_mid ∪ S_log_bot
  let K_in_M : Set M := cm1PushoffInnerStrip Ψ_g r_box x_P N₁
  have hSlog_sub : S_log ⊆ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
    have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
    have hN1_5 : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
    rintro w ((⟨s, hs, rfl⟩ | ⟨φ, hφ, rfl⟩) | ⟨s, hs, rfl⟩)
    · refine ⟨by simp [Real.log_lt_log hr_in (hr_box.trans_le hs.1)],
        by simp [Real.log_lt_log (by linarith [hs.1]) (hs.2.trans_lt (hρ.trans (hρ_plus.trans (hr₀_II.trans hr_out))))],
        by simp; linarith [Real.pi_pos], by simp [hN1_cast]; nlinarith [Real.pi_pos]⟩
    · refine ⟨by simp [Real.log_lt_log hr_in hr_box],
        by simp [Real.log_lt_log (by linarith) (hx_P.trans (hρ.trans (hρ_plus.trans (hr₀_II.trans hr_out))))],
        by simp; linarith [hφ.1, Real.pi_pos],
        by simp [hN1_cast]; rw [hN1_5] at hφ; nlinarith [hφ.2, Real.pi_pos]⟩
    · refine ⟨by simp [Real.log_lt_log hr_in (hr_box.trans_le hs.1)],
        by simp [Real.log_lt_log (by linarith [hs.1]) (hs.2.trans_lt (hρ.trans (hρ_plus.trans (hr₀_II.trans hr_out))))],
        by simp [hN1_5]; nlinarith [Real.pi_pos],
        by simp [hN1_cast, hN1_5]; nlinarith [Real.pi_pos]⟩
  have hSlog_comp : IsCompact S_log := by
    have h1 : IsCompact S_log_top := isCompact_Icc.image_of_continuousOn
      ((Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun s hs =>
        (by linarith [hs.1] : (0 : ℝ) < s).ne') (mapsTo_univ _ _)).add continuousOn_const)
    have h2 : IsCompact S_log_mid := isCompact_Icc.image
      (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const))
    have h3 : IsCompact S_log_bot := isCompact_Icc.image_of_continuousOn
      ((Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun s hs =>
        (by linarith [hs.1] : (0 : ℝ) < s).ne') (mapsTo_univ _ _)).add continuousOn_const)
    exact (h1.union h2).union h3
  have hSlog_conn : IsConnected S_log := by
    have h1 : IsConnected S_log_top := (isConnected_Icc hx_P.le).image _
      ((Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun s hs =>
        (by linarith [hs.1] : (0 : ℝ) < s).ne') (mapsTo_univ _ _)).add continuousOn_const)
    have h2 : IsConnected S_log_mid := (isConnected_Icc (by
      have : (1 : ℝ) ≤ ((N₁ + 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N₁ + 5 by omega)
      nlinarith [Real.pi_pos])).image _
      (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)).continuousOn
    have h3 : IsConnected S_log_bot := (isConnected_Icc hx_P.le).image _
      ((Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun s hs =>
        (by linarith [hs.1] : (0 : ℝ) < s).ne') (mapsTo_univ _ _)).add continuousOn_const)
    have h12 : IsConnected (S_log_top ∪ S_log_mid) :=
      ⟨h1.nonempty.mono subset_union_left,
       h1.isPreconnected.union ((Real.log r_box : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
        ⟨r_box, ⟨le_rfl, hx_P.le⟩, rfl⟩
        ⟨2 * Real.pi, ⟨le_rfl, by
          have : (1 : ℝ) ≤ ((N₁ + 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N₁ + 5 by omega)
          nlinarith [Real.pi_pos]⟩, rfl⟩ h2.isPreconnected⟩
    exact ⟨h12.nonempty.mono subset_union_left,
      h12.isPreconnected.union ((Real.log r_box : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
        (Or.inr ⟨2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi, ⟨by
          have : (1 : ℝ) ≤ ((N₁ + 5 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N₁ + 5 by omega)
          nlinarith [Real.pi_pos], le_rfl⟩, rfl⟩)
        ⟨r_box, ⟨le_rfl, hx_P.le⟩, rfl⟩ h3.isPreconnected⟩
  have hKinM_comp : IsCompact K_in_M := hSlog_comp.image_of_continuousOn (hmg.continuous.mono hSlog_sub)
  have hKinM_conn : IsConnected K_in_M := hSlog_conn.image Ψ_g (hmg.continuous.mono hSlog_sub)
  have hKinM_U : K_in_M ⊆ U := by rintro _ ⟨w, hw, rfl⟩; exact hΨ_U w (hSlog_sub hw)
  have hKinM_bounds : ∀ m ∈ K_in_M, g (Y m) < 0 ∧ ‖X m‖ < R_F ∧ |Y m 0| < a_slab := by
    rintro _ ⟨w, hw, rfl⟩
    have hwR := hSlog_sub hw
    have hg_eq : Y (Ψ_g w) = logarithmicGraph u_g w := by simpa using hmg.graph w hwR
    have hproj_norm : ‖spatialGraphProjection 0 1 (Y (Ψ_g w))‖ = Real.exp w.re := by
      rw [hg_eq]
      have : spatialGraphProjection 0 1 (logarithmicGraph u_g w) = Complex.exp w := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [this, Complex.norm_exp]
    have hexp_le : Real.exp w.re ≤ x_P := by
      rcases hw with (⟨s, hs, rfl⟩ | ⟨φ, _, rfl⟩) | ⟨s, hs, rfl⟩
      · simp [Real.exp_log (by linarith [hs.1] : 0 < s), hs.2]
      · simp [Real.exp_log (by linarith : 0 < r_box), hx_P.le]
      · simp [Real.exp_log (by linarith [hs.1] : 0 < s), hs.2]
    have hu_le : |Y (Ψ_g w) 2| ≤ M_u := by rw [hg_eq]; exact hu_bdd w hwR
    have hgn : g (Y (Ψ_g w)) < 0 := by dsimp only [g]; rw [hproj_norm]; exact max_lt (by linarith) (by linarith)
    have hnorm_lt : ‖X (Ψ_g w)‖ < R_F := by
      have hsq : ‖X (Ψ_g w)‖ ^ 2 < R_F ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hp_sq : (Y (Ψ_g w) 0) ^ 2 + (Y (Ψ_g w) 1) ^ 2 = Real.exp w.re ^ 2 := by
          have := congrArg (fun z : ℝ => z ^ 2) hproj_norm
          rw [Complex.sq_norm, Complex.normSq_apply] at this; simpa [spatialGraphProjection, sq] using this
        have h1 : Real.exp w.re ^ 2 ≤ r₀_II ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
        have h2 : (Y (Ψ_g w) 2) ^ 2 ≤ (H + η) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        change (Y (Ψ_g w) 0) ^ 2 + (Y (Ψ_g w) 1) ^ 2 + (Y (Ψ_g w) 2) ^ 2 < R_F ^ 2
        nlinarith only [hp_sq, h1, h2, hR_F_box]
      nlinarith only [hsq, norm_nonneg (X (Ψ_g w)), hR_F_pos]
    have hx0_lt : |Y (Ψ_g w) 0| < a_slab := by
      have hre : |Y (Ψ_g w) 0| ≤ ‖spatialGraphProjection 0 1 (Y (Ψ_g w))‖ := by
        simpa [spatialGraphProjection] using Complex.abs_re_le_norm (spatialGraphProjection 0 1 (Y (Ψ_g w)))
      linarith
    exact ⟨hgn, hnorm_lt, hx0_lt⟩
  -- 1. Build conformal sub-disk `(W, F, Ψ_c, N_c)` and disk `D` via `cm1_pushoff_subdisk_chart`.
  let R_F' : ℝ := (R_F + R_S) / 2
  have hRF'_lo : R_F < R_F' := by dsimp [R_F']; linarith
  have hRF'_hi : R_F' < R_S := by dsimp [R_F']; linarith
  obtain ⟨W, F, Ψ_c, N_c, D, H_D, hKinM_W, hW_U, hΨc_sm, hNc_sm, hΨc_inj, hΨc_harm, hΨc_prop,
      hD_comp, hD_sub_ball, hH_D, hDc, hfrD_conn, hfrD_far, hKin_int, hKin_comp, hKin_conn⟩ :=
    cm1_pushoff_subdisk_chart embedded regular minimal hRF'_hi hUopen hUdisk hUfr hKinM_comp hKinM_conn hKinM_U
  let K_in : Set ℂ := (Subtype.val ∘ F) '' {m : W | m.1 ∈ K_in_M}
  -- 2. Anchor points `z_t, z_b ∈ interior D`, sign separation, and non-criticality.
  let w_t : ℂ := (Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I
  let w_b : ℂ := (Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I
  let y_t : M := Ψ_g w_t
  let y_b : M := Ψ_g w_b
  have hwt_S : w_t ∈ S_log := Or.inl (Or.inl ⟨x_P, ⟨hx_P.le, le_rfl⟩, rfl⟩)
  have hwb_S : w_b ∈ S_log := Or.inr ⟨x_P, ⟨hx_P.le, le_rfl⟩, rfl⟩
  have hyt_Kin : y_t ∈ K_in_M := ⟨w_t, hwt_S, rfl⟩
  have hyb_Kin : y_b ∈ K_in_M := ⟨w_b, hwb_S, rfl⟩
  let z_t : ℂ := (F ⟨y_t, hKinM_W hyt_Kin⟩).1
  let z_b : ℂ := (F ⟨y_b, hKinM_W hyb_Kin⟩).1
  have hzt_Kin : z_t ∈ K_in := ⟨⟨y_t, hKinM_W hyt_Kin⟩, hyt_Kin, rfl⟩
  have hzb_Kin : z_b ∈ K_in := ⟨⟨y_b, hKinM_W hyb_Kin⟩, hyb_Kin, rfl⟩
  have hzt_int : z_t ∈ interior D := hKin_int hzt_Kin
  have hzb_int : z_b ∈ interior D := hKin_int hzb_Kin
  have hzt_ball : z_t ∈ ball (0 : ℂ) 1 := hD_sub_ball (interior_subset hzt_int)
  have hzb_ball : z_b ∈ ball (0 : ℂ) 1 := hD_sub_ball (interior_subset hzb_int)
  have hFsym_t : (F.symm ⟨z_t, hzt_ball⟩).1 = y_t := by
    have : (⟨z_t, hzt_ball⟩ : ball (0 : ℂ) 1) = F ⟨y_t, hKinM_W hyt_Kin⟩ := rfl
    rw [this, F.symm_apply_apply]
  have hFsym_b : (F.symm ⟨z_b, hzb_ball⟩).1 = y_b := by
    have : (⟨z_b, hzb_ball⟩ : ball (0 : ℂ) 1) = F ⟨y_b, hKinM_W hyb_Kin⟩ := rfl
    rw [this, F.symm_apply_apply]
  have hΨ_zt : Ψ_c z_t = Y y_t := by rw [(hΨc_prop z_t hzt_ball).1, hFsym_t]
  have hΨ_zb : Ψ_c z_b = Y y_b := by rw [(hΨc_prop z_b hzb_ball).1, hFsym_b]
  have hYyt : Y y_t = ![x_P, 0, u_g w_t] := by
    have h1 : Y (Ψ_g w_t) = logarithmicGraph u_g w_t := by simpa using hmg.graph w_t (hSlog_sub hwt_S)
    rw [show y_t = Ψ_g w_t from rfl, h1]
    ext i; fin_cases i
    · simp [logarithmicGraph, w_t, Complex.exp_re, Real.exp_log (by linarith : 0 < x_P), Real.cos_two_pi]
    · simp [logarithmicGraph, w_t, Complex.exp_im, Real.sin_two_pi]
    · rfl
  have hYyb : Y y_b = ![x_P, 0, u_g w_b] := by
    have h1 : Y (Ψ_g w_b) = logarithmicGraph u_g w_b := by simpa using hmg.graph w_b (hSlog_sub hwb_S)
    rw [show y_b = Ψ_g w_b from rfl, h1]
    have hcos : Real.cos (2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi) = 1 := by
      rw [show 2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi = ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi (N₁ + 5)
    have hsin : Real.sin (2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi) = 0 := by
      rw [show 2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi = ((2 * (N₁ + 5) : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (N₁ + 5))
    ext i; fin_cases i
    · change (Complex.exp w_b).re = x_P
      simp only [w_b, Complex.exp_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, Real.exp_log (by linarith : 0 < x_P), hcos]
    · change (Complex.exp w_b).im = 0
      simp only [w_b, Complex.exp_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, hsin]
    · rfl
  have hhf_signs : 0 < hf (Ψ_c z_t) ∧ hf (Ψ_c z_b) < 0 := by
    have hproj_t : spatialGraphProjection 0 1 (Ψ_c z_t) = (x_P : ℂ) := by
      rw [hΨ_zt, hYyt]; apply Complex.ext <;> simp [spatialGraphProjection]
    have hproj_b : spatialGraphProjection 0 1 (Ψ_c z_b) = (x_P : ℂ) := by
      rw [hΨ_zb, hYyb]; apply Complex.ext <;> simp [spatialGraphProjection]
    have harg_xP : Complex.arg (x_P : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by linarith)
    have hnorm_xP : ‖(x_P : ℂ)‖ = x_P := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
    have hw6_mem : (Real.log x_P : ℂ) + ((6 * Real.pi : ℝ) : ℂ) * I ∈
        almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨by simp [Real.log_lt_log hr_in (hr_box.trans hx_P)],
        by simp [Real.log_lt_log (by linarith) (hρ.trans (hρ_plus.trans (hr₀_II.trans hr_out)))],
        by simp; linarith [Real.pi_pos], by simp [hN1_cast]; nlinarith [Real.pi_pos]⟩
    have hw8_mem : (Real.log x_P : ℂ) + ((6 * Real.pi + 2 * Real.pi : ℝ) : ℂ) * I ∈
        almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨by simp [Real.log_lt_log hr_in (hr_box.trans hx_P)],
        by simp [Real.log_lt_log (by linarith) (hρ.trans (hρ_plus.trans (hr₀_II.trans hr_out)))],
        by simp; linarith [Real.pi_pos], by simp [hN1_cast]; nlinarith [Real.pi_pos]⟩
    have hbetween := cm1SpanningHeight_strict_between (u := u_g) (θ₀ := 6 * Real.pi)
      (r₀ := r_box) (ρ := ρ_plus) (lo := u_g w_b) (hi := u_g w_t) (by linarith)
      (by rw [hnorm_xP]; exact hx_P.le) (by rw [hnorm_xP]; linarith)
      (by rw [hnorm_xP, harg_xP, add_zero]
          have hEq : w_b = ((Real.log x_P : ℂ) + ((6 * Real.pi : ℝ) : ℂ) * I) +
              (((N₁ + 2 : ℕ) : ℂ) * logarithmicGraphStep) := by dsimp [w_b, logarithmicGraphStep]; push_cast; ring
          rw [hEq]; exact hu_step (by omega) hw6_mem (hEq ▸ hSlog_sub hwb_S))
      (by rw [hnorm_xP, harg_xP, add_zero]
          have hEq : w_b = ((Real.log x_P : ℂ) + ((6 * Real.pi + 2 * Real.pi : ℝ) : ℂ) * I) +
              (((N₁ + 1 : ℕ) : ℂ) * logarithmicGraphStep) := by dsimp [w_b, logarithmicGraphStep]; push_cast; ring
          rw [hEq]; exact hu_step (by omega) hw8_mem (hEq ▸ hSlog_sub hwb_S))
      (by rw [hnorm_xP, harg_xP, add_zero]
          have hEq : ((Real.log x_P : ℂ) + ((6 * Real.pi : ℝ) : ℂ) * I) =
              w_t + ((2 : ℕ) : ℂ) * logarithmicGraphStep := by dsimp [w_t, logarithmicGraphStep]; push_cast; ring
          rw [hEq]; exact hu_step (by omega) (hSlog_sub hwt_S) (hEq ▸ hw6_mem))
      (by rw [hnorm_xP, harg_xP, add_zero]
          have hEq : ((Real.log x_P : ℂ) + ((6 * Real.pi + 2 * Real.pi : ℝ) : ℂ) * I) =
              w_t + ((3 : ℕ) : ℂ) * logarithmicGraphStep := by dsimp [w_t, logarithmicGraphStep]; push_cast; ring
          rw [hEq]; exact hu_step (by omega) (hSlog_sub hwt_S) (hEq ▸ hw8_mem))
    dsimp only [hf]
    rw [hproj_t, hproj_b, hΨ_zt, hΨ_zb, hYyt, hYyb]
    exact ⟨by change 0 < u_g w_t - _; linarith [hbetween.2],
      by change u_g w_b - _ < 0; linarith [hbetween.1]⟩
  have hzt_ne_zb : z_t ≠ z_b := fun h => by rw [h] at hhf_signs; linarith [hhf_signs.1, hhf_signs.2]
  let f_x : ℂ → ℝ := fun z => Ψ_c z 0 - x_P
  have hfx_harm : HarmonicOnNhd f_x (ball (0 : ℂ) 1) := fun z hz =>
    (hΨc_harm 0 z hz).sub (harmonicAt_const x_P)
  have hnc_t : fderiv ℝ f_x z_t ≠ 0 := by
    have hwt1 : (Real.log x_P : ℂ) + ((2 * ((1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I = w_t := by
      dsimp only [w_t]; norm_num
    exact cm1_pushoff_sheet_noncrit (k := 1) F hΨc_sm (fun w hw => ⟨(hΨc_prop w hw).1, (hΨc_prop w hw).2.1⟩)
      (by linarith) hmg (hwt1.symm ▸ hSlog_sub hwt_S) hzt_ball (by rw [hwt1]; exact hFsym_t)
  have hnc_b : fderiv ℝ f_x z_b ≠ 0 :=
    cm1_pushoff_sheet_noncrit (k := N₁ + 5) F hΨc_sm (fun w hw => ⟨(hΨc_prop w hw).1, (hΨc_prop w hw).2.1⟩)
      (by linarith) hmg (hSlog_sub hwb_S) hzb_ball hFsym_b
  -- 3. Disjoint nodal branches via `cm1_harmonic_disjoint_nodal_branches`!
  obtain ⟨σ_t, σ_b, hσt_comp, hσt_conn, hσt_Z, hzt_σt, hσt_fr,
      hσb_comp, hσb_conn, hσb_Z, hzb_σb, hσb_fr, hσ_disj, _, _⟩ :=
    cm1_harmonic_disjoint_nodal_branches hfx_harm hD_comp hD_sub_ball hDc H_D hH_D
      hzt_int hzb_int hzt_ne_zb (by dsimp [f_x]; rw [hΨ_zt, hYyt]; simp)
      (by dsimp [f_x]; rw [hΨ_zb, hYyb]; simp) hnc_t hnc_b
  let N_x : Set M := {m ∈ closure U | Y m 0 = x_P}
  have hσ_nodal : ∀ z ∈ σ_t ∪ σ_b, ∃ hz : z ∈ ball (0 : ℂ) 1,
      (F.symm ⟨z, hz⟩).1 ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b := by
    have hmap : ∀ (σ : Set ℂ) (hσ_c : IsConnected σ) (hσ_z : σ ⊆ {z ∈ D | f_x z = 0})
        (z₀ : ℂ) (hz₀_σ : z₀ ∈ σ) (y₀ : M)
        (hy₀_eq : (F.symm ⟨z₀, hD_sub_ball (hσ_z hz₀_σ).1⟩).1 = y₀),
        ∀ z ∈ σ, ∃ hz : z ∈ ball (0 : ℂ) 1, (F.symm ⟨z, hz⟩).1 ∈ connectedComponentIn N_x y₀ := by
      intro σ hσ_c hσ_z z₀ hz₀_σ y₀ hy₀_eq z hz
      let g_m : ℂ → M := fun w => if hw : w ∈ ball (0 : ℂ) 1 then (F.symm ⟨w, hw⟩).1 else y₀
      have hgm_cont : ContinuousOn g_m σ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous (fun w : σ => (F.symm ⟨w.1, hD_sub_ball (hσ_z w.2).1⟩).1) :=
          continuous_subtype_val.comp (F.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
        refine h1.congr fun w => ?_
        change (F.symm ⟨w.1, hD_sub_ball (hσ_z w.2).1⟩).1 = g_m w.1
        dsimp only [g_m]; rw [dite_eq_left (hD_sub_ball (hσ_z w.2).1)]
      have hgm_sub : g_m '' σ ⊆ N_x := by
        rintro _ ⟨w, hw, rfl⟩
        have hwb : w ∈ ball (0 : ℂ) 1 := hD_sub_ball (hσ_z hw).1
        dsimp only [g_m]; rw [dite_eq_left hwb]
        refine ⟨subset_closure (hW_U (F.symm ⟨w, hwb⟩).2), ?_⟩
        rw [← (hΨc_prop w hwb).1]
        have h0 : Ψ_c w 0 - x_P = 0 := (hσ_z hw).2; linarith
      have hgm_z0 : g_m z₀ = y₀ := by
        dsimp only [g_m]; rw [dite_eq_left (hD_sub_ball (hσ_z hz₀_σ).1)]; exact hy₀_eq
      have hsub := (hσ_c.isPreconnected.image g_m hgm_cont).subset_connectedComponentIn
        ⟨z₀, hz₀_σ, hgm_z0⟩ hgm_sub
      have hzb : z ∈ ball (0 : ℂ) 1 := hD_sub_ball (hσ_z hz).1
      refine ⟨hzb, ?_⟩
      have hmem : g_m z ∈ connectedComponentIn N_x y₀ := hsub ⟨z, hz, rfl⟩
      dsimp only [g_m] at hmem; rwa [dite_eq_left hzb] at hmem
    rintro z (hzt | hzb)
    · obtain ⟨hz, hm⟩ := hmap σ_t hσt_conn hσt_Z z_t hzt_σt y_t hFsym_t z hzt
      exact ⟨hz, Or.inl hm⟩
    · obtain ⟨hz, hm⟩ := hmap σ_b hσb_conn hσb_Z z_b hzb_σb y_b hFsym_b z hzb
      exact ⟨hz, Or.inr hm⟩
  have hnodal_inter_Kin : ∀ z ∈ (σ_t ∪ σ_b) ∩ K_in, z = z_t ∨ z = z_b := by
    rintro z ⟨hzσ, ⟨m, ⟨w, hwS, hm_eq⟩, hz_eq⟩⟩
    have hfx0 : Ψ_c z 0 = x_P := by
      have h0 : Ψ_c z 0 - x_P = 0 := by rcases hzσ with h | h; exact (hσt_Z h).2; exact (hσb_Z h).2
      linarith
    have hzb : z ∈ ball (0 : ℂ) 1 := hz_eq ▸ (F m).2
    have hΨ_eq : Ψ_c z = Y m.1 := by
      rw [(hΨc_prop z hzb).1]
      have : (⟨z, hzb⟩ : ball (0 : ℂ) 1) = F m := Subtype.ext hz_eq.symm
      rw [this, F.symm_apply_apply]
    have hgraph : Y (Ψ_g w) = logarithmicGraph u_g w := by simpa using hmg.graph w (hSlog_sub hwS)
    have hx0_w : logarithmicGraph u_g w 0 = x_P := by rw [← hgraph, hm_eq, ← hΨ_eq, hfx0]
    rcases hwS with (⟨s, hs, rfl⟩ | ⟨φ, _, rfl⟩) | ⟨s, hs, rfl⟩
    · have hs_eq : s = x_P := by
        simpa [logarithmicGraph, Complex.exp_re, Real.exp_log (by linarith [hs.1] : 0 < s), Real.cos_two_pi] using hx0_w
      left; rw [← hz_eq]; congr 1; apply Subtype.ext; rw [← hm_eq, hs_eq]
    · exfalso
      have hle : |Real.exp (Real.log r_box) * Real.cos φ| ≤ r_box := by
        rw [Real.exp_log (by linarith : 0 < r_box), abs_mul, abs_of_pos (by linarith)]
        exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one φ)
      have hx0' : Real.exp (Real.log r_box) * Real.cos φ = x_P := by simpa [logarithmicGraph, Complex.exp_re] using hx0_w
      rw [hx0', abs_of_pos (by linarith)] at hle; linarith
    · have hs_eq : s = x_P := by
        have hcos : Real.cos (2 * ((N₁ : ℝ) + 5) * Real.pi) = 1 := by
          rw [show 2 * ((N₁ : ℝ) + 5) * Real.pi = ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_nat_mul_two_pi (N₁ + 5)
        simpa [logarithmicGraph, Complex.exp_re, Real.exp_log (by linarith [hs.1] : 0 < s), hcos] using hx0_w
      right; rw [← hz_eq]; congr 1; apply Subtype.ext; rw [← hm_eq, hs_eq]
  have hσt_inter : σ_t ∩ K_in ⊆ {z_t} := fun z hz => by
    rcases hnodal_inter_Kin z ⟨Or.inl hz.1, hz.2⟩ with rfl | rfl
    · exact mem_singleton _
    · exact absurd hzb_σb (Set.disjoint_left.mp hσ_disj hz.1)
  have hσb_inter : σ_b ∩ K_in ⊆ {z_b} := fun z hz => by
    rcases hnodal_inter_Kin z ⟨Or.inr hz.1, hz.2⟩ with rfl | rfl
    · exact absurd hz.1 (Set.disjoint_left.mp hσ_disj hzt_σt)
    · exact mem_singleton _
  -- 4. Finish via `cm1_four_region_loop_with_slab`!
  have hg_cont : Continuous g :=
    ((spatialGraphProjection 0 1).continuous.norm.sub continuous_const).max
      ((continuous_apply 2).abs.sub continuous_const)
  have hhf_cont : Continuous hf := by
    refine (continuous_apply 2).sub ?_
    refine (cm1SpanningHeight_continuous (by linarith : 0 < r_box) (by linarith : r_box ≤ ρ_plus) ?_).comp
      (spatialGraphProjection 0 1).continuous
    intro z hz
    have hzR : z ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
      have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
      refine ⟨(Real.log_lt_log hr_in hr_box).trans_le hz.1,
        hz.2.1.trans_lt (Real.log_lt_log (by linarith) (hr₀_II.trans hr_out)),
        by linarith [hz.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; nlinarith [hz.2.2.2, Real.pi_pos]⟩
    exact (hmg.smooth z hzR).continuousAt.continuousWithinAt
  refine cm1_four_region_loop_with_slab (a_slab := a_slab) hRF'_lo hUmaps F hW_U hΨc_sm hNc_sm hΨc_inj hΨc_prop
    hg_cont hhf_cont hSav_closed hSav_ball hD_comp hD_sub_ball hfrD_conn hfrD_far
    hKin_comp hKin_conn (hKin_int.trans (interior_subset.trans hD_sub_ball))
    hσt_comp hσt_conn (fun _ h => (hσt_Z h).1) hσb_comp hσb_conn (fun _ h => (hσb_Z h).1)
    hσ_disj hzt_σt hzt_Kin hσt_inter hzb_σb hzb_Kin hσb_inter hσt_fr hσb_fr
    hhf_signs.1 hhf_signs.2 ?_ ?_
  · rintro _ ⟨m, hmK, rfl⟩
    have hmb : (F m).1 ∈ ball (0 : ℂ) 1 := (F m).2
    have hΨ : Ψ_c (F m).1 = Y m.1 := by rw [(hΨc_prop (F m).1 hmb).1, F.symm_apply_apply]
    dsimp only [Function.comp_apply]
    rw [hΨ]
    exact ⟨(hKinM_bounds m.1 hmK).1, (hKinM_bounds m.1 hmK).2.1.trans hRF'_lo,
      (hKinM_bounds m.1 hmK).2.2,
      fun hmem => Set.disjoint_left.mp hSav_Kin hmem ⟨m.1, hmK, rfl⟩⟩
  · intro z hz
    obtain ⟨hzb, hm_nod⟩ := hσ_nodal z hz
    have hfx0 : Ψ_c z 0 = x_P := by
      have h0 : Ψ_c z 0 - x_P = 0 := by rcases hz with h | h; exact (hσt_Z h).2; exact (hσb_Z h).2
      linarith
    have hx0_abs : |Ψ_c z 0| < a_slab := by rw [hfx0, abs_of_pos (by linarith)]; exact ha_slab
    rw [(hΨc_prop z hzb).1] at hx0_abs ⊢
    refine ⟨fun ⟨h1, h2⟩ h0 => hNBA _ hm_nod h1 h2 (sub_eq_zero.mp h0),
      hx0_abs,
      fun hmem => Set.disjoint_left.mp hSav_nodal hmem ⟨_, hm_nod, rfl⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_pushoff_four_region_loop
