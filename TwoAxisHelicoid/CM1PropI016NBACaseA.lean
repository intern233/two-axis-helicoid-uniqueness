import TwoAxisHelicoid.CM1PropI016NBAInner
import TwoAxisHelicoid.CM1PushoffLoopAux

/-!
# CM I Proposition I.0.16 `(NBA)` Case A & Shared Helpers

Exports shared polar/chart helpers (`cm1_nba_disk_plane_homeomorph`,
`cm1_nba_almostFlatLogRegion_isOpen`, `cm1_nba_logGraph_nonvertical_and_locInj`,
`cm1_nba_polar_segment_path`, `cm1_nba_polar_segment_mem`) and the unconditional harmonic
minimum-principle proof of Case A (`cm1_nodal_avoids_between_sheets_caseA`: no point in
`connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b` with `‖Π(Y q)‖ < r_out` can lie on an
interior sheet `k ∈ {2, …, N₁ + 4}` of `Σ_g`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ### 1. Shared helpers: disk-plane homeomorphism, non-verticality of `Σ_g`, and polar segments -/

def cm1_nba_disk_plane_homeomorph
    {M : Type*} [TopologicalSpace M] {U : Set M} (hUopen : IsOpen U)
    (D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hDU : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U) :
    (⟨U, hUopen⟩ : TopologicalSpace.Opens M) ≃ₜ ℂ :=
  let V_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let e_ball_U : ball (0 : ℂ) 1 ≃ₜ V_U :=
    { toFun := fun z => ⟨(D_U ⟨z.1, ball_subset_closedBall z.2⟩).1,
        (hDU ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2⟩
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
      continuous_toFun :=
        (continuous_subtype_val.comp (D_U.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (D_U.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  e_ball_U.symm.trans cm1BallHomeomorphComplex

lemma cm1_nba_almostFlatLogRegion_isOpen (r_in r_out α : ℝ) (N : ℕ) :
    IsOpen (almostFlatLogRegion r_in r_out α N) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

/-- At any point `w ∈ almostFlatLogRegion` of a `T = refl` `AlmostFlatMultigraph`, the chart unit
normal has nonzero vertical component (`n 2 ≠ 0`) and the horizontal projection is locally
injective at `Ψ_g w`. -/
lemma cm1_nba_logGraph_nonvertical_and_locInj
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph Y κ (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      Ψ_g u_g r_in r_out α N ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion r_in r_out α N) :
    euclideanUnitChartNormal (Y ∘ (chartAt ℂ (Ψ_g w)).symm) ((chartAt ℂ (Ψ_g w)) (Ψ_g w)) 2 ≠ 0 ∧
    LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (Ψ_g w) := by
  let m : M := Ψ_g w
  let e := chartAt ℂ m
  let z : ℂ := e m
  have hm_src : m ∈ e.source := mem_chart_source ℂ m
  have hz_tgt : z ∈ e.target := e.map_source hm_src
  let F_e : ℂ → Fin 3 → ℝ := Y ∘ e.symm
  have hF_reg := regular m z hz_tgt
  let n : 𝔼 := euclideanUnitChartNormal F_e z
  have hn_unit : ‖n‖ = 1 := euclideanUnitChartNormal_unit hF_reg.2
  have hn_orth : ∀ v : ℂ, ⟪n, coordinateToEuclidean (fderiv ℝ F_e z v)⟫ = 0 :=
    tube_unit_normal_tangent hF_reg.2
  have hn2_ne : n 2 ≠ 0 := by
    intro hn2
    have hsq1 : n 0 * n 0 + n 1 * n 1 = 1 := by
      have hsq : ‖n‖ ^ 2 = 1 := by rw [hn_unit]; norm_num
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, hn2, mul_zero, add_zero] at hsq
      exact hsq
    have h01_ne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2] at hsq1; norm_num at hsq1
    let Q : (Fin 3 → ℝ) →L[ℝ] ℂ :=
      if n 0 ≠ 0 then spatialGraphProjection 1 2 else spatialGraphProjection 0 2
    have hQ_inj : Injective (fderiv ℝ (Q ∘ F_e) z) := by
      have hQ_fd : fderiv ℝ (Q ∘ F_e) z = Q.comp (fderiv ℝ F_e z) :=
        (Q.hasFDerivAt.comp z (hF_reg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
      intro v₁ v₂ hv
      have h0 : Q (fderiv ℝ F_e z (v₁ - v₂)) = 0 := by
        have := congrArg (fun x => x - fderiv ℝ (Q ∘ F_e) z v₂) hv
        rw [sub_self, ← map_sub, hQ_fd, ContinuousLinearMap.comp_apply] at this
        exact this
      have horth := hn_orth (v₁ - v₂)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
        hn2, mul_zero, add_zero] at horth
      have hD0 : fderiv ℝ F_e z (v₁ - v₂) = 0 := by
        by_cases hn0 : n 0 ≠ 0
        · have hQ_eq : Q = spatialGraphProjection 1 2 := by
            dsimp only [Q]; split_ifs with h
            · rfl
            · exact absurd hn0 h
          have h0' : spatialGraphProjection 1 2 (fderiv ℝ F_e z (v₁ - v₂)) = 0 := by
            rwa [hQ_eq] at h0
          have hc1 : fderiv ℝ F_e z (v₁ - v₂) 1 = 0 := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re h0'
          have hc2 : fderiv ℝ F_e z (v₁ - v₂) 2 = 0 := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im h0'
          rw [hc1, zero_mul, add_zero] at horth
          have hc0 : fderiv ℝ F_e z (v₁ - v₂) 0 = 0 := (mul_eq_zero.mp horth).resolve_right hn0
          ext j; fin_cases j <;> assumption
        · have hn1 : n 1 ≠ 0 := h01_ne.resolve_left hn0
          have hQ_eq : Q = spatialGraphProjection 0 2 := by
            dsimp only [Q]; split_ifs with h
            · exact absurd h hn0
            · rfl
          have h0' : spatialGraphProjection 0 2 (fderiv ℝ F_e z (v₁ - v₂)) = 0 := by
            rwa [hQ_eq] at h0
          have hc0 : fderiv ℝ F_e z (v₁ - v₂) 0 = 0 := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re h0'
          have hc2 : fderiv ℝ F_e z (v₁ - v₂) 2 = 0 := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im h0'
          rw [hc0, zero_mul, zero_add] at horth
          have hc1 : fderiv ℝ F_e z (v₁ - v₂) 1 = 0 := (mul_eq_zero.mp horth).resolve_right hn1
          ext j; fin_cases j <;> assumption
      exact sub_eq_zero.mp (hF_reg.2 (hD0.trans (map_zero _).symm))
    have hQ_bij : Bijective (fderiv ℝ (Q ∘ F_e) z) :=
      ⟨hQ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ (Q ∘ F_e) z).toLinearMap)).mp hQ_inj⟩
    let L_Q : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ (Q ∘ F_e) z).toLinearMap hQ_bij).toContinuousLinearEquiv
    have hQ_strict : HasStrictFDerivAt (Q ∘ F_e) (L_Q : ℂ →L[ℝ] ℂ) z :=
      (Q.contDiff.contDiffAt.comp z hF_reg.1).hasStrictFDerivAt (by simp)
    let e_Q := hQ_strict.toOpenPartialHomeomorph (Q ∘ F_e)
    have hz_Qsrc : z ∈ e_Q.source := hQ_strict.mem_toOpenPartialHomeomorph_source
    have heQ_symm_diff : DifferentiableAt ℝ e_Q.symm (Q (F_e z)) := by
      have hfw : HasFDerivAt (Q ∘ F_e) (L_Q : ℂ →L[ℝ] ℂ) (e_Q.symm (Q (F_e z))) := by
        have hEq : Q (F_e z) = e_Q z := rfl
        rw [hEq, e_Q.left_inv hz_Qsrc]; exact hQ_strict.hasFDerivAt
      exact (HasFDerivAt.of_local_left_inverse
        (e_Q.symm.continuousAt (e_Q.map_source hz_Qsrc)) hfw
        (by filter_upwards [e_Q.open_target.mem_nhds (e_Q.map_source hz_Qsrc)] with y hy
            exact e_Q.right_inv hy)).differentiableAt
    have hlog_sm : ContDiffAt ℝ ∞ (logarithmicGraph u_g) w := by
      refine contDiffAt_pi.mpr fun j => ?_
      fin_cases j
      · exact Complex.reCLM.contDiff.contDiffAt.comp w
          ((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ)
      · exact Complex.imCLM.contDiff.contDiffAt.comp w
          ((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ)
      · exact mg.smooth w hw
    have hlog_w : logarithmicGraph u_g w = F_e z := by
      have h1 : Y (Ψ_g w) = logarithmicGraph u_g w := by simpa using mg.graph w hw
      have h2 : F_e z = Y m := congrArg Y (e.left_inv hm_src)
      exact h1.symm.trans h2.symm
    have hΨ_at : ContinuousAt Ψ_g w :=
      mg.continuous.continuousAt ((cm1_nba_almostFlatLogRegion_isOpen r_in r_out α N).mem_nhds hw)
    have hO_nhd : e.source ∩ e ⁻¹' e_Q.source ∈ 𝓝 m :=
      (e.continuousOn.isOpen_inter_preimage e.open_source e_Q.open_source).mem_nhds ⟨hm_src, hz_Qsrc⟩
    have hnear : ∀ᶠ w' in 𝓝 w,
        w' ∈ almostFlatLogRegion r_in r_out α N ∧ Ψ_g w' ∈ e.source ∧ e (Ψ_g w') ∈ e_Q.source := by
      filter_upwards [(cm1_nba_almostFlatLogRegion_isOpen r_in r_out α N).mem_nhds hw,
        hΨ_at.preimage_mem_nhds hO_nhd] with w' hw' hO'
      exact ⟨hw', hO'.1, hO'.2⟩
    let h_c : ℂ → ℂ := fun w' => e (Ψ_g w')
    have hhc_eq : h_c =ᶠ[𝓝 w] fun w' => e_Q.symm (Q (logarithmicGraph u_g w')) := by
      filter_upwards [hnear] with w' ⟨hw', hsrc', hQsrc'⟩
      have hYw' : Y (Ψ_g w') = logarithmicGraph u_g w' := by simpa using mg.graph w' hw'
      have hFeq : Q (F_e (e (Ψ_g w'))) = Q (logarithmicGraph u_g w') := by
        change Q (Y (e.symm (e (Ψ_g w')))) = _
        rw [e.left_inv hsrc', hYw']
      change e (Ψ_g w') = e_Q.symm (Q (logarithmicGraph u_g w'))
      rw [← hFeq]; exact (e_Q.left_inv hQsrc').symm
    have hhc_diff : DifferentiableAt ℝ h_c w := by
      have hcomp : DifferentiableAt ℝ (fun w' => e_Q.symm (Q (logarithmicGraph u_g w'))) w := by
        have h1 : DifferentiableAt ℝ e_Q.symm (Q (logarithmicGraph u_g w)) := by rwa [hlog_w]
        exact h1.comp w (Q.differentiableAt.comp w (hlog_sm.differentiableAt (by simp)))
      exact hcomp.congr_of_eventuallyEq hhc_eq
    have hFcomp_eq : logarithmicGraph u_g =ᶠ[𝓝 w] F_e ∘ h_c := by
      filter_upwards [hnear] with w' ⟨hw', hsrc', _⟩
      have hYw' : Y (Ψ_g w') = logarithmicGraph u_g w' := by simpa using mg.graph w' hw'
      change logarithmicGraph u_g w' = Y (e.symm (e (Ψ_g w')))
      rw [e.left_inv hsrc', hYw']
    have hfd_eq : fderiv ℝ (logarithmicGraph u_g) w =
        (fderiv ℝ F_e z).comp (fderiv ℝ h_c w) := by
      rw [hFcomp_eq.fderiv_eq]
      have h1 : HasFDerivAt F_e (fderiv ℝ F_e (h_c w)) (h_c w) :=
        (hF_reg.1.differentiableAt (by simp)).hasFDerivAt
      exact (h1.comp w hhc_diff.hasFDerivAt).fderiv
    let v : ℂ := (⟨n 0, n 1⟩ : ℂ) / Complex.exp w
    have horth_v : ⟪n, coordinateToEuclidean (fderiv ℝ (logarithmicGraph u_g) w v)⟫ = 0 := by
      rw [hfd_eq, ContinuousLinearMap.comp_apply]; exact hn_orth (fderiv ℝ h_c w v)
    have hπ_log : spatialGraphProjection 0 1 ∘ logarithmicGraph u_g = Complex.exp := by
      funext w'; apply Complex.ext <;>
        simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
    have hπ_fd : spatialGraphProjection 0 1 (fderiv ℝ (logarithmicGraph u_g) w v) =
        v * Complex.exp w := by
      have h1 : HasFDerivAt (spatialGraphProjection 0 1 ∘ logarithmicGraph u_g)
          ((spatialGraphProjection 0 1).comp (fderiv ℝ (logarithmicGraph u_g) w)) w :=
        (spatialGraphProjection 0 1).hasFDerivAt.comp w (hlog_sm.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt Complex.exp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ) w :=
        (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
      rw [hπ_log] at h1
      have hEq := h1.unique h2
      have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hEq
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using hv
    have hv_mul : v * Complex.exp w = ⟨n 0, n 1⟩ := div_mul_cancel₀ _ (Complex.exp_ne_zero w)
    rw [hv_mul] at hπ_fd
    have h0 : fderiv ℝ (logarithmicGraph u_g) w v 0 = n 0 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hπ_fd
    have h1 : fderiv ℝ (logarithmicGraph u_g) w v 1 = n 1 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hπ_fd
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth_v
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
      h0, h1, hn2, mul_zero, add_zero] at horth_v
    linarith only [hsq1, horth_v]
  -- Deduce `LocallyInjectiveAt (spatialGraphProjection 0 1 ∘ Y) m` from `n 2 ≠ 0`.
  let P_e : ℂ → ℂ := (spatialGraphProjection 0 1) ∘ F_e
  have hP_sm : ContDiffAt ℝ ∞ P_e z :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z hF_reg.1
  have hP_fd : fderiv ℝ P_e z = (spatialGraphProjection 0 1).comp (fderiv ℝ F_e z) :=
    ((spatialGraphProjection 0 1).hasFDerivAt.comp z (hF_reg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hP_inj : Injective (fderiv ℝ P_e z) := by
    intro v₁ v₂ hv
    have hsub : fderiv ℝ P_e z (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [hP_fd, ContinuousLinearMap.comp_apply] at hsub
    have h0 : fderiv ℝ F_e z (v₁ - v₂) 0 = 0 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hsub
    have h1 : fderiv ℝ F_e z (v₁ - v₂) 1 = 0 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hsub
    have horth := hn_orth (v₁ - v₂)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
      h0, h1, zero_mul, zero_add] at horth
    have h2 : fderiv ℝ F_e z (v₁ - v₂) 2 = 0 := (mul_eq_zero.mp horth).resolve_right hn2_ne
    have hD0 : fderiv ℝ F_e z (v₁ - v₂) = 0 := by ext j; fin_cases j <;> assumption
    exact sub_eq_zero.mp (hF_reg.2 (hD0.trans (map_zero _).symm))
  have hP_bij : Bijective (fderiv ℝ P_e z) :=
    ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P_e z).toLinearMap)).mp hP_inj⟩
  let A_P : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P_e z).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P_e (A_P : ℂ →L[ℝ] ℂ) z := hP_sm.hasStrictFDerivAt (by simp)
  let e_P := hP_strict.toOpenPartialHomeomorph P_e
  have hz_Psrc : z ∈ e_P.source := hP_strict.mem_toOpenPartialHomeomorph_source
  refine ⟨hn2_ne, e.source ∩ e ⁻¹' e_P.source,
    (e.continuousOn.isOpen_inter_preimage e.open_source e_P.open_source).mem_nhds ⟨hm_src, hz_Psrc⟩,
    fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hPeq : P_e (e p₁) = P_e (e p₂) := by
    dsimp only [P_e, F_e, Function.comp_apply]
    rw [e.left_inv hp₁.1, e.left_inv hp₂.1]; exact hEq
  have heq := congrArg e.symm (e_P.injOn hp₁.2 hp₂.2 hPeq)
  rwa [e.left_inv hp₁.1, e.left_inv hp₂.1] at heq

/-- Linear segment path in `ball (0 : ℂ) 1` pushed forward along a continuous polar section `Φ`
and chart `F : W ≃ₜ ball 0 1`. -/
def cm1_nba_polar_segment_path
    {M : Type*} [TopologicalSpace M] {W : TopologicalSpace.Opens M} {F : W ≃ₜ ball (0 : ℂ) 1}
    {Φ : ℝ × ℝ → M} {S : Set (ℝ × ℝ)}
    (hS_conv : Convex ℝ S) (hΦ_cont : ContinuousOn Φ S)
    (hΦ_W : ∀ x ∈ S, Φ x ∈ (W : Set M))
    {x₁ x₂ : ℝ × ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    Path (F ⟨Φ x₁, hΦ_W x₁ hx₁⟩).1 (F ⟨Φ x₂, hΦ_W x₂ hx₂⟩).1 where
  toFun t :=
    let x : ℝ × ℝ := ((1 - (t : ℝ)) • x₁ + (t : ℝ) • x₂)
    (F ⟨Φ x, hΦ_W x (hS_conv hx₁ hx₂ (sub_nonneg.mpr t.2.2) t.2.1 (by ring))⟩).1
  continuous_toFun := by
    let seg : unitInterval → ℝ × ℝ := fun t => (1 - (t : ℝ)) • x₁ + (t : ℝ) • x₂
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hseg_mem : ∀ t : unitInterval, seg t ∈ S := fun t =>
      hS_conv hx₁ hx₂ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    have hΦ_seg : Continuous (fun t : unitInterval => Φ (seg t)) :=
      hΦ_cont.comp_continuous hseg_cont hseg_mem
    exact continuous_subtype_val.comp (F.continuous.comp (hΦ_seg.subtype_mk fun t => hΦ_W _ (hseg_mem t)))
  source' := by
    have h : (1 - ((0 : unitInterval) : ℝ)) • x₁ + ((0 : unitInterval) : ℝ) • x₂ = x₁ := by
      change (1 - (0 : ℝ)) • x₁ + (0 : ℝ) • x₂ = x₁; simp
    change (F ⟨Φ ((1 - ((0 : unitInterval) : ℝ)) • x₁ + ((0 : unitInterval) : ℝ) • x₂), _⟩).1 = _
    exact congrArg (fun p : ball (0 : ℂ) 1 => p.1) (congrArg F (Subtype.ext (congrArg Φ h)))
  target' := by
    have h : (1 - ((1 : unitInterval) : ℝ)) • x₁ + ((1 : unitInterval) : ℝ) • x₂ = x₂ := by
      change (1 - (1 : ℝ)) • x₁ + (1 : ℝ) • x₂ = x₂; simp
    change (F ⟨Φ ((1 - ((1 : unitInterval) : ℝ)) • x₁ + ((1 : unitInterval) : ℝ) • x₂), _⟩).1 = _
    exact congrArg (fun p : ball (0 : ℂ) 1 => p.1) (congrArg F (Subtype.ext (congrArg Φ h)))

lemma cm1_nba_polar_segment_mem
    {M : Type*} [TopologicalSpace M] {W : TopologicalSpace.Opens M} {F : W ≃ₜ ball (0 : ℂ) 1}
    {Φ : ℝ × ℝ → M} {S : Set (ℝ × ℝ)}
    (hS_conv : Convex ℝ S) (hΦ_cont : ContinuousOn Φ S)
    (hΦ_W : ∀ x ∈ S, Φ x ∈ (W : Set M))
    {x₁ x₂ : ℝ × ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (t : unitInterval) :
    let x : ℝ × ℝ := ((1 - (t : ℝ)) * x₁.1 + (t : ℝ) * x₂.1, (1 - (t : ℝ)) * x₁.2 + (t : ℝ) * x₂.2)
    ∃ hx : x ∈ S,
      cm1_nba_polar_segment_path (F := F) hS_conv hΦ_cont hΦ_W hx₁ hx₂ t = (F ⟨Φ x, hΦ_W x hx⟩).1 := by
  intro x
  have hxeq : (1 - (t : ℝ)) • x₁ + (t : ℝ) • x₂ = x := by
    ext <;> simp [x, smul_eq_mul]
  have hx : x ∈ S := hxeq ▸ hS_conv hx₁ hx₂ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  refine ⟨hx, ?_⟩
  change (F ⟨Φ ((1 - (t : ℝ)) • x₁ + (t : ℝ) • x₂), _⟩).1 = (F ⟨Φ x, hΦ_W x hx⟩).1
  exact congrArg (fun p : ball (0 : ℂ) 1 => p.1) (congrArg F (Subtype.ext (congrArg Φ hxeq)))

/-! ### 2. Case A: nodal avoidance of interior sheets of `Σ_g` (unconditional!) -/

/-- **Case A (unconditional)**: no point `q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b`
with `‖Π(Y q)‖ < r_out` can lie on an interior sheet `k ∈ {2, …, N₁ + 4}` of `Σ_g`. -/
theorem cm1_nodal_avoids_between_sheets_caseA
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_g_in r_g_out : ℝ} {N₁ : ℕ} {ε_g : ℝ}
    (hN₁ : 1 ≤ N₁) (hrg_pos : 0 < r_g_in)
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N₁ + 8) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), Ψ_g w ∈ U)
    (hΨ_inj : InjOn Ψ_g (almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8)))
    {r_box x_P r_out : ℝ} (hr_box : r_g_in < r_box) (hx_P : r_box < x_P) (hrout : r_out < r_g_out)
    {q : M}
    (hq_comp :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b)
    (hq_rad : ‖spatialGraphProjection 0 1 (Y q)‖ < r_out)
    {k : ℕ} (hk_lo : 2 ≤ k) (hk_hi : k ≤ N₁ + 4)
    (hq_ht : Y q 2 = u_g ((Real.log ‖spatialGraphProjection 0 1 (Y q)‖ : ℂ) +
      ((2 * (k : ℝ) * Real.pi + Complex.arg (spatialGraphProjection 0 1 (Y q)) : ℝ) : ℂ) * I)) :
    False := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_box_pos : 0 < r_box := hrg_pos.trans hr_box
  have hxP_pos : 0 < x_P := hr_box_pos.trans hx_P
  set wq : ℂ := spatialGraphProjection 0 1 (Y q)
  set ρ_q : ℝ := ‖wq‖
  set α_q : ℝ := Complex.arg wq
  set N_x : Set M := {m ∈ closure U | Y m 0 = x_P}
  have hq_Nx : q ∈ N_x := by
    rcases hq_comp with h | h
    · exact connectedComponentIn_subset N_x _ h
    · exact connectedComponentIn_subset N_x _ h
  have hre_wq : wq.re = x_P := hq_Nx.2
  have hxP_le_ρq : x_P ≤ ρ_q := hre_wq ▸ Complex.re_le_norm wq
  have hρq_pos : 0 < ρ_q := hxP_pos.trans_le hxP_le_ρq
  have hcos_α : 0 < Real.cos α_q := by
    rw [Complex.cos_arg (norm_pos_iff.mp hρq_pos), hre_wq]; exact div_pos hxP_pos hρq_pos
  have hα_abs : |α_q| < Real.pi / 2 := by
    have hgt := Complex.neg_pi_lt_arg wq
    have hle := Complex.arg_le_pi wq
    rw [abs_lt]; constructor
    · by_contra h'; push Not at h'
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -α_q) (by linarith only [h']) (by linarith only [hgt, hpi])
      rw [Real.cos_neg] at hc; linarith only [hc, hcos_α]
    · by_contra h'; push Not at h'
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith only [hle, hpi])
      linarith only [hc, hcos_α]
  have hα_lo : -(Real.pi / 2) < α_q := (abs_lt.mp hα_abs).1
  have hα_hi : α_q < Real.pi / 2 := (abs_lt.mp hα_abs).2
  set φ_q : ℝ := 2 * (k : ℝ) * Real.pi + α_q
  have hk_lo_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hi_r : (k : ℝ) ≤ (N₁ : ℝ) + 4 := by exact_mod_cast hk_hi
  have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN18_cast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
  have hN15_cast : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
  have hφq_lo : 3 * Real.pi + Real.pi / 2 < φ_q := by
    dsimp [φ_q]; nlinarith only [hk_lo_r, hα_lo, hpi]
  have hφq_hi : φ_q < (2 * (N₁ : ℝ) + 8) * Real.pi + Real.pi / 2 := by
    dsimp [φ_q]; nlinarith only [hk_hi_r, hα_hi, hpi]
  -- Define polar parametrization `Φ_g (r, φ) = Ψ_g (log r + φ i)` on `S_full`.
  let Φ_g : ℝ × ℝ → M := fun x => Ψ_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let S_full : Set (ℝ × ℝ) := Ioo r_g_in r_g_out ×ˢ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi * ((N₁ + 8 : ℕ) : ℝ))
  have hlog_mem : ∀ x ∈ S_full,
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
    intro x hx
    have hx1_pos : 0 < x.1 := hrg_pos.trans hx.1.1
    refine ⟨?_, ?_, by simp [hx.2.1], ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hrg_pos hx.1.1
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hx1_pos hx.1.2
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      exact hx.2.2
  have hΦg_cont : ContinuousOn Φ_g S_full := by
    intro x hx
    have hlog_c : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (hrg_pos.trans hx.1.1).ne').comp continuous_fst.continuousAt)).add
        ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul continuousAt_const)
    have hΨ_at : ContinuousAt Ψ_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
      mg.continuous.continuousAt ((cm1_nba_almostFlatLogRegion_isOpen _ _ _ _).mem_nhds (hlog_mem x hx))
    exact (ContinuousAt.comp (g := Ψ_g)
      (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hΨ_at hlog_c).continuousWithinAt
  have hΦg_Y : ∀ x ∈ S_full,
      Y (Φ_g x) = otherHalfBandMap (x.1, x.2, u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
    intro x hx
    have hx1_pos : 0 < x.1 := hrg_pos.trans hx.1.1
    have hgr : Y (Φ_g x) = logarithmicGraph u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) := by
      simpa [Φ_g] using mg.graph _ (hlog_mem x hx)
    rw [hgr]
    have hexp : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1_pos]
    ext j; fin_cases j
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).re = x.1 * Real.cos x.2
      rw [hexp]; simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).im = x.1 * Real.sin x.2
      rw [hexp]; simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rfl
  have hΦg_proj : ∀ x ∈ S_full,
      spatialGraphProjection 0 1 (Y (Φ_g x)) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := fun x hx => by
    rw [hΦg_Y x hx, spatialGraphProjection_otherHalfBandMap]
  have hΦg_inj : InjOn Φ_g S_full := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hw_eq := hΨ_inj (hlog_mem x₁ hx₁) (hlog_mem x₂ hx₂) hEq
    have hre : Real.log x₁.1 = Real.log x₂.1 := by simpa using congrArg Complex.re hw_eq
    have him : x₁.2 = x₂.2 := by simpa using congrArg Complex.im hw_eq
    exact Prod.ext (Real.log_injOn_pos (hrg_pos.trans hx₁.1.1) (hrg_pos.trans hx₂.1.1) hre) him
  -- Identify `q = Φ_g (ρ_q, φ_q) ∈ U`.
  have hq_Sfull : (ρ_q, φ_q) ∈ S_full :=
    ⟨⟨by linarith only [hr_box, hx_P, hxP_le_ρq], lt_trans hq_rad hrout⟩,
     ⟨by linarith only [hφq_lo, hpi], by rw [hN18_cast]; nlinarith only [hφq_hi, hpi]⟩⟩
  have hq_eq_Φ : q = Φ_g (ρ_q, φ_q) := by
    apply embedded.injective
    rw [hΦg_Y (ρ_q, φ_q) hq_Sfull]
    have hcos_eq : Real.cos φ_q = Real.cos α_q := by
      dsimp [φ_q]; rw [add_comm]
      have := Real.cos_add_nat_mul_two_pi α_q k
      simpa only [mul_comm, mul_assoc, mul_left_comm] using this
    have hsin_eq : Real.sin φ_q = Real.sin α_q := by
      dsimp [φ_q]; rw [add_comm]
      have := Real.sin_add_nat_mul_two_pi α_q k
      simpa only [mul_comm, mul_assoc, mul_left_comm] using this
    ext j; fin_cases j
    · change Y q 0 = ρ_q * Real.cos φ_q
      rw [hcos_eq, Complex.cos_arg (norm_pos_iff.mp hρq_pos)]
      change Y q 0 = ρ_q * (Y q 0 / ρ_q); field_simp [hρq_pos.ne']
    · change Y q 1 = ρ_q * Real.sin φ_q
      rw [hsin_eq, Complex.sin_arg]
      change Y q 1 = ρ_q * (Y q 1 / ρ_q); field_simp [hρq_pos.ne']
    · exact hq_ht
  have hqU : q ∈ U := hq_eq_Φ ▸ hΨ_U _ (hlog_mem _ hq_Sfull)
  -- Unified helper for either endpoint `y_t` (`θ_end = 2π`) or `y_b` (`θ_end = 2(N₁+5)π`).
  have hcore : ∀ (θ_end θ_star sign : ℝ),
      (θ_end = 2 * Real.pi ∨ θ_end = 2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi) →
      (sign = 1 ∨ sign = -1) →
      (sign = 1 → φ_q < θ_star ∧ θ_star < θ_end) →
      (sign = -1 → θ_end < θ_star ∧ θ_star < φ_q) →
      Real.cos θ_end = 1 →
      Real.cos θ_star = -1 →
      Real.pi < θ_star →
      θ_star < (2 * (N₁ : ℝ) + 10) * Real.pi →
      q ∈ connectedComponentIn N_x (Φ_g (x_P, θ_end)) →
      False := by
    intro θ_end θ_star sign hθend_eq hsign hord_pos hord_neg hcos_end hcos_star hθs_gt hθs_lt hq_c
    have hθend_lo : 2 * Real.pi ≤ θ_end := by
      rcases hθend_eq with rfl | rfl
      · exact le_rfl
      · rw [hN15_cast]; nlinarith only [hN1_r, hpi]
    have hθend_hi : θ_end ≤ (2 * (N₁ : ℝ) + 10) * Real.pi := by
      rcases hθend_eq with rfl | rfl
      · nlinarith only [hN1_r, hpi]
      · rw [hN15_cast]; nlinarith only [hpi]
    have hyend_S : (x_P, θ_end) ∈ S_full :=
      ⟨⟨by linarith only [hr_box, hx_P], lt_of_le_of_lt hxP_le_ρq (lt_trans hq_rad hrout)⟩,
       ⟨by linarith only [hθend_lo, hpi], by rw [hN18_cast]; nlinarith only [hθend_hi, hpi]⟩⟩
    have hyend_U : Φ_g (x_P, θ_end) ∈ U := hΨ_U _ (hlog_mem _ hyend_S)
    -- Step 1: Interior nodal path `σ_U : Path y_end q` with `Y (σ_U t) 0 > (x_P + r_box) / 2`.
    let δ_nod : ℝ := (x_P - r_box) / 2
    have hδnod_pos : 0 < δ_nod := by dsimp [δ_nod]; linarith only [hx_P]
    obtain ⟨σ_U, hσU⟩ := cm1_nodal_component_path_in_interior embedded.continuous hUdisk
      hδnod_pos hyend_U hqU hq_c
    -- Step 2: Compact box `S_box = [r_lo, ρ_q] × [π, (2N₁+10)π]` in `S_full`, and harmonic chart `(W, F, Ψ, N)`.
    let r_lo : ℝ := (r_g_in + r_box) / 2
    let r_test : ℝ := (r_box + x_P) / 2
    have hr_lo_in : r_g_in < r_lo := by dsimp [r_lo]; linarith only [hr_box]
    have hr_lo_box : r_lo < r_box := by dsimp [r_lo]; linarith only [hr_box]
    have hr_test_box : r_box < r_test := by dsimp [r_test]; linarith only [hx_P]
    have hr_test_xP : r_test < x_P := by dsimp [r_test]; linarith only [hx_P]
    let S_box : Set (ℝ × ℝ) := Icc r_lo ρ_q ×ˢ Icc Real.pi ((2 * (N₁ : ℝ) + 10) * Real.pi)
    have hSbox_sub : S_box ⊆ S_full := fun x hx =>
      ⟨⟨lt_of_lt_of_le hr_lo_in hx.1.1, lt_of_le_of_lt hx.1.2 (lt_trans hq_rad hrout)⟩,
       ⟨by linarith only [hx.2.1, hpi], by rw [hN18_cast]; nlinarith only [hx.2.2, hpi]⟩⟩
    have hSbox_conv : Convex ℝ S_box := (convex_Icc _ _).prod (convex_Icc _ _)
    have hSbox_comp : IsCompact S_box := isCompact_Icc.prod isCompact_Icc
    let K : Set M := range σ_U ∪ Φ_g '' S_box
    have hK_comp : IsCompact K :=
      (isCompact_range σ_U.continuous).union (hSbox_comp.image_of_continuousOn (hΦg_cont.mono hSbox_sub))
    have hK_U : K ⊆ U := by
      rintro m (⟨t, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact (hσU t).1
      · exact hΨ_U _ (hlog_mem x (hSbox_sub hx))
    obtain ⟨D_U, hDU⟩ := hUdisk
    let V_U : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    let T_U : V_U ≃ₜ ℂ := cm1_nba_disk_plane_homeomorph hUopen D_U hDU
    obtain ⟨W, F, Ψ, N, hKW, -, hΨ_sm, -, -, hharm, hΨ_prop⟩ :=
      cm1_green_disk_harmonic_conformal_chart embedded.injective regular minimal T_U hK_comp hK_U
    have hΦg_W : ∀ x ∈ S_box, Φ_g x ∈ (W : Set M) := fun x hx => hKW (Or.inr ⟨x, hx, rfl⟩)
    -- Step 3: Local crossing chart `(ξ, L_ξ, δ₀)` at `(r_box, θ_star)`.
    let S_rect : Set (ℝ × ℝ) := Ioo r_lo r_test ×ˢ Ioo Real.pi ((2 * (N₁ : ℝ) + 10) * Real.pi)
    have hSrect_open : IsOpen S_rect := isOpen_Ioo.prod isOpen_Ioo
    have hSrect_sub : S_rect ⊆ S_box := fun x hx =>
      ⟨⟨hx.1.1.le, hx.1.2.le.trans (hr_test_xP.le.trans hxP_le_ρq)⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hcenter : (r_box, θ_star) ∈ S_rect := ⟨⟨hr_lo_box, hr_test_box⟩, ⟨hθs_gt, hθs_lt⟩⟩
    have hN2 : N (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩).1 2 ≠ 0 := by
      set z_star : ℂ := (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩).1
      have hz_ball : z_star ∈ ball (0 : ℂ) 1 := (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩).2
      have hunit := (hΨ_prop z_star hz_ball).2.2.2.2
      have hsymm : (F.symm ⟨z_star, hz_ball⟩).1 = Φ_g (r_box, θ_star) := by
        change (F.symm (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩)).1 = _
        simp only [Homeomorph.symm_apply_apply]
      rw [hsymm] at hunit
      have hnv := (cm1_nba_logGraph_nonvertical_and_locInj regular mg
        (hlog_mem _ (hSbox_sub (hSrect_sub hcenter)))).1
      rcases tubeUnitNormalAt_eq (regular (Φ_g (r_box, θ_star)))
          (mem_chart_source ℂ (Φ_g (r_box, θ_star))) hunit with h | h
      · rw [h]; exact hnv
      · rw [h]; exact neg_ne_zero.mpr hnv
    obtain ⟨ξ, L_ξ, δ₀, hδ₀_pos, hξ_fd, hnc, hξ_agree, hξ_inj⟩ :=
      cm1_nba_crossing_chart_of_polar_section hΨ_sm
        (fun w hw => let hp := hΨ_prop w hw; ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩)
        hSrect_open (hΦg_cont.mono (hSrect_sub.trans hSbox_sub))
        (fun x hx => hΦg_W x (hSrect_sub hx)) (fun x hx => hΦg_proj x (hSbox_sub (hSrect_sub hx)))
        hr_box_pos hsign hcenter hN2
    -- Step 4: Build complementary paths `p₁` (circular arc on `Φ_g` at `r_box`) and `p₂` (rest of loop).
    have hx_q_box : (r_box, φ_q) ∈ S_box :=
      ⟨⟨hr_lo_box.le, hx_P.le.trans hxP_le_ρq⟩, ⟨by linarith only [hφq_lo, hpi], by linarith only [hφq_hi, hpi]⟩⟩
    have hx_end_box : (r_box, θ_end) ∈ S_box :=
      ⟨⟨hr_lo_box.le, hx_P.le.trans hxP_le_ρq⟩, ⟨by linarith only [hθend_lo, hpi], hθend_hi⟩⟩
    have hx_end_xP : (x_P, θ_end) ∈ S_box :=
      ⟨⟨(hr_lo_box.trans hx_P).le, hxP_le_ρq⟩, ⟨by linarith only [hθend_lo, hpi], hθend_hi⟩⟩
    have hx_q_ρq : (ρ_q, φ_q) ∈ S_box :=
      ⟨⟨(hr_lo_box.trans (hx_P.trans_le hxP_le_ρq)).le, le_rfl⟩,
       ⟨by linarith only [hφq_lo, hpi], by linarith only [hφq_hi, hpi]⟩⟩
    let p₁ : Path (F ⟨Φ_g (r_box, φ_q), hΦg_W _ hx_q_box⟩).1
        (F ⟨Φ_g (r_box, θ_end), hΦg_W _ hx_end_box⟩).1 :=
      cm1_nba_polar_segment_path hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_box hx_end_box
    let leg_end : Path (F ⟨Φ_g (r_box, θ_end), hΦg_W _ hx_end_box⟩).1
        (F ⟨Φ_g (x_P, θ_end), hΦg_W _ hx_end_xP⟩).1 :=
      cm1_nba_polar_segment_path hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_end_box hx_end_xP
    let leg_nod : Path (F ⟨Φ_g (x_P, θ_end), hΦg_W _ hx_end_xP⟩).1
        (F ⟨Φ_g (ρ_q, φ_q), hΦg_W _ hx_q_ρq⟩).1 :=
      { toFun := fun t => (F ⟨σ_U t, hKW (Or.inl ⟨t, rfl⟩)⟩).1
        continuous_toFun := continuous_subtype_val.comp
          (F.continuous.comp (σ_U.continuous.subtype_mk fun t => hKW (Or.inl ⟨t, rfl⟩)))
        source' := by
          congr 1; apply congrArg F; apply Subtype.ext; exact σ_U.source
        target' := by
          congr 1; apply congrArg F; apply Subtype.ext; exact σ_U.target.trans hq_eq_Φ }
    let leg_q : Path (F ⟨Φ_g (ρ_q, φ_q), hΦg_W _ hx_q_ρq⟩).1
        (F ⟨Φ_g (r_box, φ_q), hΦg_W _ hx_q_box⟩).1 :=
      cm1_nba_polar_segment_path hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_ρq hx_q_box
    let p₂ := (leg_end.trans leg_nod).trans leg_q
    have hleg_nod_val : ∀ u : unitInterval, leg_nod u = (F ⟨σ_U u, hKW (Or.inl ⟨u, rfl⟩)⟩).1 := fun _ => rfl
    have hp₂_cases : ∀ s : unitInterval,
        (∃ u, p₂ s = leg_end u) ∨ (∃ u, p₂ s = leg_nod u) ∨ (∃ u, p₂ s = leg_q u) := fun s => by
      dsimp only [p₂]
      rw [Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply]
        split_ifs
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
    obtain ⟨γ, hγ_cont, hγ_per, hγ_p1, hγ_p2, hγ_cases⟩ := cm1_nba_periodic_loop_of_paths p₁ p₂
    -- Check `γ` lies in `ball 0 1` and `-r_box ≤ Ψ (γ t) 0`.
    have hp1_ball : ∀ s : unitInterval, p₁ s ∈ ball (0 : ℂ) 1 := fun s => by
      obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_box hx_end_box s
      rw [hEq]; exact (F ⟨Φ_g _, hΦg_W _ hx⟩).2
    have hp2_ball : ∀ s : unitInterval, p₂ s ∈ ball (0 : ℂ) 1 := fun s => by
      rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_end_box hx_end_xP u
        rw [hu, hEq]; exact (F ⟨Φ_g _, hΦg_W _ hx⟩).2
      · rw [hu, hleg_nod_val]; exact (F ⟨σ_U u, hKW (Or.inl ⟨u, rfl⟩)⟩).2
      · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_ρq hx_q_box u
        rw [hu, hEq]; exact (F ⟨Φ_g _, hΦg_W _ hx⟩).2
    have hγ_ball : ∀ t : ℝ, γ t ∈ ball (0 : ℂ) 1 := fun t => by
      rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs]; exact hp1_ball s
      · rw [hs]; exact hp2_ball s
    have hΨ_F : ∀ (m : M) (hm : m ∈ (W : Set M)), Ψ (F ⟨m, hm⟩).1 = Y m := fun m hm => by
      have h1 := (hΨ_prop (F ⟨m, hm⟩).1 (F ⟨m, hm⟩).2).1
      have h2 : (F.symm (F ⟨m, hm⟩)).1 = m := by simp only [Homeomorph.symm_apply_apply]
      exact h1.trans (congrArg Y h2)
    have hγ_ge : ∀ t : ℝ, -r_box ≤ Ψ (γ t) 0 := fun t => by
      rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs]
        obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_box hx_end_box s
        rw [hEq, hΨ_F, hΦg_Y _ (hSbox_sub hx)]
        have hr_eq : (1 - (s : ℝ)) * r_box + (s : ℝ) * r_box = r_box := by ring
        change -r_box ≤ ((1 - (s : ℝ)) * r_box + (s : ℝ) * r_box) * Real.cos _
        rw [hr_eq]
        nlinarith only [Real.neg_one_le_cos ((1 - (s : ℝ)) * φ_q + (s : ℝ) * θ_end), hr_box_pos]
      · rw [hs]
        rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
        · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_end_box hx_end_xP u
          rw [hu, hEq, hΨ_F, hΦg_Y _ (hSbox_sub hx)]
          have hφ_eq : (1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end = θ_end := by ring
          change -r_box ≤ ((1 - (u : ℝ)) * r_box + (u : ℝ) * x_P) * Real.cos ((1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end)
          rw [hφ_eq, hcos_end, mul_one]
          nlinarith only [u.2.1, u.2.2, hr_box_pos, hx_P]
        · rw [hu, hleg_nod_val, hΨ_F]
          have h1 := (hσU u).2.1; dsimp [δ_nod] at h1; linarith only [h1, hr_box_pos, hx_P]
        · obtain ⟨hx, hEq⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_ρq hx_q_box u
          rw [hu, hEq, hΨ_F, hΦg_Y _ (hSbox_sub hx)]
          have hφ_eq : (1 - (u : ℝ)) * φ_q + (u : ℝ) * φ_q = φ_q := by ring
          have hcos_φq : 0 < Real.cos φ_q := by
            dsimp [φ_q]; rw [add_comm]
            have h1 := Real.cos_add_nat_mul_two_pi α_q k
            have h2 : Real.cos (α_q + 2 * (k : ℝ) * Real.pi) = Real.cos α_q := by
              simpa only [mul_comm, mul_assoc, mul_left_comm] using h1
            rwa [h2]
          change -r_box ≤ ((1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box) * Real.cos ((1 - (u : ℝ)) * φ_q + (u : ℝ) * φ_q)
          rw [hφ_eq]
          have hr_nn : 0 ≤ (1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box := by
            nlinarith only [u.2.1, u.2.2, hr_box_pos, hρq_pos]
          have hprod : 0 ≤ ((1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box) * Real.cos φ_q :=
            mul_nonneg hr_nn hcos_φq.le
          linarith only [hprod, hr_box_pos]
    -- Step 5: Exact crossing parameters `t_mid`, `α_s`, `δ₀'`.
    let D_ang : ℝ := θ_end - φ_q
    have hD_sign : 0 < sign * D_ang := by
      rcases hsign with rfl | rfl
      · have h := hord_pos rfl; dsimp [D_ang]; linarith only [h.1, h.2]
      · have h := hord_neg rfl; dsimp [D_ang]; linarith only [h.1, h.2]
    have hD_ne : D_ang ≠ 0 := fun h0 => by rw [h0, mul_zero] at hD_sign; exact lt_irrefl 0 hD_sign
    let t_mid : ℝ := (θ_star - φ_q) / (2 * D_ang)
    let α_s : ℝ := 1 / (2 * (sign * D_ang))
    have hα_s_pos : 0 < α_s := div_pos one_pos (by linarith only [hD_sign])
    have ht_mid_pos : 0 < t_mid := by
      dsimp [t_mid, D_ang]
      rcases hsign with rfl | rfl
      · have h := hord_pos rfl; exact div_pos (by linarith only [h.1]) (by linarith only [h.1, h.2])
      · have h := hord_neg rfl; exact div_pos_of_neg_of_neg (by linarith only [h.2]) (by linarith only [h.1, h.2])
    have ht_mid_lt : t_mid < 1 / 2 := by
      dsimp [t_mid, D_ang]
      rcases hsign with rfl | rfl
      · have h := hord_pos rfl
        rw [div_lt_div_iff₀ (by linarith only [h.1, h.2]) two_pos]; linarith only [h.2]
      · have h := hord_neg rfl
        rw [show (θ_star - φ_q) / (2 * (θ_end - φ_q)) = (φ_q - θ_star) / (2 * (φ_q - θ_end)) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring]
        rw [div_lt_div_iff₀ (by linarith only [h.1, h.2]) two_pos]; linarith only [h.1]
    let δ₀' : ℝ := min δ₀ (min (r_test - r_box) (min (r_box - r_lo)
      (min (t_mid / (2 * α_s)) ((1 / 2 - t_mid) / (2 * α_s)))))
    have hδ₀'_pos : 0 < δ₀' := lt_min hδ₀_pos (lt_min (sub_pos.mpr hr_test_box)
      (lt_min (sub_pos.mpr hr_lo_box) (lt_min (div_pos ht_mid_pos (by positivity))
        (div_pos (sub_pos.mpr ht_mid_lt) (by positivity)))))
    have hδ'_le : δ₀' ≤ δ₀ := min_le_left _ _
    have hδ'_test : δ₀' ≤ r_test - r_box := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'_lo : δ₀' ≤ r_box - r_lo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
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
      obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
        hx_q_box hx_end_box ⟨2 * (t_mid + α_s * s), by linarith only [ht_mem.1], by linarith only [ht_mem.2]⟩
      have hs_cb : (s : ℂ) * I ∈ closedBall (0 : ℂ) δ₀ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
        exact (abs_le.mpr hs).trans hδ'_le
      obtain ⟨hx2, hEq2⟩ := hξ_agree ((s : ℂ) * I) hs_cb
      rw [hEq1, hEq2]
      have hr_eq : (1 - 2 * (t_mid + α_s * s)) * r_box + 2 * (t_mid + α_s * s) * r_box =
          r_box + ((s : ℂ) * I).re := by simp; ring
      have hφ_eq : (1 - 2 * (t_mid + α_s * s)) * φ_q + 2 * (t_mid + α_s * s) * θ_end =
          θ_star + sign * ((s : ℂ) * I).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero]
        have htm : 2 * t_mid * D_ang = θ_star - φ_q := by
          dsimp only [t_mid]; field_simp [hD_ne]
        have has : 2 * α_s * D_ang = sign := by
          dsimp only [α_s]
          rcases hsign with rfl | rfl
          · simp only [one_mul]; field_simp [hD_ne]
          · have h2 : 2 * (-1 * D_ang) = -(2 * D_ang) := by ring
            rw [h2, div_neg]; field_simp [hD_ne]
        calc (1 - 2 * (t_mid + α_s * s)) * φ_q + 2 * (t_mid + α_s * s) * θ_end
            = φ_q + (2 * t_mid * D_ang) + (2 * α_s * D_ang) * s := by dsimp only [D_ang]; ring
          _ = φ_q + (θ_star - φ_q) + sign * s := by rw [htm, has]
          _ = θ_star + sign * s := by ring
      congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_g
      exact Prod.ext hr_eq hφ_eq
    have hξ_inj' : ∀ s ∈ Icc (-δ₀') δ₀', s ≠ 0 → ξ ((s : ℂ) * I) ≠ ξ 0 := by
      intro s hs hs0 hEq
      have hs_cb : (s : ℂ) * I ∈ closedBall (0 : ℂ) δ₀ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
        exact (abs_le.mpr hs).trans hδ'_le
      have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) δ₀ := mem_closedBall_self hδ₀_pos.le
      have h := hξ_inj hs_cb h0_cb hEq
      have him := congrArg Complex.im h
      simp at him; exact hs0 him
    have hξ0_val : ξ 0 = (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩).1 := by
      obtain ⟨hx0, hEq0⟩ := hξ_agree 0 (mem_closedBall_self hδ₀_pos.le)
      rw [hEq0]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_g; simp
    have hγ_away : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (t_mid - α_s * δ₀') (t_mid + α_s * δ₀') → γ t ≠ ξ 0 := by
      intro t ht hnot hEq
      by_cases ht_half : t ≤ 1 / 2
      · rw [hγ_p1 t ⟨ht.1, ht_half⟩, hξ0_val] at hEq
        obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
          hx_q_box hx_end_box ⟨2 * t, by linarith only [ht.1], by linarith only [ht_half]⟩
        rw [hEq1] at hEq
        have hΦ_eq : Φ_g _ = Φ_g (r_box, θ_star) :=
          congrArg Subtype.val (F.injective (Subtype.ext hEq))
        have hpair := hΦg_inj (hSbox_sub hx1) (hSbox_sub (hSrect_sub hcenter)) hΦ_eq
        have hφ_eq := congrArg Prod.snd hpair
        dsimp only at hφ_eq
        have ht_eq : t = t_mid := by
          dsimp only [t_mid, D_ang]
          rw [eq_div_iff (mul_ne_zero two_ne_zero hD_ne)]
          linear_combination hφ_eq
        exact hnot ⟨by rw [ht_eq]; linarith only [hα_s_pos, hδ₀'_pos, mul_pos hα_s_pos hδ₀'_pos],
          by rw [ht_eq]; linarith only [hα_s_pos, hδ₀'_pos, mul_pos hα_s_pos hδ₀'_pos]⟩
      · push Not at ht_half
        rw [hγ_p2 t ⟨ht_half.le, ht.2⟩, hξ0_val] at hEq
        have hY_eq : Y (F.symm ⟨p₂ ⟨2 * t - 1, by linarith only [ht_half], by linarith only [ht.2]⟩,
            hp2_ball _⟩).1 = Y (Φ_g (r_box, θ_star)) := by
          rw [← (hΨ_prop _ _).1, hEq, hΨ_F]
        have hY0_star : Y (Φ_g (r_box, θ_star)) 0 = -r_box := by
          rw [hΦg_Y _ (hSbox_sub (hSrect_sub hcenter))]
          change r_box * Real.cos θ_star = -r_box; rw [hcos_star]; ring
        have hY0_pos : 0 < Ψ (p₂ ⟨2 * t - 1, by linarith only [ht_half], by linarith only [ht.2]⟩) 0 := by
          set u0 : unitInterval := ⟨2 * t - 1, by linarith only [ht_half], by linarith only [ht.2]⟩
          rcases hp₂_cases u0 with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
          · obtain ⟨hx, hEq'⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_end_box hx_end_xP u
            rw [hu, hEq', hΨ_F, hΦg_Y _ (hSbox_sub hx)]
            have hφ' : (1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end = θ_end := by ring
            change 0 < ((1 - (u : ℝ)) * r_box + (u : ℝ) * x_P) * Real.cos ((1 - (u : ℝ)) * θ_end + (u : ℝ) * θ_end)
            rw [hφ', hcos_end, mul_one]; nlinarith only [u.2.1, u.2.2, hr_box_pos, hx_P]
          · rw [hu, hleg_nod_val, hΨ_F]
            have h1 := (hσU u).2.1; dsimp [δ_nod] at h1; linarith only [h1, hr_box_pos, hx_P]
          · obtain ⟨hx, hEq'⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_ρq hx_q_box u
            rw [hu, hEq', hΨ_F, hΦg_Y _ (hSbox_sub hx)]
            have hφ' : (1 - (u : ℝ)) * φ_q + (u : ℝ) * φ_q = φ_q := by ring
            have hcos_φq : 0 < Real.cos φ_q := by
              dsimp [φ_q]; rw [add_comm]
              have h1 := Real.cos_add_nat_mul_two_pi α_q k
              have h2 : Real.cos (α_q + 2 * (k : ℝ) * Real.pi) = Real.cos α_q := by
                simpa only [mul_comm, mul_assoc, mul_left_comm] using h1
              rwa [h2]
            change 0 < ((1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box) * Real.cos ((1 - (u : ℝ)) * φ_q + (u : ℝ) * φ_q)
            rw [hφ']
            exact mul_pos (by nlinarith only [u.2.1, u.2.2, hr_box_pos, hx_P, hxP_le_ρq]) hcos_φq
        have hY0_eq : Ψ (p₂ ⟨2 * t - 1, by linarith only [ht_half], by linarith only [ht.2]⟩) 0 = -r_box := by
          rw [hEq, hΨ_F, hY0_star]
        linarith only [hY0_pos, hY0_eq, hr_box_pos]
    -- Helper: any point `Φ_g (r, φ)` in `S_box` disjoint from `γ` under simple polar checks.
    have hmiss_γ : ∀ (r φ : ℝ) (hx : (r, φ) ∈ S_box),
        ((r ≠ r_box ∨ φ = Real.pi) ∧ (r < r_box ∨ Real.cos φ < 0)) →
        (F ⟨Φ_g (r, φ), hΦg_W _ hx⟩).1 ∈ ball (0 : ℂ) 1 \ range γ := by
      intro r φ hx ⟨hnot_arc, hnot_p2⟩
      refine ⟨(F ⟨Φ_g (r, φ), hΦg_W _ hx⟩).2, ?_⟩
      rintro ⟨t, ht⟩
      rcases hγ_cases t with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs] at ht
        obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_box hx_end_box s
        rw [hEq1] at ht
        have hpair := hΦg_inj (hSbox_sub hx1) (hSbox_sub hx)
          (congrArg Subtype.val (F.injective (Subtype.ext ht)))
        have hr1 : r = r_box := by
          have := (congrArg Prod.fst hpair).symm; dsimp only at this; linarith only [this]
        have hφ1 : φ = (1 - (s : ℝ)) * φ_q + (s : ℝ) * θ_end := (congrArg Prod.snd hpair).symm
        rcases hnot_arc with hne | hpi_eq
        · exact hne hr1
        · nlinarith only [hpi_eq, hφ1, s.2.1, s.2.2, hφq_lo, hθend_lo, hpi]
      · rw [hs] at ht
        have hY_eq : Y (F.symm ⟨p₂ s, hp2_ball s⟩).1 = Y (Φ_g (r, φ)) := by
          rw [← (hΨ_prop _ _).1, ht, hΨ_F]
        rcases hp₂_cases s with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
        · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_end_box hx_end_xP u
          rw [hu, hEq1] at ht
          have hpair := hΦg_inj (hSbox_sub hx1) (hSbox_sub hx)
            (congrArg Subtype.val (F.injective (Subtype.ext ht)))
          have hr1 : r = (1 - (u : ℝ)) * r_box + (u : ℝ) * x_P := (congrArg Prod.fst hpair).symm
          have hφ1 : φ = θ_end := by
            have := (congrArg Prod.snd hpair).symm; dsimp only at this; linarith only [this]
          rcases hnot_p2 with hr_lt | hcos_neg
          · nlinarith only [hr_lt, hr1, u.2.1, u.2.2, hx_P]
          · rw [hφ1, hcos_end] at hcos_neg; linarith only [hcos_neg]
        · rw [hu, hleg_nod_val] at ht
          have hm_eq : σ_U u = Φ_g (r, φ) := congrArg Subtype.val (F.injective (Subtype.ext ht))
          have h0_gt : (x_P + r_box) / 2 < Y (Φ_g (r, φ)) 0 := by
            rw [← hm_eq]; have := (hσU u).2.1; dsimp [δ_nod] at this; linarith only [this]
          rw [hΦg_Y _ (hSbox_sub hx)] at h0_gt
          change (x_P + r_box) / 2 < r * Real.cos φ at h0_gt
          have hr_pos : 0 < r := hrg_pos.trans (hSbox_sub hx).1.1
          rcases hnot_p2 with hr_lt | hcos_neg
          · have hle : r * Real.cos φ ≤ r := by nlinarith only [Real.cos_le_one φ, hr_pos]
            linarith only [h0_gt, hle, hr_lt, hx_P]
          · have hle : r * Real.cos φ < 0 := mul_neg_of_pos_of_neg hr_pos hcos_neg
            linarith only [h0_gt, hle, hr_box_pos, hx_P]
        · obtain ⟨hx1, hEq1⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_q_ρq hx_q_box u
          rw [hu, hEq1] at ht
          have hpair := hΦg_inj (hSbox_sub hx1) (hSbox_sub hx)
            (congrArg Subtype.val (F.injective (Subtype.ext ht)))
          have hr1 : r = (1 - (u : ℝ)) * ρ_q + (u : ℝ) * r_box := (congrArg Prod.fst hpair).symm
          have hφ1 : φ = φ_q := by
            have := (congrArg Prod.snd hpair).symm; dsimp only at this; linarith only [this]
          rcases hnot_p2 with hr_lt | hcos_neg
          · nlinarith only [hr_lt, hr1, u.2.1, u.2.2, hx_P, hxP_le_ρq]
          · have hcos_φq : 0 < Real.cos φ_q := by
              dsimp [φ_q]; rw [add_comm]
              have h1 := Real.cos_add_nat_mul_two_pi α_q k
              have h2 : Real.cos (α_q + 2 * (k : ℝ) * Real.pi) = Real.cos α_q := by
                simpa only [mul_comm, mul_assoc, mul_left_comm] using h1
              rwa [h2]
            rw [hφ1] at hcos_neg; linarith only [hcos_neg, hcos_φq]
    -- Step 6: Both side escapes `hesc_pos` and `hesc_neg`!
    have hx_test_star : (r_test, θ_star) ∈ S_box :=
      ⟨⟨(hr_lo_box.trans hr_test_box).le, hr_test_xP.le.trans hxP_le_ρq⟩, ⟨hθs_gt.le, hθs_lt.le⟩⟩
    have hx_lo_star : (r_lo, θ_star) ∈ S_box :=
      ⟨⟨le_rfl, (hr_lo_box.trans (hx_P.trans_le hxP_le_ρq)).le⟩, ⟨hθs_gt.le, hθs_lt.le⟩⟩
    have hx_lo_pi : (r_lo, Real.pi) ∈ S_box :=
      ⟨⟨le_rfl, (hr_lo_box.trans (hx_P.trans_le hxP_le_ρq)).le⟩, ⟨le_rfl, by nlinarith only [hN1_r, hpi]⟩⟩
    have hx_test_pi : (r_test, Real.pi) ∈ S_box :=
      ⟨⟨(hr_lo_box.trans hr_test_box).le, hr_test_xP.le.trans hxP_le_ρq⟩, ⟨le_rfl, by nlinarith only [hN1_r, hpi]⟩⟩
    have hesc_pos : ∀ ε ∈ Ioc (0 : ℝ) (δ₀' / 4),
        ∃ w ∈ ball (0 : ℂ) 1, Ψ w 0 < -r_box ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (ε : ℂ)) w := by
      intro ε ⟨hε_pos, hε_le⟩
      have hε_cb : (ε : ℂ) ∈ closedBall (0 : ℂ) δ₀ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
        linarith only [hε_le, hδ'_le, hδ₀'_pos]
      obtain ⟨hx_e, hξ_e⟩ := hξ_agree (ε : ℂ) hε_cb
      have hx_e' : (r_box + ε, θ_star) ∈ S_box := by
        have := hSrect_sub hx_e; simpa using this
      let seg := cm1_nba_polar_segment_path (F := F) hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_e' hx_test_star
      refine ⟨(F ⟨Φ_g (r_test, θ_star), hΦg_W _ hx_test_star⟩).1,
        (F ⟨Φ_g (r_test, θ_star), hΦg_W _ hx_test_star⟩).2, ?_, ?_⟩
      · rw [hΨ_F, hΦg_Y _ (hSbox_sub hx_test_star)]
        change r_test * Real.cos θ_star < -r_box
        rw [hcos_star]; linarith only [hr_test_box]
      · have hstart : ξ (ε : ℂ) = (F ⟨Φ_g (r_box + ε, θ_star), hΦg_W _ hx_e'⟩).1 := by
          rw [hξ_e]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_g; simp
        rw [hstart]
        refine ⟨seg, fun u => ?_⟩
        obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
          hx_e' hx_test_star u
        rw [hEq_u]
        have hr_gt : r_box < (1 - (u : ℝ)) * (r_box + ε) + (u : ℝ) * r_test := by
          rcases lt_or_ge (u : ℝ) 1 with hu1 | hu1
          · nlinarith only [u.2.1, hu1, hε_pos, hr_test_box]
          · nlinarith only [u.2.2, hu1, hε_pos, hr_test_box]
        have hφ_eq : (1 - (u : ℝ)) * θ_star + (u : ℝ) * θ_star = θ_star := by ring
        exact hmiss_γ _ _ hx_u ⟨Or.inl hr_gt.ne', Or.inr (by rw [hφ_eq, hcos_star]; norm_num)⟩
    have hesc_neg : ∀ ε ∈ Ioc (0 : ℝ) (δ₀' / 4),
        ∃ w ∈ ball (0 : ℂ) 1, Ψ w 0 < -r_box ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (-(ε : ℂ))) w := by
      intro ε ⟨hε_pos, hε_le⟩
      have hε_cb : -(ε : ℂ) ∈ closedBall (0 : ℂ) δ₀ := by
        rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
        linarith only [hε_le, hδ'_le, hδ₀'_pos]
      obtain ⟨hx_e, hξ_e⟩ := hξ_agree (-(ε : ℂ)) hε_cb
      have hx_e' : (r_box - ε, θ_star) ∈ S_box := by
        have := hSrect_sub hx_e; simpa [sub_eq_add_neg] using this
      let s1 := cm1_nba_polar_segment_path (F := F) hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_e' hx_lo_star
      let s2 := cm1_nba_polar_segment_path (F := F) hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_lo_star hx_lo_pi
      let s3 := cm1_nba_polar_segment_path (F := F) hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W hx_lo_pi hx_test_pi
      have hj1 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_g (r_box - ε, θ_star), hΦg_W _ hx_e'⟩).1
          (F ⟨Φ_g (r_lo, θ_star), hΦg_W _ hx_lo_star⟩).1 := ⟨s1, fun u => by
        obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
          hx_e' hx_lo_star u
        rw [hEq_u]
        have hr_lt : (1 - (u : ℝ)) * (r_box - ε) + (u : ℝ) * r_lo < r_box := by
          rcases lt_or_ge (u : ℝ) 1 with hu1 | hu1
          · nlinarith only [u.2.1, hu1, hε_pos, hr_lo_box]
          · nlinarith only [u.2.2, hu1, hε_pos, hr_lo_box]
        exact hmiss_γ _ _ hx_u ⟨Or.inl hr_lt.ne, Or.inl hr_lt⟩⟩
      have hj2 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_g (r_lo, θ_star), hΦg_W _ hx_lo_star⟩).1
          (F ⟨Φ_g (r_lo, Real.pi), hΦg_W _ hx_lo_pi⟩).1 := ⟨s2, fun u => by
        obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
          hx_lo_star hx_lo_pi u
        rw [hEq_u]
        have hr_lt : (1 - (u : ℝ)) * r_lo + (u : ℝ) * r_lo < r_box := by linarith only [hr_lo_box]
        exact hmiss_γ _ _ hx_u ⟨Or.inl hr_lt.ne, Or.inl hr_lt⟩⟩
      have hj3 : JoinedIn (ball (0 : ℂ) 1 \ range γ) (F ⟨Φ_g (r_lo, Real.pi), hΦg_W _ hx_lo_pi⟩).1
          (F ⟨Φ_g (r_test, Real.pi), hΦg_W _ hx_test_pi⟩).1 := ⟨s3, fun u => by
        obtain ⟨hx_u, hEq_u⟩ := cm1_nba_polar_segment_mem hSbox_conv (hΦg_cont.mono hSbox_sub) hΦg_W
          hx_lo_pi hx_test_pi u
        rw [hEq_u]
        have hφ_eq : (1 - (u : ℝ)) * Real.pi + (u : ℝ) * Real.pi = Real.pi := by ring
        exact hmiss_γ _ _ hx_u ⟨Or.inr hφ_eq, Or.inr (by rw [hφ_eq, Real.cos_pi]; norm_num)⟩⟩
      refine ⟨(F ⟨Φ_g (r_test, Real.pi), hΦg_W _ hx_test_pi⟩).1,
        (F ⟨Φ_g (r_test, Real.pi), hΦg_W _ hx_test_pi⟩).2, ?_, ?_⟩
      · rw [hΨ_F, hΦg_Y _ (hSbox_sub hx_test_pi)]
        change r_test * Real.cos Real.pi < -r_box
        rw [Real.cos_pi]; linarith only [hr_test_box]
      · have hstart : ξ (-(ε : ℂ)) = (F ⟨Φ_g (r_box - ε, θ_star), hΦg_W _ hx_e'⟩).1 := by
          rw [hξ_e]; congr 1; apply congrArg F; apply Subtype.ext; apply congrArg Φ_g
          simp [sub_eq_add_neg]
        rw [hstart]
        exact (hj1.trans hj2).trans hj3
    exact cm1_loop_minp_single_crossing_contradiction (hharm 0)
      (F ⟨Φ_g (r_box, θ_star), hΦg_W _ (hSrect_sub hcenter)⟩).2 hnc
      hγ_cont hγ_per hγ_ball hγ_ge hξ_fd hδ₀'_pos hα_s_pos ht_lo ht_hi
      hγ_cross hξ_inj' hγ_away hesc_pos hesc_neg
  -- Dispatch `y_t` (`θ_end = 2π`, `θ_star = 3π`, `sign = -1`) and `y_b` (`θ_end = 2(N₁+5)π`, `θ_star = (2N₁+9)π`, `sign = 1`).
  rcases hq_comp with hqt | hqb
  · refine hcore (2 * Real.pi) (3 * Real.pi) (-1) (Or.inl rfl) (Or.inr rfl)
      (fun h => by norm_num at h)
      (fun _ => ⟨by linarith only [hpi], by linarith only [hφq_lo, hpi]⟩)
      Real.cos_two_pi
      (by rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi])
      (by linarith only [hpi]) (by nlinarith only [hN1_r, hpi]) hqt
  · refine hcore (2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi) ((2 * (N₁ : ℝ) + 9) * Real.pi) 1
      (Or.inr rfl) (Or.inl rfl)
      (fun _ => ⟨by linarith only [hφq_hi, hpi], by rw [hN15_cast]; nlinarith only [hpi]⟩)
      (fun h => by norm_num at h)
      (by
        have h := Real.cos_nat_mul_two_pi (N₁ + 5)
        simpa only [mul_comm, mul_assoc, mul_left_comm] using h)
      (by
        have h := Real.cos_add_nat_mul_two_pi Real.pi (N₁ + 4)
        have heq : Real.pi + ((N₁ + 4 : ℕ) : ℝ) * (2 * Real.pi) = (2 * (N₁ : ℝ) + 9) * Real.pi := by
          push_cast; ring
        rw [heq] at h; rw [h, Real.cos_pi])
      (by nlinarith only [hN1_r, hpi]) (by linarith only [hpi]) hqb


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_nba_logGraph_nonvertical_and_locInj
#print axioms TwoAxisHelicoid.cm1_nodal_avoids_between_sheets_caseA
