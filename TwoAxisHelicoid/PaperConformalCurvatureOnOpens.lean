import TwoAxisHelicoid.CM1ConformalCompletion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Real
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Conformal bilinear field `e^{2 u(z)} (dx² + dy²)` and Gaussian curvature `-e^{-2u} Δu` -/

theorem physical_conformal_open_set_gaussian (Ω:TopologicalSpace.Opens ℂ)
    (hmet : SmoothRiemannianMetric 𝓘(ℝ,ℂ) Ω)
    {u : ℂ → ℝ} (hu_sm : ContDiffOn ℝ ∞ u (Ω:Set ℂ))
    (hu_in : ∀ (x : Ω) (v w : ℂ),
      hmet.inner x v w = Real.exp (2 * u x.1) * inner ℝ v w)
    (x : Ω) :
    surfaceGaussianCurvature hmet x * Real.exp (2 * u x.1) =
      -(fderiv ℝ (fun w => fderiv ℝ u w 1) x.1 1 +
        fderiv ℝ (fun w => fderiv ℝ u w I) x.1 I) := by
  classical
  have hx_ball : x.1 ∈ (Ω:Set ℂ) := x.2
  obtain ⟨d,dp,sub⟩:=Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx_ball)
  let ρ:=d/2
  have hρ_pos:0<ρ:=half_pos dp
  have closed:closedBall x.1 ρ⊆(Ω:Set ℂ):=(closedBall_subset_ball (half_lt_self dp)).trans sub
  have hball_sub:ball x.1 ρ⊆(Ω:Set ℂ):=ball_subset_closedBall.trans closed
  let bump : ContDiffBump x.1 := ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  let u_ext : ℂ → ℝ := fun w => if w ∈ (Ω:Set ℂ) then bump w * u w else 0
  have hu_ext_eq : u_ext =ᶠ[𝓝 x.1] u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ_pos))] with w hw
    have hwb : w ∈ (Ω:Set ℂ) := hball_sub (ball_subset_ball (half_lt_self hρ_pos).le hw)
    have hb1 : bump w = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hw)
    dsimp only [u_ext]
    rw [ite_eq_left_iff.mpr (fun h => absurd hwb h), hb1, one_mul]
  have hu_ext_sm : ContDiff ℝ ∞ u_ext := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ (Ω:Set ℂ)
    · have hev : u_ext =ᶠ[𝓝 w] fun y => bump y * u y := by
        filter_upwards [Ω.isOpen.mem_nhds hw] with y hy
        dsimp only [u_ext]
        exact ite_eq_left_iff.mpr (fun h => absurd hy h)
      exact (bump.contDiff.contDiffAt.mul (hu_sm.contDiffAt (Ω.isOpen.mem_nhds hw))).congr_of_eventuallyEq hev
    · have hopen_out : IsOpen (closedBall x.1 ρ)ᶜ := isClosed_closedBall.isOpen_compl
      have hw_out : w ∈ (closedBall x.1 ρ)ᶜ := fun hin=>hw (closed hin)
      have hev : u_ext =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_out.mem_nhds hw_out] with y hy
        have h0 : bump y = 0 := by
          apply bump.zero_of_le_dist
          have : ρ < dist y x.1 := by simpa [mem_closedBall] using hy
          exact this.le
        dsimp only [u_ext]
        by_cases hyb : y ∈ (Ω:Set ℂ)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hyb h), h0, zero_mul]
        · exact ite_eq_right_iff.mpr (fun h => absurd h hyb)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Local diffeomorphism `Φ := (PartialDiffeomorph.subtypeVal Ω ⟨x⟩).symm`
  let ψ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ω ℂ ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal Ω ⟨x⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ Ω ∞ := ψ.symm
  have hΦ_source_eq : Φ.source = (Ω:Set ℂ) := by
    change (Ω.openPartialHomeomorphSubtypeCoe ⟨x⟩).target = (Ω:Set ℂ)
    exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target Ω ⟨x⟩
  have hΦ_src : x.1 ∈ Φ.source := hΦ_source_eq.symm ▸ hx_ball
  have hΦ_loc : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ x.1 :=
    ⟨Φ, hΦ_src, fun _ _ => rfl⟩
  have hΦ_x : Φ x.1 = x := by
    apply Subtype.ext
    exact ψ.right_inv hΦ_src
  have hK_eq : surfaceGaussianCurvature hmet x =
      coefficientSectional (pullbackMetricCoefficients hmet Φ) x.1 1 I := by
    have h := local_diffeomorph_gaussian_curvature hmet hΦ_loc
    rw [hΦ_x] at h
    exact h.symm
  have hpb_germ : pullbackMetricCoefficients hmet Φ =ᶠ[𝓝 x.1] cm1ConformalBilinear u_ext := by
    filter_upwards [Ω.isOpen.mem_nhds hx_ball, hu_ext_eq.eventuallyEq_nhds] with w hw huw
    have hw_src : w ∈ Φ.source := hΦ_source_eq.symm ▸ hw
    have hΦw : Φ w = ⟨w, hw⟩ := by
      apply Subtype.ext
      exact ψ.right_inv hw_src
    have hcomp_id : (fun y : ℂ => (Φ y).1) =ᶠ[𝓝 w] id := by
      filter_upwards [Ω.isOpen.mem_nhds hw] with y hy
      have hy_src : y ∈ Φ.source := hΦ_source_eq.symm ▸ hy
      exact ψ.right_inv hy_src
    have hmf_val : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : Ω → ℂ) (Φ w) =
        ContinuousLinearMap.id ℝ ℂ := by
      ext v; exact mfderiv_subtype_val_apply Ω (Φ w) v
    have hmf_comp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : Ω → ℂ) (Φ w)).comp
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) w
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (Φ w))
        ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hw_src)).mdifferentiableAt (by simp))
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun y : ℂ => (Φ y).1) w) = _ at h1
      rw [← h1, mfderiv_eq_fderiv, hcomp_id.fderiv_eq, fderiv_id]
      ext v; rfl
    have hmf : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w = ContinuousLinearMap.id ℝ ℂ := by
      ext v
      have hv : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : Ω → ℂ) (Φ w))
          ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) v) = v :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hmf_comp
      rw [hmf_val] at hv
      exact hv
    ext v₁ v₂
    rw [pullbackMetricCoefficients_apply, hmf]
    change hmet.inner (Φ w) v₁ v₂ = cm1ConformalBilinear u_ext w v₁ v₂
    rw [hΦw, hu_in ⟨w, hw⟩ v₁ v₂, cm1ConformalBilinear_apply, huw.self_of_nhds]
    have hin : inner ℝ v₁ v₂ = v₁.re * v₂.re + v₁.im * v₂.im := by
      change (v₂ * star v₁).re = _
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hin]
  have hsec := cm1_conformal_bilinear_curvature (hu_ext_sm.of_le (by simp)) x.1
  rw [hK_eq, coefficientSectional_germ hpb_germ, ← hu_ext_eq.self_of_nhds, hsec]
  have hd1 : (fun w => fderiv ℝ u_ext w 1) =ᶠ[𝓝 x.1] (fun w => fderiv ℝ u w 1) := by
    filter_upwards [hu_ext_eq.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  have hdI : (fun w => fderiv ℝ u_ext w I) =ᶠ[𝓝 x.1] (fun w => fderiv ℝ u w I) := by
    filter_upwards [hu_ext_eq.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  rw [hd1.fderiv_eq, hdI.fderiv_eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_conformal_open_set_gaussian
