import TwoAxisHelicoid.CM1ConformalCompletion
import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartPositive
import TwoAxisHelicoid.SimplyConnectedCovering
import TwoAxisHelicoid.Vendor.Plateau.Topology.Covering.PathLiftingCriterion
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Lift

/-!
# Global Fermi Diffeomorphism on a Complete Nonpositively Curved Disk

On a complete nonpositively curved topological disk `(cm1OpenDisk rb, g)` (produced by
`TwoAxisHelicoid.cm1_conformal_disk_complete_nonpositive`), every unit-speed geodesic `γ(s) = exp_p(s v₀)`
is globally defined and admits a smooth unit normal field `ν(s)` via 1-step Gram–Schmidt against
`I * γ'(s)`.

Because `γ` is a geodesic (`D_s γ' = 0`), the lateral Fermi density `G = g(∂_s Φ, ∂_s Φ)` along
the global Fermi map `Φ(t + s i) = exp_{γ(s)}(t ν(s))` satisfies:
- `G(0, s) = 1`, `∂_t G(0, s) = 0`, and `∂_t² (√G) ≥ 0` everywhere (`K ≤ 0`);
- hence `G(t, s) ≥ 1` everywhere on `ℂ` (both `t ≥ 0` and `t ≤ 0`) and `∂_t G(t, s) ≥ 0` for
  all `t ≥ 0`.

Consequently `Φ : ℂ → cm1OpenDisk rb` is an everywhere length-expanding local diffeomorphism
(`‖dΦ_z(v)‖_g ≥ ‖v‖_ℂ`). By the Mean Value Theorem fence and `isLiftOn.exists_of_compact`, every
smooth path in `cm1OpenDisk rb` lifts along `Φ`, making `Φ` a surjective covering map onto the
simply connected open disk `cm1OpenDisk rb`, hence a **global `C^∞` diffeomorphism
`ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ cm1OpenDisk rb`**!

Finally, we export the curvature-sign inequality `cm1_fermi_max_u_curvature_nonpos`: at an
interior local maximum `s*` of the Fermi distance coordinate `u(s) = (Φ⁻¹(c(s))).re ≥ 0` of a
smooth curve `c` on a locally isometrically immersed surface `Y` whose normal points in the
`-∂_u Φ` direction at `s*`, the geodesic curvature satisfies `almostFlatGeodesicCurvature Y ν_c s* ≤ 0`.
This directly closes CM I `(II.0.23)` (outward normal geodesic non-return) with zero Gauss–Bonnet.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### 1. Global geodesic completeness from compact closed intrinsic balls -/

theorem cm1_expDomain_eq_univ_of_compact
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (hcompact : ∀ (p : M) (R : ℝ),
      IsCompact {x : M | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (p : M) (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    v ∈ Exponential.expDomain g p := by
  let z : ℂ := (normalFrame g p).symm v
  have hv_eq : v = normalFrame g p z := (ContinuousLinearEquiv.apply_symm_apply _ v).symm
  refine disk_cut_free_local_mem_expDomain_of_compact g p (hcompact p ‖z‖) v ?_
  intro t ht htv
  have htz_eq : t • v = normalFrame g p (t • z) := by
    rw [hv_eq, map_smul]
  have htz_dom : normalFrame g p (t • z) ∈ Exponential.expDomain g p := htz_eq ▸ htv
  have hdist : riemannianEDistOf g p (Exponential.expMap g p (t • v)) ≤
      ENNReal.ofReal ‖t • z‖ := by
    rw [htz_eq]
    exact disk_cut_free_local_dist_le g p htz_dom
  have hnorm_le : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    nlinarith only [ht.2, norm_nonneg z]
  exact hdist.trans (ENNReal.ofReal_le_ofReal hnorm_le)

/-! ### 2. Open-disk chart helpers & smooth unit normal along a complete geodesic -/

/-- Canonical inverse of `Subtype.val : cm1OpenDisk rb → ℂ` on `ball (0 : ℂ) rb`. -/
private theorem cm1_openDisk_inv_chart_props {rb : ℝ} (hrb : 0 < rb) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞,
      Φ.source = ball (0 : ℂ) rb ∧
      (∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) rb), Φ w = ⟨w, hw⟩) ∧
      (∀ (w : ℂ) (_ : w ∈ ball (0 : ℂ) rb),
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w = ContinuousLinearMap.id ℝ ℂ) := by
  let p₀ : cm1OpenDisk rb := ⟨0, mem_ball_self hrb⟩
  let ψ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk rb) ℂ ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk rb) ⟨p₀⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞ := ψ.symm
  have hsrc : Φ.source = ball (0 : ℂ) rb := by
    change ((cm1OpenDisk rb).openPartialHomeomorphSubtypeCoe ⟨p₀⟩).target = ball (0 : ℂ) rb
    exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk rb) ⟨p₀⟩
  have hval : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) rb), Φ w = ⟨w, hw⟩ := by
    intro w hw
    apply Subtype.ext
    have hw_src : w ∈ Φ.source := hsrc.symm ▸ hw
    exact ψ.right_inv hw_src
  have hmf : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) rb),
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w = ContinuousLinearMap.id ℝ ℂ := by
    intro w hw
    have hw_src : w ∈ Φ.source := hsrc.symm ▸ hw
    have hcomp_id : (fun y : ℂ => (Φ y).1) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      have hy_src : y ∈ Φ.source := hsrc.symm ▸ hy
      exact ψ.right_inv hy_src
    have hmf_val : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (Φ w) =
        ContinuousLinearMap.id ℝ ℂ := by
      ext v; exact mfderiv_subtype_val_apply (cm1OpenDisk rb) (Φ w) v
    have hmf_comp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (Φ w)).comp
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) w
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (Φ w))
        ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hw_src)).mdifferentiableAt (by simp))
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun y : ℂ => (Φ y).1) w) = _ at h1
      rw [← h1, mfderiv_eq_fderiv, hcomp_id.fderiv_eq, fderiv_id]
      ext v; rfl
    ext v
    have hv : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (Φ w))
        ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) v) = v :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hmf_comp
    rw [hmf_val] at hv
    exact hv
  exact ⟨Φ, hsrc, hval, hmf⟩

/-- Smoothness of a section `s ↦ TotalSpace.mk' ℂ (γ s) (v s)` in the tangent bundle of
`cm1OpenDisk rb`. -/
theorem cm1_openDisk_tangent_mk_contMDiff {rb : ℝ} (hrb : 0 < rb)
    {γ : ℝ → cm1OpenDisk rb} (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞
      (fun s : ℝ => (TotalSpace.mk' ℂ (γ s) (v s) : TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb))) := by
  obtain ⟨Φ, hsrc, hval, hmf⟩ := cm1_openDisk_inv_chart_props hrb
  have hγ1 : ContDiff ℝ ∞ (fun s : ℝ => (γ s).1) :=
    ((contMDiff_subtype_val (n := ∞)).comp hγ).contDiff
  intro s
  have hsec : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞
      (fun σ => (TotalSpace.mk' ℂ (γ σ).1 (v σ) : TangentBundle 𝓘(ℝ,ℂ) ℂ)) s := by
    rw [contMDiffAt_totalSpace]
    refine ⟨hγ1.contMDiff.contMDiffAt, ?_⟩
    have htriv : (fun σ => (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) (γ s).1
        (TotalSpace.mk' ℂ (γ σ).1 (v σ))).2) = fun σ => v σ :=
      funext fun σ => by simp
    rw [htriv]
    exact hv.contMDiff.contMDiffAt
  have htm : ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,ℂ).tangent ∞
      (tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ)
      (TotalSpace.mk' ℂ (γ s).1 (v s) : TangentBundle 𝓘(ℝ,ℂ) ℂ) :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hsrc.symm ▸ (γ s).2))).contMDiffAt_tangentMap
      le_rfl
  have heq : (fun σ => tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ
      (TotalSpace.mk' ℂ (γ σ).1 (v σ) : TangentBundle 𝓘(ℝ,ℂ) ℂ)) =
      fun σ => (TotalSpace.mk' ℂ (γ σ) (v σ) : TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)) := by
    funext σ
    refine TotalSpace.ext (hval (γ σ).1 (γ σ).2) ?_
    have h1 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (γ σ).1 (v σ) : ℂ) = v σ := by
      rw [hmf (γ σ).1 (γ σ).2]; rfl
    exact heq_of_eq h1
  rw [← heq]
  exact htm.comp s hsec

/-- Smoothness of `s ↦ g.inner (γ s) (u s) (w s)` along a smooth curve `γ` in `cm1OpenDisk rb`. -/
theorem cm1_openDisk_inner_contDiff {rb : ℝ} (hrb : 0 < rb)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    {γ : ℝ → cm1OpenDisk rb} (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    {u w : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun s : ℝ => g.inner (γ s) (u s) (w s)) := by
  let cm1DualGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let cm1DualSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let cm1BilinearGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let cm1BilinearSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  obtain ⟨Φ, hsrc, hval, hmf⟩ := cm1_openDisk_inv_chart_props hrb
  have hΦ_sm : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ (ball (0 : ℂ) rb) := hsrc ▸ Φ.contMDiffOn_toFun
  have hpb_sm : ContDiffOn ℝ ∞ (pullbackMetricCoefficients g Φ) (ball (0 : ℂ) rb) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball hΦ_sm
  have hγ1 : ContDiff ℝ ∞ (fun s : ℝ => (γ s).1) :=
    ((contMDiff_subtype_val (n := ∞)).comp hγ).contDiff
  have hcomp : ContDiff ℝ ∞ (fun s : ℝ => pullbackMetricCoefficients g Φ (γ s).1) :=
    hpb_sm.comp_contDiff hγ1 (fun s => (γ s).2)
  have hfun : (fun s : ℝ => g.inner (γ s) (u s) (w s)) =
      fun s : ℝ => pullbackMetricCoefficients g Φ (γ s).1 (u s) (w s) := by
    funext s
    rw [pullbackMetricCoefficients_apply, hmf (γ s).1 (γ s).2, hval (γ s).1 (γ s).2]
    rfl
  rw [hfun]
  exact (hcomp.clm_apply hu).clm_apply hw

/-- Given a complete metric `g` on `cm1OpenDisk rb`, a unit vector `(p, v₀)`, and a sign `σ ∈ {±1}`,
constructs the global unit-speed geodesic `γ(s) = exp_p(s v₀)` equipped with a smooth unit normal
field `ν(s)` (`AlmostFlatNormalCurve g ν`) obtained by Gram–Schmidt from `σ • (I * γ'(s))`. -/
theorem cm1_geodesic_normal_field {rb : ℝ} (hrb : 0 < rb)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hfull : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain g x)
    (p : cm1OpenDisk rb) (v₀ : ℂ)
    (hv₀ : g.inner p v₀ v₀ = 1) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb),
      AlmostFlatNormalCurve g ν ∧
      (∀ s, (ν s).proj = Exponential.expMap g p (s • v₀)) ∧
      (∀ s, Geodesic.HasGeodesicEquationAt g (fun τ => (ν τ).proj) s) ∧
      (ν 0).proj = p ∧
      almostFlatCurveVelocity ν 0 = v₀ ∧
      (g.inner p v₀ (I * v₀) = 0 →
        (ν 0).snd = (σ / Real.sqrt (g.inner p (I * v₀) (I * v₀))) • (I * v₀)) := by
  let v₀T : TangentSpace 𝓘(ℝ,ℂ) p := v₀
  let γ : ℝ → cm1OpenDisk rb := fun s => Exponential.expMap g p (s • v₀T)
  have hγ_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ := by
    let z₀ : ℂ := (normalFrame g p).symm v₀T
    have hγ_eq : γ = fun s => framedExpMap g p (s • z₀) := by
      funext s
      change Exponential.expMap g p (s • v₀T) = framedExpMap g p (s • z₀)
      rw [framedExpMap_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [hγ_eq]
    intro s
    have hsmul : ContDiffAt ℝ ∞ (fun τ : ℝ => τ • z₀) s :=
      contDiffAt_id.smul contDiffAt_const
    exact (contMDiffAt_framedExpMap g p (hfull p (normalFrame g p (s • z₀)))).comp
      (f := fun τ : ℝ => τ • z₀) s hsmul.contMDiffAt
  have hγ_geo : ∀ s, Geodesic.HasGeodesicEquationAt g γ s := fun s =>
    Exponential.hasGeodesicEquationAt_expMap_smul g p v₀T (hfull p (s • v₀T))
  have hγ_0 : γ 0 = p := by
    dsimp [γ]; rw [zero_smul]; exact Exponential.expMap_zero g p
  have hγ_vel0 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 : ℝ →L[ℝ] ℂ) 1 = v₀ :=
    radialCurve_launch_velocity g p v₀
  have hγ_speed : ∀ s, g.inner (γ s) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1) = 1 := by
    intro s
    have hconst := almost_flat_fermi_chart_eq_of_hasDerivAt_zero
      (f := fun τ => g.inner (γ τ) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ τ 1))
      (a := 0) (b := s) (fun τ _ =>
        almost_flat_fermi_chart_speed_hasDerivAt g γ ((hγ_sm τ).of_le (by simp)) (hγ_geo τ))
    rw [hconst]
    have h1 : g.inner (γ 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 1) =
        g.inner p v₀ v₀ :=
      almost_flat_fermi_chart_inner_congr3 g hγ_0 hγ_vel0 hγ_vel0
    exact h1.trans hv₀
  let T : ℝ → ℂ := fun s => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1
  have hT_eq_deriv : T = fun s => deriv (fun τ : ℝ => (γ τ).1) s := by
    funext s
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (γ s))
      ((hγ_sm s).mdifferentiableAt (by simp))
    have hv := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h1
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => (γ τ).1) s 1 : ℂ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (γ s) (T s) at hv
    rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) (γ s) (T s), mfderiv_eq_fderiv] at hv
    have hd : deriv (fun τ : ℝ => (γ τ).1) s = fderiv ℝ (fun τ : ℝ => (γ τ).1) s 1 := rfl
    exact hv.symm.trans hd.symm
  have hT_sm : ContDiff ℝ ∞ T := by
    rw [hT_eq_deriv]
    have hγ1 : ContDiff ℝ ∞ (fun τ : ℝ => (γ τ).1) :=
      ((contMDiff_subtype_val (n := ∞)).comp hγ_sm).contDiff
    exact (hγ1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hIT_sm : ContDiff ℝ ∞ (fun s => I * T s) := contDiff_const.mul hT_sm
  let a : ℝ → ℝ := fun s => g.inner (γ s) (T s) (I * T s)
  have ha_sm : ContDiff ℝ ∞ a := cm1_openDisk_inner_contDiff hrb g hγ_sm hT_sm hIT_sm
  let perp : ℝ → ℂ := fun s => I * T s - a s • T s
  have hperp_sm : ContDiff ℝ ∞ perp := hIT_sm.sub (ha_sm.smul hT_sm)
  have hperp_ne : ∀ s, perp s ≠ 0 := by
    intro s h0
    have hTne : T s ≠ 0 := by
      intro hT0
      let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (γ s)
      have hsp : B (T s) (T s) = 1 := hγ_speed s
      rw [hT0, map_zero] at hsp
      have h0 : (0 : ℝ) = 1 := hsp
      linarith
    have heq : I * T s = (a s : ℂ) * T s := by
      have h1 : I * T s = a s • T s := sub_eq_zero.mp h0
      simpa only [Complex.real_smul] using h1
    have hI : I = (a s : ℂ) := mul_right_cancel₀ hTne heq
    have him := congrArg Complex.im hI
    simp at him
  let normSq : ℝ → ℝ := fun s => g.inner (γ s) (perp s) (perp s)
  have hnormSq_sm : ContDiff ℝ ∞ normSq := cm1_openDisk_inner_contDiff hrb g hγ_sm hperp_sm hperp_sm
  have hnormSq_pos : ∀ s, 0 < normSq s := fun s => g.pos (γ s) (perp s) (hperp_ne s)
  let νVec : ℝ → ℂ := fun s => (σ / Real.sqrt (normSq s)) • perp s
  have hνVec_sm : ContDiff ℝ ∞ νVec := by
    have hsqrt_sm : ContDiff ℝ ∞ (fun s => Real.sqrt (normSq s)) :=
      hnormSq_sm.sqrt (fun s => (hnormSq_pos s).ne')
    have hcoeff_sm : ContDiff ℝ ∞ (fun s => σ / Real.sqrt (normSq s)) :=
      contDiff_const.div hsqrt_sm (fun s => (Real.sqrt_pos.mpr (hnormSq_pos s)).ne')
    exact hcoeff_sm.smul hperp_sm
  let ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) := fun s => TotalSpace.mk' ℂ (γ s) (νVec s)
  have hν_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν :=
    cm1_openDisk_tangent_mk_contMDiff hrb hγ_sm hνVec_sm
  have hν_unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1 := by
    intro s
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (γ s)
    change B ((σ / Real.sqrt (normSq s)) • perp s) ((σ / Real.sqrt (normSq s)) • perp s) = 1
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    change (σ / Real.sqrt (normSq s)) * ((σ / Real.sqrt (normSq s)) * normSq s) = 1
    have hpos : 0 < normSq s := hnormSq_pos s
    have hsq : Real.sqrt (normSq s) ^ 2 = normSq s := Real.sq_sqrt hpos.le
    calc (σ / Real.sqrt (normSq s)) * ((σ / Real.sqrt (normSq s)) * normSq s)
        = σ ^ 2 * (normSq s / Real.sqrt (normSq s) ^ 2) := by ring
      _ = 1 * (normSq s / normSq s) := by rw [hσ, hsq]
      _ = 1 := by rw [one_mul, div_self hpos.ne']
  have hν_orth : ∀ s, g.inner (ν s).proj (almostFlatCurveVelocity ν s) (ν s).snd = 0 := by
    intro s
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (γ s)
    change B (T s) ((σ / Real.sqrt (normSq s)) • (I * T s - a s • T s)) = 0
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    have hTT : B (T s) (T s) = 1 := hγ_speed s
    change (σ / Real.sqrt (normSq s)) * (a s - a s * B (T s) (T s)) = 0
    rw [hTT]; ring
  refine ⟨ν, ⟨hν_sm, hγ_speed, hν_unit, hν_orth⟩, fun _ => rfl, hγ_geo, hγ_0, hγ_vel0, ?_⟩
  intro horth0
  have hT0 : T 0 = v₀ := hγ_vel0
  have ha0 : a 0 = 0 := by
    dsimp [a]
    exact (almost_flat_fermi_chart_inner_congr3 g hγ_0 hT0 (by rw [hT0])).trans horth0
  have hperp0 : perp 0 = I * v₀ := by
    dsimp [perp]; rw [ha0, hT0]; simp
  have hns0 : normSq 0 = g.inner p (I * v₀) (I * v₀) := by
    dsimp [normSq]
    exact almost_flat_fermi_chart_inner_congr3 g hγ_0 hperp0 hperp0
  change (σ / Real.sqrt (normSq 0)) • perp 0 = _
  rw [hns0, hperp0]

/-! ### 3. Initial slope `∂_t G(0, s) = 0` along a geodesic and `G ≥ 1` everywhere -/

/-- Along a geodesic base curve (`HasGeodesicEquationAt`), the Fermi lateral density has zero
initial radial derivative: `∂_t G(0, s₀) = 0`. -/
theorem cm1_geodesic_fermi_initial_slope_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν)
    {s₀ : ℝ} (hgeo : Geodesic.HasGeodesicEquationAt g (fun σ => (ν σ).proj) s₀) :
    radialPartial (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (0, s₀)) = 0 := by
  have hz₀ : polarParameterCLM (0, s₀) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff, zero_smul]
    exact Exponential.zero_mem_expDomain g (ν s₀).proj
  obtain ⟨F, ε, hε, hF, key⟩ := almost_flat_fermi_chart_variation g curve.smooth hz₀
  -- Swap variation arguments: `F' t s = F s t`, so `s ↦ F' 0 s` is the base geodesic `γ(s₀ + s)`
  -- and `t ↦ F' t 0` is the normal ray `t ↦ Φ(t, s₀)`.
  let F' : ℝ → ℝ → M := fun t s => F s t
  have hF' : Variation.IsSmoothVariation (I := 𝓘(ℝ,ℂ)) F' := by
    have hswap : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (8 : ℕ)
        (fun p : ℝ × ℝ => (p.2, p.1)) :=
      contMDiff_snd.prodMk contMDiff_fst
    exact (hF : ContMDiff _ _ _ _).comp hswap
  have zeroε : |(0 : ℝ)| < ε := by rw [abs_zero]; exact hε
  have nbhd0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  have near0 (u : ℝ) (hu : u ∈ Ioo (-ε) ε) : |u| < ε := abs_lt.mpr hu
  have near0sub (u : ℝ) (hu : u ∈ Ioo (-ε) ε) : |u - 0| < ε := by
    simpa only [sub_zero] using near0 u hu
  -- 1. `Variation.speedSq g F' t 0` agrees with `G(t, s₀)` near `t = 0`.
  have hspeed_eq : (fun t : ℝ => almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s₀)))
      =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => Variation.speedSq g F' t 0 := by
    filter_upwards [nbhd0] with t ht
    have here := key 0 t zeroε (near0sub t ht)
    have hpt : F' t 0 = almostFlatFermiMap g ν (polarParameterCLM (t, s₀)) := by
      dsimp [F']; rw [here.1, add_zero]
    have hDt : polarParameterCLM (t, s₀) ∈ almostFlatFermiChartDomain g ν := by
      have h := here.2; rwa [add_zero] at h
    have hΦt := (almost_flat_fermi_chart_mdifferentiableAt g curve.smooth hDt).mdifferentiableAt (by simp)
    have evS : (fun u => F' t u) =ᶠ[𝓝 (0 : ℝ)]
        fun u => almostFlatFermiMap g ν (polarParameterCLM (t, s₀ + u)) := by
      filter_upwards [nbhd0] with u hu
      exact (key u t (near0 u hu) (near0sub t ht)).1
    have hS : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' t u) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s₀)) I :=
      (DFunLike.congr_fun (evS.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)).trans
        (almost_flat_fermi_chart_lateral_shift_mfderiv hΦt)
    unfold almostFlatFermiChartLateralSquare Variation.speedSq
    rw [pullbackMetricCoefficients_apply]
    exact (almost_flat_fermi_chart_inner_congr3 g hpt hS hS).symm
  have hspeed_deriv := Variation.speedSq_hasDerivAt g F' 0 hF'
  -- 2. Base curve `s ↦ F' 0 s = γ(s₀ + s)` is a geodesic at `s = 0`.
  have hbase_eq : (fun s : ℝ => F' 0 s) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => (ν (s₀ + s)).proj := by
    filter_upwards [nbhd0] with s hs
    dsimp [F']
    rw [(key s 0 (near0 s hs) (by rw [sub_self]; exact zeroε)).1, almost_flat_fermi_chart_base]
  have hgeo_shift : Geodesic.HasGeodesicEquationAt g (fun s : ℝ => (ν (s₀ + s)).proj) 0 := by
    rcases hgeo with ⟨v, a, hd1, hev, hd2, heq⟩
    have hcl : Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun s : ℝ => (ν (s₀ + s)).proj) 0 =
        fun s => Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun σ => (ν σ).proj) s₀ (s₀ + s) := by
      funext s; simp only [Geodesic.chartLocalCurve, add_zero]
    have hshift_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s₀ + s) 1 t := fun t =>
      (hasDerivAt_id t).const_add s₀
    have hd1_0 : HasDerivAt (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ))
        (fun σ => (ν σ).proj) s₀) v (s₀ + 0) := by
      simpa only [add_zero] using hd1
    have hd1' : HasDerivAt (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ))
        (fun s : ℝ => (ν (s₀ + s)).proj) 0) v 0 := by
      rw [hcl]
      have h := hd1_0.scomp (0 : ℝ) (hshift_deriv 0)
      rw [one_smul] at h
      exact h
    have hderiv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun τ => (ν (s₀ + τ)).proj) 0)
          (deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun σ => (ν σ).proj) s₀) (s₀ + s)) s := by
      have hcont : Tendsto (fun s : ℝ => s₀ + s) (𝓝 (0 : ℝ)) (𝓝 s₀) := by
        have hc : ContinuousAt (fun s : ℝ => s₀ + s) 0 :=
          continuousAt_const.add continuousAt_id
        simpa only [add_zero] using hc.tendsto
      filter_upwards [hcont hev] with s hs
      change HasDerivAt (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun σ => (ν σ).proj) s₀)
        (deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun σ => (ν σ).proj) s₀) (s₀ + s)) (s₀ + s) at hs
      rw [hcl]
      have h := hs.scomp s (hshift_deriv s)
      rw [one_smul] at h
      exact h
    have hderiv_eq_ev : (fun s => deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ))
        (fun τ => (ν (s₀ + τ)).proj) 0) s) =ᶠ[𝓝 (0 : ℝ)]
        fun s => deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ)) (fun σ => (ν σ).proj) s₀) (s₀ + s) :=
      hderiv_ev.mono fun s hs => hs.deriv
    refine ⟨v, a, hd1', ?_, ?_, ?_⟩
    · filter_upwards [hderiv_ev, hderiv_eq_ev] with s hs hseq
      rwa [hseq]
    · have hd2_0 : HasDerivAt (fun s => deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ))
          (fun σ => (ν σ).proj) s₀) s) a (s₀ + 0) := by
        simpa only [add_zero] using hd2
      have hd2' : HasDerivAt (fun s => deriv (Geodesic.chartLocalCurve (I := 𝓘(ℝ,ℂ))
          (fun σ => (ν σ).proj) s₀) (s₀ + s)) a 0 := by
        have h := hd2_0.scomp (0 : ℝ) (hshift_deriv 0)
        rw [one_smul] at h
        exact h
      exact hd2'.congr_of_eventuallyEq hderiv_eq_ev
    · simpa only [add_zero] using heq
  have hgeo0 : Geodesic.HasGeodesicEquationAt g (fun s : ℝ => F' 0 s) 0 :=
    Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at hbase_eq.eq_of_nhds hbase_eq hgeo_shift
  have hincl : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (8 : ℕ) (fun s : ℝ => ((0 : ℝ), s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 (fun s => F' 0 s) 0 :=
    (((hF' : ContMDiff _ _ _ _).comp hincl).contMDiffAt).of_le (by norm_num)
  have hDV : CovariantDerivativeAlong.covDerivAlong g (fun s => F' 0 s)
      (fun s => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' 0 u) s (1 : ℝ)) 0 = 0 :=
    CovariantDerivativeAlong.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      g (fun s => F' 0 s) 0 hγ hgeo0
  -- 3. Along `s ↦ F' 0 s`, `g(∂_s F', ∂_t F') = g(γ', ν) = 0` identically near `s = 0`.
  have horth_ev : (fun s : ℝ => g.inner (F' 0 s)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' 0 u) s (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' u s) 0 (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [nbhd0] with s hs
    have here := key s 0 (near0 s hs) (by rw [sub_self]; exact zeroε)
    have hpt : F' 0 s = almostFlatFermiMap g ν (polarParameterCLM (0, s₀ + s)) := here.1
    have hDs : polarParameterCLM (0, s₀ + s) ∈ almostFlatFermiChartDomain g ν := here.2
    have hΦs := (almost_flat_fermi_chart_mdifferentiableAt g curve.smooth hDs).mdifferentiableAt (by simp)
    have evS : (fun u => F' 0 u) =ᶠ[𝓝 s]
        fun u => almostFlatFermiMap g ν (polarParameterCLM (0, s₀ + u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact (key u 0 (near0 u hu) (by rw [sub_self]; exact zeroε)).1
    have evT : (fun u => F' u s) =ᶠ[𝓝 (0 : ℝ)]
        fun u => almostFlatFermiMap g ν (polarParameterCLM (u, s₀ + s)) := by
      filter_upwards [nbhd0] with u hu
      exact (key s u (near0 s hs) (near0sub u hu)).1
    have hS : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' 0 u) s (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (0, s₀ + s)) I := by
      have hshift : (fun u : ℝ => almostFlatFermiMap g ν (polarParameterCLM (0, s₀ + u))) =
          (fun u : ℝ => almostFlatFermiMap g ν (polarParameterCLM (0, (s₀ + s) + (u - s)))) := by
        funext u; congr 1; exact congrArg polarParameterCLM (Prod.ext rfl (by ring))
      have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ)) (I'' := 𝓘(ℝ,ℂ))
        (f := fun u : ℝ => u - s)
        (g := fun v : ℝ => almostFlatFermiMap g ν (polarParameterCLM (0, (s₀ + s) + v)))
        (x := s) (y := 0)
        (by
          have h1 : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞
              (fun v : ℝ => polarParameterCLM (0, (s₀ + s) + v)) 0 :=
            (polarParameterCLM.contDiff.comp (contDiff_const.prodMk
              (contDiff_const.add contDiff_id))).contMDiff.contMDiffAt
          have h2 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν)
              (polarParameterCLM (0, (s₀ + s) + 0)) := by
            simpa only [add_zero] using almost_flat_fermi_chart_mdifferentiableAt g curve.smooth hDs
          exact (h2.comp 0 h1).mdifferentiableAt (by simp))
        ((hasDerivAt_id s |>.sub_const s).differentiableAt.mdifferentiableAt)
        (sub_self s) (1 : ℝ)
      have hsub1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun u : ℝ => u - s) s (1 : ℝ) = 1 := by
        have hd : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun u : ℝ => u - s) s 1 = 1
        rw [hd.hasFDerivAt.fderiv]; simp
      have hmid : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)
          (fun u => almostFlatFermiMap g ν (polarParameterCLM (0, s₀ + u))) s (1 : ℝ) =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)
          (fun v => almostFlatFermiMap g ν (polarParameterCLM (0, (s₀ + s) + v))) 0 (1 : ℝ) := by
        rw [hshift]
        exact hcomp.trans (congrArg _ hsub1)
      exact (DFunLike.congr_fun (evS.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)).trans
        (hmid.trans (almost_flat_fermi_chart_lateral_shift_mfderiv hΦs))
    have hT : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' u s) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (0, s₀ + s)) (1 : ℂ) :=
      (DFunLike.congr_fun (evT.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)).trans
        (almost_flat_fermi_chart_radial_mfderiv hΦs)
    refine (almost_flat_fermi_chart_inner_congr3 g hpt hS hT).trans ?_
    exact (g.symm _ _ _).trans (almost_flat_fermi_chart_gauss g curve hDs)
  -- 4. Differentiate `g(∂_s F', ∂_t F') = 0` at `s = 0` and apply `commute_ds_dt_intrinsic`.
  have hVdiff := Variation.velocityField_chartRep_differentiableAt F' hF' 0
  have hWdiff := Variation.variationField_chartRep_differentiableAt F' hF' 0
  have hmc := Variation.inner_deriv_at (n := 2) (by norm_num) g (fun s => F' 0 s)
    (fun s => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' 0 u) s (1 : ℝ))
    (fun s => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' u s) 0 (1 : ℝ)) 0 hγ hVdiff hWdiff
  have hzero : HasDerivAt (fun s : ℝ => g.inner (F' 0 s)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' 0 u) s (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F' u s) 0 (1 : ℝ))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq horth_ev
  have heq0 := hmc.unique hzero
  rw [hDV, map_zero, zero_apply, zero_add] at heq0
  have hcomm := Variation.commute_ds_dt_intrinsic g F' hF' 0
  rw [← hcomm, g.symm] at heq0
  -- 5. Combine with `hspeed_deriv` and `almost_flat_fermi_chart_radial_line`.
  have hGdiff : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν)
      (polarParameterCLM (0, s₀)) :=
    ((almost_flat_fermi_chart_lateral_square_smooth g curve.smooth).contDiffAt
      ((almost_flat_fermi_chart_domain_open g curve.smooth).mem_nhds hz₀)).differentiableAt (by simp)
  have hlineG := almost_flat_fermi_chart_radial_line hGdiff
  have hlineG' := hspeed_deriv.congr_of_eventuallyEq hspeed_eq
  have hval := hlineG.unique hlineG'
  linarith [hval, heq0]

/-- Along any complete geodesic normal curve in a `K ≤ 0` surface, for `t ≥ 0`:
`1 ≤ G(t, s)` and `0 ≤ ∂_t G(t, s)`. -/
theorem cm1_geodesic_fermi_density_nonneg_ge_one
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν)
    (hgeo : ∀ s, Geodesic.HasGeodesicEquationAt g (fun σ => (ν σ).proj) s)
    (hdom : almostFlatFermiChartDomain g ν = univ) (s : ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    (∀ t ∈ Icc 0 R, 1 ≤ almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s))) ∧
    (∀ t ∈ Icc 0 R,
      0 ≤ radialPartial (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (t, s))) := by
  let f : ℝ → ℝ := fun t => almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s))
  have inD (t : ℝ) : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν := by
    rw [hdom]; trivial
  have smoothG := almost_flat_fermi_chart_lateral_square_smooth g curve.smooth
  have openD := almost_flat_fermi_chart_domain_open g curve.smooth
  have fcont : ContinuousOn f (Icc 0 R) := fun t _ =>
    (((smoothG.contDiffAt (openD.mem_nhds (inD t))).continuousAt).comp
      (f := fun τ : ℝ => polarParameterCLM (τ, s)) (x := t)
      (almost_flat_fermi_chart_horizontal_hasDerivAt t s).continuousAt).continuousWithinAt
  have f0 : f 0 = 1 := almost_flat_fermi_chart_lateral_square_base g curve s
  have openU := almost_flat_fermi_chart_regular_open g curve.smooth
  have rootSmooth := almost_flat_fermi_chart_root_smooth g curve.smooth
  have slope0_root : radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
      (polarParameterCLM (0, s)) = 0 := by
    have hdiff : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν)
        (polarParameterCLM (0, s)) :=
      (smoothG.contDiffAt (openD.mem_nhds (inD 0))).differentiableAt (by simp)
    have hroot := hdiff.hasFDerivAt.sqrt
      (by rw [almost_flat_fermi_chart_lateral_square_base g curve s]; exact one_ne_zero)
    have hslope := cm1_geodesic_fermi_initial_slope_zero g curve (hgeo s)
    unfold radialPartial at hslope ⊢
    rw [hroot.fderiv, _root_.smul_apply, smul_eq_mul, hslope, mul_zero]
  have claim (T : ℝ) (pos : ∀ t ∈ Icc 0 T, 0 < f t) :
      (∀ t ∈ Icc 0 T, 1 ≤ f t) ∧
      (∀ t ∈ Icc 0 T,
        0 ≤ radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
          (polarParameterCLM (t, s))) := by
    have inU (t : ℝ) (ht : t ∈ Icc 0 T) :
        polarParameterCLM (t, s) ∈ almostFlatFermiChartRegular g ν := ⟨inD t, pos t ht⟩
    have rootAt (t : ℝ) (ht : t ∈ Icc 0 T) := rootSmooth.contDiffAt (openU.mem_nhds (inU t ht))
    have first (t : ℝ) (ht : t ∈ Icc 0 T) := almost_flat_fermi_chart_radial_line
      ((rootAt t ht).differentiableAt (by simp))
    have second (t : ℝ) (ht : t ∈ Icc 0 T) := almost_flat_fermi_chart_radial_line
      (f := radialPartial (fun z => Real.sqrt (almostFlatFermiChartLateralSquare g ν z)))
      ((((rootAt t ht).fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℂ)))).differentiableAt (by simp))
    have lower := almost_flat_fermi_chart_convex_lower first second
      (fun t ht => almost_flat_fermi_chart_root_convex g nonpositive curve (inU t ht))
      (by rw [slope0_root])
    have mono' : MonotoneOn (fun t => radialPartial
        (fun z => Real.sqrt (almostFlatFermiChartLateralSquare g ν z))
        (polarParameterCLM (t, s))) (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      · intro t ht; exact (second t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (second t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(second t (Ioo_subset_Icc_self ht)).deriv]
        exact almost_flat_fermi_chart_root_convex g nonpositive curve (inU t (Ioo_subset_Icc_self ht))
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := lower t ht
      have base1 : Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s))) = 1 := by
        rw [almost_flat_fermi_chart_lateral_square_base g curve s, Real.sqrt_one]
      change Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s))) ≤
        Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (t, s))) at h
      rw [base1] at h
      exact Real.one_le_sqrt.mp h
    · have h : radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
          (polarParameterCLM (0, s)) ≤
          radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
            (polarParameterCLM (t, s)) :=
        mono' ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
      rwa [slope0_root] at h
  have pos : ∀ t ∈ Icc 0 R, 0 < f t := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t₁, ht₁, hf₁⟩ := hneg
    let B : Set ℝ := Icc 0 R ∩ f ⁻¹' Iic 0
    have closedB : IsClosed B := fcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have neB : B.Nonempty := ⟨t₁, ht₁, hf₁⟩
    have bddB : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have memT₀ : sInf B ∈ B := closedB.csInf_mem neB bddB
    have before (t : ℝ) (ht : t ∈ Ico 0 (sInf B)) : 0 < f t := by
      by_contra hle
      push Not at hle
      have : sInf B ≤ t := csInf_le bddB ⟨⟨ht.1, ht.2.le.trans memT₀.1.2⟩, hle⟩
      linarith [ht.2]
    have positiveT₀ : 0 < sInf B := by
      rcases eq_or_lt_of_le memT₀.1.1 with h | h
      · have h' : f (sInf B) ≤ 0 := memT₀.2
        rw [← h, f0] at h'
        linarith
      · exact h
    have lower (t : ℝ) (ht : t ∈ Ioo 0 (sInf B)) : 1 ≤ f t :=
      (claim t (fun τ hτ => before τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)).1 t ⟨ht.1.le, le_rfl⟩
    have tendsto : Tendsto f (𝓝[Ioo 0 (sInf B)] (sInf B)) (𝓝 (f (sInf B))) :=
      (fcont (sInf B) memT₀.1).tendsto.mono_left
        (nhdsWithin_mono _ (fun t ht => ⟨ht.1.le, ht.2.le.trans memT₀.1.2⟩))
    have : (𝓝[Ioo 0 (sInf B)] (sInf B)).NeBot := right_nhdsWithin_Ioo_neBot positiveT₀
    have limit : 1 ≤ f (sInf B) := ge_of_tendsto tendsto (eventually_nhdsWithin_of_forall lower)
    have h' : f (sInf B) ≤ 0 := memT₀.2
    linarith
  obtain ⟨hge1, hslope_root⟩ := claim R pos
  refine ⟨hge1, fun t ht => ?_⟩
  have hpos_t : 0 < f t := pos t ht
  have hdiff_G : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν)
      (polarParameterCLM (t, s)) :=
    (smoothG.contDiffAt (openD.mem_nhds (inD t))).differentiableAt (by simp)
  have hroot := hdiff_G.hasFDerivAt.sqrt hpos_t.ne'
  have hrel : radialPartial (fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w))
      (polarParameterCLM (t, s)) =
      (2 * Real.sqrt (f t))⁻¹ *
        radialPartial (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (t, s)) := by
    unfold radialPartial
    rw [hroot.fderiv, _root_.smul_apply, smul_eq_mul, one_div]
  have hsr := hslope_root t ht
  rw [hrel] at hsr
  have hinv_pos : 0 < (2 * Real.sqrt (f t))⁻¹ := by
    have : 0 < Real.sqrt (f t) := Real.sqrt_pos.mpr hpos_t
    positivity
  exact nonneg_of_mul_nonneg_right hsr hinv_pos

/-- On `cm1OpenDisk rb`, `1 ≤ G(z)` everywhere on `ℂ` (both `z.re ≥ 0` and `z.re < 0`), and
`0 ≤ ∂_t G(z)` for `z.re ≥ 0`. -/
theorem cm1_geodesic_fermi_density_ge_one_all {rb : ℝ} (hrb : 0 < rb)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (nonpositive : ∀ (x : cm1OpenDisk rb) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)} (curve : AlmostFlatNormalCurve g ν)
    (hgeo : ∀ s, Geodesic.HasGeodesicEquationAt g (fun σ => (ν σ).proj) s)
    (hfull : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain g x) :
    (∀ z : ℂ, 1 ≤ almostFlatFermiChartLateralSquare g ν z) ∧
    (∀ z : ℂ, 0 ≤ z.re →
      0 ≤ radialPartial (almostFlatFermiChartLateralSquare g ν) z) := by
  have hdom : almostFlatFermiChartDomain g ν = univ := by
    ext z; simp [almostFlatFermiChartDomain, hfull]
  -- Also build negated normal `ν⁻(s) = ⟨γ s, -ν(s).snd⟩` for `z.re < 0`.
  let νNeg : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) :=
    fun s => TotalSpace.mk' ℂ (ν s).proj (-(ν s).snd)
  have hνNeg_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ νNeg := by
    have hγ_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun s => (ν s).proj) :=
      (contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))).comp curve.smooth
    have hv_sm : ContDiff ℝ ∞ (fun s : ℝ => (-(ν s).snd : ℂ)) := by
      have h1 : ContDiff ℝ ∞ (fun s : ℝ => ((ν s).snd : ℂ)) := by
        have htm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞
            (fun s => tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (ν s)) :=
          ((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap le_rfl).comp curve.smooth
        refine contDiff_iff_contDiffAt.mpr fun s => ?_
        have h2 := (contMDiffAt_totalSpace.mp (htm s)).2
        have htriv : (fun σ => (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ))
            (tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (ν s)).proj
            (tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
              (Subtype.val : cm1OpenDisk rb → ℂ) (ν σ))).2) = fun σ => ((ν σ).snd : ℂ) := by
          funext σ
          change (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) ((ν s).proj : ℂ)
            (TotalSpace.mk' ℂ ((ν σ).proj : ℂ)
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (ν σ).proj (ν σ).snd))).2 =
            (ν σ).snd
          simp [mfderiv_subtype_val_apply]; rfl
        rw [htriv] at h2
        exact h2.contDiffAt
      exact h1.neg
    exact cm1_openDisk_tangent_mk_contMDiff hrb hγ_sm hv_sm
  have hcurveNeg : AlmostFlatNormalCurve g νNeg := by
    refine ⟨hνNeg_sm, curve.speed, ?_, ?_⟩
    · intro s
      let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (ν s).proj
      let w : ℂ := (ν s).snd
      change B (-w) (-w) = 1
      rw [map_neg, map_neg, _root_.neg_apply, neg_neg]
      exact curve.unit s
    · intro s
      let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (ν s).proj
      let w : ℂ := (ν s).snd
      have hc : B (almostFlatCurveVelocity ν s) w = 0 := curve.normal s
      change B (almostFlatCurveVelocity ν s) (-w) = 0
      rw [map_neg, hc, neg_zero]
  have hdomNeg : almostFlatFermiChartDomain g νNeg = univ := by
    ext z; simp [almostFlatFermiChartDomain, hfull]
  have hmapNeg : ∀ z : ℂ,
      almostFlatFermiMap g νNeg z = almostFlatFermiMap g ν (polarParameterCLM (-z.re, z.im)) := by
    intro z
    unfold almostFlatFermiMap
    rw [polarParameterCLM_re, polarParameterCLM_im]
    change Exponential.expMap g (ν z.im).proj (z.re • (-(ν z.im).snd)) =
      Exponential.expMap g (ν z.im).proj ((-z.re) • (ν z.im).snd)
    rw [smul_neg, neg_smul]
  have hGNeg : ∀ t s : ℝ,
      almostFlatFermiChartLateralSquare g νNeg (polarParameterCLM (t, s)) =
        almostFlatFermiChartLateralSquare g ν (polarParameterCLM (-t, s)) := by
    intro t s
    have hD : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g νNeg) (polarParameterCLM (t, s)) I =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (-t, s)) I := by
      have h1 := (almost_flat_fermi_chart_lateral_mfderiv (t := t) (s := s)
        ((almost_flat_fermi_chart_mdifferentiableAt g hcurveNeg.smooth
          (z := polarParameterCLM (t, s)) (by rw [hdomNeg]; trivial)).mdifferentiableAt (by simp))).symm
      have h2 := (almost_flat_fermi_chart_lateral_mfderiv (t := -t) (s := s)
        ((almost_flat_fermi_chart_mdifferentiableAt g curve.smooth
          (z := polarParameterCLM (-t, s)) (by rw [hdom]; trivial)).mdifferentiableAt (by simp))).symm
      have hfun : (fun σ : ℝ => almostFlatFermiMap g νNeg (polarParameterCLM (t, σ))) =
          fun σ : ℝ => almostFlatFermiMap g ν (polarParameterCLM (-t, σ)) := by
        funext σ
        rw [hmapNeg, polarParameterCLM_re, polarParameterCLM_im]
      rw [h1, h2, hfun]
      rfl
    have hpt : almostFlatFermiMap g νNeg (polarParameterCLM (t, s)) =
        almostFlatFermiMap g ν (polarParameterCLM (-t, s)) := by
      rw [hmapNeg, polarParameterCLM_re, polarParameterCLM_im]
    unfold almostFlatFermiChartLateralSquare
    rw [pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply]
    exact almost_flat_fermi_chart_inner_congr3 g hpt hD hD
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · rw [← almost_flat_fermi_chart_parameter_eq z]
    rcases le_or_gt 0 z.re with hge | hlt
    · exact (cm1_geodesic_fermi_density_nonneg_ge_one g nonpositive curve hgeo hdom z.im hge).1
        z.re ⟨hge, le_rfl⟩
    · have hpos : 0 ≤ -z.re := by linarith
      have h1 := (cm1_geodesic_fermi_density_nonneg_ge_one g nonpositive hcurveNeg hgeo hdomNeg
        z.im hpos).1 (-z.re) ⟨hpos, le_rfl⟩
      rw [hGNeg (-z.re) z.im, neg_neg] at h1
      exact h1
  · rw [← almost_flat_fermi_chart_parameter_eq z]
    exact (cm1_geodesic_fermi_density_nonneg_ge_one g nonpositive curve hgeo hdom z.im hz).2
      z.re ⟨hz, le_rfl⟩

/-! ### 4. Global Fermi diffeomorphism `ℂ ≃ₘ cm1OpenDisk rb` via path lifting -/

/-- **Global Fermi Diffeomorphism**: on a complete `K ≤ 0` disk `(cm1OpenDisk rb, g)`, the Fermi
map `Φ(t + s i) = exp_{γ(s)}(t ν(s))` along any complete unit-speed geodesic `γ` with smooth unit
normal `ν` is a **global `C^∞` diffeomorphism `ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ cm1OpenDisk rb`** with
pullback metric `dt² + G ds²`, `G ≥ 1` everywhere, and `∂_t G ≥ 0` on `{t ≥ 0}`. -/
theorem cm1_complete_fermi_global_diffeomorph {rb : ℝ} (hrb : 0 < rb)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (nonpositive : ∀ (x : cm1OpenDisk rb) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hcompact : ∀ (p : cm1OpenDisk rb) (R : ℝ),
      IsCompact {x : cm1OpenDisk rb | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)} (curve : AlmostFlatNormalCurve g ν)
    (hgeo : ∀ s, Geodesic.HasGeodesicEquationAt g (fun σ => (ν σ).proj) s) :
    ∃ Φ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ cm1OpenDisk rb,
      (∀ z : ℂ, Φ z = almostFlatFermiMap g ν z) ∧
      (∀ z : ℂ, 1 ≤ almostFlatFermiChartLateralSquare g ν z) ∧
      (∀ z : ℂ, 0 ≤ z.re →
        0 ≤ radialPartial (almostFlatFermiChartLateralSquare g ν) z) := by
  have _ : LocallyCompactSpace (cm1OpenDisk rb) := isOpen_ball.locallyCompactSpace
  let cm1DiskSigma : SigmaCompactSpace (cm1OpenDisk rb) := inferInstance
  have hfull : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain g x :=
    cm1_expDomain_eq_univ_of_compact g hcompact
  have hdom : almostFlatFermiChartDomain g ν = univ := by
    ext z; simp [almostFlatFermiChartDomain, hfull]
  obtain ⟨hG_ge1, hG_mono⟩ :=
    cm1_geodesic_fermi_density_ge_one_all hrb g nonpositive curve hgeo hfull
  let F : ℂ → cm1OpenDisk rb := almostFlatFermiMap g ν
  have hlocU : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F univ :=
    almost_flat_fermi_chart_local_diffeo g curve isOpen_univ (by rw [hdom])
      (fun z _ => lt_of_lt_of_le zero_lt_one (hG_ge1 z))
  have hloc : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr hlocU
  -- Smooth path lifting along `F` via MVT fence (`G ≥ 1` ⇒ `‖η'‖ ≤ ‖α'‖_g`).
  have hlift : ∀ α : ℝ → cm1OpenDisk rb, ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ α (Icc 0 1) →
      ∀ z₀ : ℂ, F z₀ = α 0 →
      ∃ η : ℝ → ℂ, ContinuousOn η (Icc 0 1) ∧ η 0 = z₀ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, F (η t) = α t := by
    intro α hα z₀ hz₀
    -- Continuous speed bound `M_α` on `[0, 1]`.
    obtain ⟨Ψ, hΨ_src, hΨ_val, hΨ_mf⟩ := cm1_openDisk_inv_chart_props hrb
    let cm1DualGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    let cm1DualSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    let cm1BilinearGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let cm1BilinearSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    have hpb_cont : ContinuousOn (pullbackMetricCoefficients g Ψ) (ball (0 : ℂ) rb) :=
      (contDiffOn_pullback_metric_coefficients g isOpen_ball (hΨ_src ▸ Ψ.contMDiffOn_toFun)).continuousOn
    have hα1 : ContDiffOn ℝ ∞ (fun s : ℝ => (α s).1) (Icc 0 1) :=
      ((contMDiff_subtype_val (n := ∞)).comp_contMDiffOn hα).contDiffOn
    have hα1_deriv_cont : ContinuousOn (fun s : ℝ => derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s)
        (Icc 0 1) := by
      have hf := (hα1.fderivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by simp)).continuousOn
      exact (hf.clm_apply (continuousOn_const (c := (1 : ℝ)))).congr fun s _ => rfl
    let spd : ℝ → ℝ := fun s =>
      Real.sqrt (pullbackMetricCoefficients g Ψ (α s).1
        (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s)
        (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s))
    have hspd_cont : ContinuousOn spd (Icc 0 1) := by
      have h1 : ContinuousOn (fun s => pullbackMetricCoefficients g Ψ (α s).1) (Icc 0 1) :=
        hpb_cont.comp hα1.continuousOn (fun s _ => (α s).2)
      exact ((h1.clm_apply hα1_deriv_cont).clm_apply hα1_deriv_cont).sqrt
    obtain ⟨s_max, hs_max, hmax_ge⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hspd_cont
    set M_α : ℝ := max (spd s_max) 0
    have hM_nonneg : 0 ≤ M_α := le_max_right _ _
    have hspd_le : ∀ s ∈ Icc (0 : ℝ) 1, spd s ≤ M_α := fun s hs =>
      (hmax_ge hs).trans (le_max_left _ _)
    have hα1_C1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 α (Icc 0 1) := hα.of_le (by simp)
    have hfence : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {η : ℝ → ℂ},
        isLiftOn F α univ z₀ 0 t η → η t ∈ closedBall z₀ M_α := by
      intro t ht η hη
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hη.2.1]; exact mem_closedBall_self hM_nonneg
      have hηcd : ContDiffOn ℝ 1 η (Icc 0 t) :=
        hη.contDiffOn hlocU (hα1_C1.mono (Icc_subset_Icc le_rfl ht.2))
      have hderiv_bound : ∀ s ∈ Ioo 0 t, ‖deriv η s‖ ≤ M_α := by
        intro s hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hs0t : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
        have hIoo_nhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hη_at : DifferentiableAt ℝ η s :=
          (hηcd.contDiffAt hIoo_nhds).differentiableAt (by simp)
        have hF_at : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) :=
          (almost_flat_fermi_chart_mdifferentiableAt g curve.smooth
            (by rw [hdom]; trivial)).mdifferentiableAt (by simp)
        have hev_Fη : (fun τ => (F (η τ)).1) =ᶠ[𝓝 s] (fun τ => (α τ).1) := by
          filter_upwards [hIoo_nhds] with τ hτ
          rw [(hη.2.2 τ hτ).2]
        have hderiv_eq : fderiv ℝ (fun τ => (α τ).1) s 1 =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (deriv η s) := by
          have hc1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s
            ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (F (η s)))
            (hF_at.comp s hη_at.mdifferentiableAt)
          have hc2 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s
            hF_at hη_at.mdifferentiableAt
          have hv1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hc1
          have hv2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hc2
          change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (F (η τ)).1) s 1 =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (F (η s))
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (F ∘ η) s 1) at hv1
          rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) (F (η s))
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (F ∘ η) s 1)] at hv1
          have hv2' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (F ∘ η) s 1 =
              mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η s 1) := hv2
          rw [hv2', mfderiv_eq_fderiv, hev_Fη.fderiv_eq] at hv1
          have hη1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η s 1 = deriv η s := by
            rw [mfderiv_eq_fderiv]; rfl
          rw [hη1] at hv1
          exact hv1
        have hdw_eq : derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s =
            fderiv ℝ (fun τ => (α τ).1) s 1 := by
          have hs_mem : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
          rw [derivWithin_of_mem_nhds hs_mem]; rfl
        have hinner_eq : g.inner (F (η s)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (deriv η s))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (deriv η s)) =
            pullbackMetricCoefficients g Ψ (α s).1
              (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s)
              (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s) := by
          rw [pullbackMetricCoefficients_apply, hΨ_mf (α s).1 (α s).2, hΨ_val (α s).1 (α s).2,
            hdw_eq, hderiv_eq]
          exact almost_flat_fermi_chart_inner_congr g (hη.2.2 s hs0t).2 _ _
        have hpb : g.inner (F (η s)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (deriv η s))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (η s) (deriv η s)) =
            (deriv η s).re * (deriv η s).re +
              almostFlatFermiChartLateralSquare g ν (η s) * (deriv η s).im * (deriv η s).im :=
          almost_flat_fermi_chart_pullback g curve (z := η s) (by rw [hdom]; trivial)
            (deriv η s) (deriv η s)
        have hnorm_sq : ‖deriv η s‖ ^ 2 ≤
            pullbackMetricCoefficients g Ψ (α s).1
              (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s)
              (derivWithin (fun τ : ℝ => (α τ).1) (Icc 0 1) s) := by
          rw [← hinner_eq, hpb, Complex.sq_norm, Complex.normSq_apply]
          have hG1 := hG_ge1 (η s)
          nlinarith only [hG1, sq_nonneg (deriv η s).re, sq_nonneg (deriv η s).im]
        have hle_spd : ‖deriv η s‖ ≤ spd s := by
          dsimp [spd]
          rw [← Real.sqrt_sq (norm_nonneg (deriv η s))]
          exact Real.sqrt_le_sqrt hnorm_sq
        exact hle_spd.trans (hspd_le s hs01)
      have hη_dw_cont : ContinuousOn (fun s => derivWithin η (Icc 0 t) s) (Icc 0 t) := by
        have hf := (hηcd.fderivWithin (uniqueDiffOn_Icc ht_pos) (m := 0) (by simp)).continuousOn
        exact (hf.clm_apply (continuousOn_const (c := (1 : ℝ)))).congr fun s _ => rfl
      have hderiv_Ico : ∀ s ∈ Ico 0 t, ‖derivWithin η (Icc 0 t) s‖ ≤ M_α := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · have htend : Tendsto (fun τ => ‖derivWithin η (Icc 0 t) τ‖)
              (𝓝[Ioo 0 t] 0) (𝓝 ‖derivWithin η (Icc 0 t) 0‖) :=
            ((hη_dw_cont 0 ⟨le_rfl, ht_pos.le⟩).norm).tendsto.mono_left
              (nhdsWithin_mono _ Ioo_subset_Icc_self)
          have hne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot ht_pos
          refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
          exact hderiv_bound τ hτ
        · rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_pos hs.2)]
          exact hderiv_bound s ⟨hs_pos, hs.2⟩
      have hderiv_Icc : ∀ s ∈ Icc 0 t,
          HasDerivWithinAt η (derivWithin η (Icc 0 t) s) (Icc 0 t) s := fun s hs =>
        (hηcd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (C := M_α) hderiv_Icc hderiv_Ico
        t (right_mem_Icc.mpr ht_pos.le)
      rw [hη.2.1, sub_zero] at hmvt
      rw [mem_closedBall, dist_eq_norm]
      exact hmvt.trans (by nlinarith only [ht.2, hM_nonneg])
    obtain ⟨η, hη⟩ := isLiftOn.exists_of_compact (F := F) (γ := α) (U := univ) (e₀ := z₀)
      zero_le_one isOpen_univ hlocU hα.continuousOn (mem_univ z₀) hz₀
      (isCompact_closedBall z₀ M_α) (subset_univ _) (fun {t} ht {η} hη => hfence ht hη)
    exact ⟨η, hη.1, hη.2.1, fun t ht => (hη.2.2 t ht).2⟩
  -- Surjectivity of `F`: lift straight segment from `F 0` to any `q : cm1OpenDisk rb`.
  have hsurj : Surjective F := by
    intro q
    let αSmooth : ℝ → cm1OpenDisk rb := fun t =>
      let τ : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
      ⟨(1 - τ) • (F 0).1 + τ • q.1,
        (convex_ball (0 : ℂ) rb) (F 0).2 q.2
          (sub_nonneg.mpr (projIcc (0 : ℝ) 1 zero_le_one t).2.2)
          (projIcc (0 : ℝ) 1 zero_le_one t).2.1 (by ring)⟩
    obtain ⟨Ψ, hΨ_src, hΨ_val, _⟩ := cm1_openDisk_inv_chart_props hrb
    have hα_sm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ αSmooth (Icc 0 1) := by
      let line : ℝ → ℂ := fun t => (1 - t) • (F 0).1 + t • q.1
      have hline_sm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ line (Icc 0 1) :=
        (((contDiff_const.sub contDiff_id).smul contDiff_const).add
          (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
      have hline_ball : MapsTo line (Icc 0 1) (ball (0 : ℂ) rb) := fun t ht =>
        (convex_ball (0 : ℂ) rb) (F 0).2 q.2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hcomp : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (Ψ ∘ line) (Icc 0 1) :=
        (hΨ_src ▸ Ψ.contMDiffOn_toFun).comp hline_sm hline_ball
      exact hcomp.congr fun t ht => by
        change αSmooth t = Ψ (line t)
        rw [hΨ_val (line t) (hline_ball ht)]
        apply Subtype.ext
        change (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) • (F 0).1 +
          (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • q.1 = line t
        rw [projIcc_of_mem zero_le_one ht]
    have hα0 : F 0 = αSmooth 0 := by
      apply Subtype.ext
      change (F 0).1 = (1 - (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ)) • (F 0).1 +
        (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) • q.1
      rw [projIcc_left]; simp
    have hα1 : αSmooth 1 = q := by
      apply Subtype.ext
      change (1 - (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ)) • (F 0).1 +
        (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) • q.1 = q.1
      rw [projIcc_right]; simp
    obtain ⟨η, -, -, hηF⟩ := hlift αSmooth hα_sm 0 hα0
    exact ⟨η 1, (hηF 1 ⟨zero_le_one, le_rfl⟩).trans hα1⟩
  have hcov : IsCoveringMap F :=
    isCoveringMap_of_forall_smooth_path_lift (I := 𝓘(ℝ,ℂ)) hloc.isLocalHomeomorph hsurj hlift
  let cm1DiskContractible : ContractibleSpace (cm1OpenDisk rb) :=
    (convex_ball (0 : ℂ) rb).contractibleSpace ⟨0, mem_ball_self hrb⟩
  let cm1DiskSimplyConnected : SimplyConnectedSpace (cm1OpenDisk rb) := inferInstance
  let cm1DiskLocPath : LocallyPathConnectedSpace (cm1OpenDisk rb) :=
    isOpen_ball.locallyPathConnectedSpace
  have hbij : Function.Bijective F := connected_covering_simply_connected_bijective hcov 0
  exact ⟨hloc.diffeomorphOfBijective hbij, fun _ => rfl, hG_ge1, hG_mono⟩

/-! ### 5. Geodesic-curvature sign at an interior maximum of the Fermi distance coordinate -/

/-- At a point `s*` where `u(s) = (Φ⁻¹(c(s))).re` attains `u(s*) ≥ 0`, `u'(s*) = 0`, `u''(s*) ≤ 0`,
and the curve normal `ν_c(s*)` points in the `-∂_u Φ` direction, the geodesic curvature of `c`
with respect to `ν_c` on any locally isometric smooth immersion `Y` is nonpositive (`k_g(s*) ≤ 0`). -/
theorem cm1_fermi_max_u_curvature_nonpos {rb : ℝ}
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)} (curve : AlmostFlatNormalCurve g ν)
    (hdom : almostFlatFermiChartDomain g ν = univ)
    (Φ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ cm1OpenDisk rb)
    (hΦ_eq : ∀ z : ℂ, Φ z = almostFlatFermiMap g ν z)
    (hG_mono : ∀ z : ℂ, 0 ≤ z.re →
      0 ≤ radialPartial (almostFlatFermiChartLateralSquare g ν) z)
    {Y : cm1OpenDisk rb → Fin 3 → ℝ}
    {U : Set (cm1OpenDisk rb)} (hU_open : IsOpen U)
    (hY_sm : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y U)
    (hY_iso : ∀ x ∈ U, ∀ (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {ν_c : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)}
    {s₀ : ℝ} (hc_sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun s => (ν_c s).proj) s₀)
    (hc_U : (ν_c s₀).proj ∈ U)
    (hu_nonneg : 0 ≤ (Φ.symm (ν_c s₀).proj).re)
    (hu_deriv : deriv (fun s => (Φ.symm (ν_c s).proj).re) s₀ = 0)
    (hu_snd : deriv (deriv (fun s => (Φ.symm (ν_c s).proj).re)) s₀ ≤ 0)
    (hnormal : (ν_c s₀).snd =
      -(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (Φ.symm (ν_c s₀).proj) (1 : ℂ))) :
    almostFlatGeodesicCurvature Y ν_c s₀ ≤ 0 := by
  let c : ℝ → cm1OpenDisk rb := fun s => (ν_c s).proj
  let ζ : ℝ → ℂ := fun s => Φ.symm (c s)
  let u : ℝ → ℝ := fun s => (ζ s).re
  let v : ℝ → ℝ := fun s => (ζ s).im
  let z₀ : ℂ := ζ s₀
  let X : ℂ → Fin 3 → ℝ := Y ∘ Φ
  have hΦ_open : IsOpen (Φ ⁻¹' U) := hU_open.preimage Φ.continuous
  have hz₀_mem : z₀ ∈ Φ ⁻¹' U := by
    change Φ (Φ.symm (c s₀)) ∈ U; simpa only [Diffeomorph.apply_symm_apply] using hc_U
  have hX_sm : ContDiffOn ℝ ∞ X (Φ ⁻¹' U) := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y (Φ z) :=
      hY_sm.contMDiffAt (hU_open.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ z := Φ.contMDiff.contMDiffAt
    exact (h1.comp z h2).contDiffAt.contDiffWithinAt
  have hX_at : ContDiffAt ℝ ∞ X z₀ := hX_sm.contDiffAt (hΦ_open.mem_nhds hz₀_mem)
  have hζ_sm : ContDiffAt ℝ ∞ ζ s₀ := (Φ.symm.contMDiff.contMDiffAt.comp s₀ hc_sm).contDiffAt
  have hu_sm : ContDiffAt ℝ ∞ u s₀ := Complex.reCLM.contDiff.contDiffAt.comp s₀ hζ_sm
  have hv_sm : ContDiffAt ℝ ∞ v s₀ := Complex.imCLM.contDiff.contDiffAt.comp s₀ hζ_sm
  have hΦ_fun : (Φ : ℂ → cm1OpenDisk rb) = almostFlatFermiMap g ν := funext hΦ_eq
  -- Local isometry of `X = Y ∘ Φ` on `Φ ⁻¹' U`.
  have hX_chain : ∀ z ∈ Φ ⁻¹' U, ∀ a : ℂ,
      coordinateToEuclidean (fderiv ℝ X z a) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z a) := by
    intro z hz a
    have hY_at : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ Y) (Φ z) :=
      (coordinateToEuclidean.contDiff.contMDiff.contMDiffAt.comp (Φ z)
        (hY_sm.contMDiffAt (hU_open.mem_nhds hz))).mdifferentiableAt (by simp)
    have hΦ_at : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace))
      z hY_at hΦ_at
    have hv := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L a) hcomp
    have hce : (coordinateToEuclidean ∘ Y) ∘ Φ = coordinateToEuclidean ∘ X := rfl
    rw [hce, mfderiv_eq_fderiv] at hv
    have hf : fderiv ℝ (coordinateToEuclidean ∘ X) z a = coordinateToEuclidean (fderiv ℝ X z a) := by
      have hX_diff := (hX_sm.contDiffAt (hΦ_open.mem_nhds hz)).differentiableAt (by simp)
      have hc := (coordinateToEuclidean.hasFDerivAt.comp z hX_diff.hasFDerivAt).fderiv
      exact congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L a) hc
    exact hf.symm.trans hv
  have hX_dot : ∀ z ∈ Φ ⁻¹' U, ∀ a b : ℂ,
      fderiv ℝ X z a ⬝ᵥ fderiv ℝ X z b =
        a.re * b.re + almostFlatFermiChartLateralSquare g ν z * a.im * b.im := by
    intro z hz a b
    have h1 : fderiv ℝ X z a ⬝ᵥ fderiv ℝ X z b =
        inner ℝ (coordinateToEuclidean (fderiv ℝ X z a))
          (coordinateToEuclidean (fderiv ℝ X z b)) :=
      (almost_flat_fermi_chart_inner_dot _ _).symm
    rw [h1, hX_chain z hz a, hX_chain z hz b]
    have hiso : inner ℝ
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z a))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z b)) =
        g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z a) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z b) :=
      hY_iso (Φ z) hz (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z a) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z b)
    have hpb := almost_flat_fermi_chart_pullback g curve (z := z) (by rw [hdom]; trivial) a b
    rw [pullbackMetricCoefficients_apply, ← hΦ_fun] at hpb
    exact hiso.trans hpb
  -- `G(z) = X_v(z) ⬝ X_v(z)` on `Φ ⁻¹' U`, so `∂_u G(z₀) = 2 (X_v(z₀) ⬝ X_{uv}(z₀))`.
  have hG_slope :
      radialPartial (almostFlatFermiChartLateralSquare g ν) z₀ =
        2 * (fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ 1 I) := by
    have hG_diff : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν) z₀ :=
      ((almost_flat_fermi_chart_lateral_square_smooth g curve.smooth).contDiffAt
        ((almost_flat_fermi_chart_domain_open g curve.smooth).mem_nhds (by rw [hdom]; trivial))).differentiableAt
        (by simp)
    have hlineG := almost_flat_fermi_chart_line hG_diff.hasFDerivAt (1 : ℂ)
    have hlineDot : HasDerivAt (fun t : ℝ =>
        fderiv ℝ X (z₀ + t • (1 : ℂ)) I ⬝ᵥ fderiv ℝ X (z₀ + t • (1 : ℂ)) I)
        (fderiv ℝ (fderiv ℝ X) z₀ 1 I ⬝ᵥ fderiv ℝ X z₀ I +
          fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ 1 I) 0 := by
      have d := coordinate_tangent_line_hasDerivAt (hX_at.of_le (by norm_num)) I 1
      have h := real_vector_dot_hasDerivAt d d
      simpa only [zero_smul, add_zero] using h
    have hev : (fun t : ℝ => almostFlatFermiChartLateralSquare g ν (z₀ + t • (1 : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => fderiv ℝ X (z₀ + t • (1 : ℂ)) I ⬝ᵥ fderiv ℝ X (z₀ + t • (1 : ℂ)) I := by
      filter_upwards [almost_flat_fermi_chart_line_mem hΦ_open hz₀_mem 1] with t ht
      have hd := hX_dot (z₀ + t • (1 : ℂ)) ht I I
      simp only [Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one] at hd
      exact hd.symm
    have heq := hlineG.unique (hlineDot.congr_of_eventuallyEq hev)
    change fderiv ℝ (almostFlatFermiChartLateralSquare g ν) z₀ 1 = _
    rw [heq, dotProduct_comm (fderiv ℝ (fderiv ℝ X) z₀ 1 I)]; ring
  -- Near `s₀`, `(Y ∘ c)'(s) ⬝ X_u(ζ s) = u'(s)`.
  have hYc_eq : ∀ s : ℝ, Y (c s) = X (ζ s) := fun s => by
    change Y (c s) = Y (Φ (Φ.symm (c s)))
    rw [Diffeomorph.apply_symm_apply]
  have hYc_deriv_ev : (fun s => deriv (fun σ => Y (c σ)) s) =ᶠ[𝓝 s₀]
      fun s => deriv u s • fderiv ℝ X (ζ s) 1 + deriv v s • fderiv ℝ X (ζ s) I := by
    have hζ_ev : ∀ᶠ s in 𝓝 s₀, ζ s ∈ Φ ⁻¹' U :=
      hζ_sm.continuousAt.eventually (hΦ_open.mem_nhds hz₀_mem)
    have hζ1 : ContDiffAt ℝ (1 : ℕ∞ω) ζ s₀ := hζ_sm.of_le (by simp)
    have hζ_diff_ev : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ ζ s :=
      (hζ1.eventually (by decide)).mono fun s hs => hs.differentiableAt one_ne_zero
    filter_upwards [hζ_ev, hζ_diff_ev] with s hsU hsζ
    have hXs : DifferentiableAt ℝ X (ζ s) :=
      (hX_sm.contDiffAt (hΦ_open.mem_nhds hsU)).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun σ => Y (c σ)) (fderiv ℝ X (ζ s) (deriv ζ s)) s := by
      have h1 : (fun σ => Y (c σ)) = X ∘ ζ := funext hYc_eq
      rw [h1]
      exact hXs.hasFDerivAt.comp_hasDerivAt s hsζ.hasDerivAt
    rw [hcomp.deriv]
    have hdu : (deriv ζ s).re = deriv u s := by
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hsζ.hasDerivAt).deriv).symm
    have hdv : (deriv ζ s).im = deriv v s := by
      exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hsζ.hasDerivAt).deriv).symm
    have hdec : deriv ζ s = deriv u s • (1 : ℂ) + deriv v s • I := by
      apply Complex.ext <;> simp [hdu, hdv]
    rw [hdec, map_add, map_smul, map_smul]
  have hdot_u_ev : (fun s => deriv (fun σ => Y (c σ)) s ⬝ᵥ fderiv ℝ X (ζ s) 1) =ᶠ[𝓝 s₀]
      fun s => deriv u s := by
    have hζ_ev : ∀ᶠ s in 𝓝 s₀, ζ s ∈ Φ ⁻¹' U :=
      hζ_sm.continuousAt.eventually (hΦ_open.mem_nhds hz₀_mem)
    filter_upwards [hζ_ev, hYc_deriv_ev] with s hsU hdy
    rw [hdy, add_dotProduct, smul_dotProduct, smul_dotProduct]
    have h11 := hX_dot (ζ s) hsU 1 1
    have hI1 := hX_dot (ζ s) hsU I 1
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at h11 hI1
    rw [h11, hI1]; simp
  -- Differentiate both sides at `s₀`.
  have hYc_sm : ContDiffAt ℝ ∞ (fun σ => Y (c σ)) s₀ := by
    have h1 : (fun σ => Y (c σ)) = X ∘ ζ := funext hYc_eq
    rw [h1]; exact hX_at.comp s₀ hζ_sm
  have hdYc_diff : DifferentiableAt ℝ (deriv (fun σ => Y (c σ))) s₀ :=
    ((hYc_sm.fderiv_right (m := 1) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt
      (by simp)
  have hXu_deriv : HasDerivAt (fun s => fderiv ℝ X (ζ s) 1)
      (fderiv ℝ (fderiv ℝ X) z₀ (deriv ζ s₀) 1) s₀ := by
    have h1 : HasFDerivAt (fun w => fderiv ℝ X w 1)
        ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ X) z₀)) z₀ := by
      have hfd := ((hX_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℂ)).hasFDerivAt.comp z₀ hfd
    exact h1.comp_hasDerivAt s₀ (hζ_sm.differentiableAt (by simp)).hasDerivAt
  have hlhs_deriv := real_vector_dot_hasDerivAt hdYc_diff.hasDerivAt hXu_deriv
  have hrhs_deriv : HasDerivAt (deriv u) (deriv (deriv u) s₀) s₀ :=
    (((hu_sm.fderiv_right (m := 1) (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)).hasDerivAt
  have h2nd_eq := hlhs_deriv.unique (hrhs_deriv.congr_of_eventuallyEq hdot_u_ev)
  -- Evaluate the two factors at `s₀` using `deriv u s₀ = 0`.
  have hdu0 : (deriv ζ s₀).re = 0 := by
    have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀
      (hζ_sm.differentiableAt (by simp)).hasDerivAt).deriv).symm
    exact h.trans hu_deriv
  have hdv : (deriv ζ s₀).im = deriv v s₀ :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀
      (hζ_sm.differentiableAt (by simp)).hasDerivAt).deriv).symm
  have hdz₀ : deriv ζ s₀ = deriv v s₀ • I := by
    apply Complex.ext <;> simp [hdu0, hdv]
  have hdYc_at : deriv (fun σ => Y (c σ)) s₀ = deriv v s₀ • fderiv ℝ X z₀ I := by
    have h := hYc_deriv_ev.self_of_nhds
    dsimp only at h
    rw [hu_deriv, zero_smul, zero_add] at h
    exact h
  have hsymm := (hX_at.isSymmSndFDerivAt (by simp)).eq I 1
  have hterm2_eq : deriv (fun σ => Y (c σ)) s₀ ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ (deriv ζ s₀) 1 =
      (deriv v s₀) ^ 2 * (fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ 1 I) := by
    rw [hdYc_at, hdz₀, map_smul, _root_.smul_apply, hsymm,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hmono_nonneg : 0 ≤ fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ 1 I := by
    have hm := hG_mono z₀ hu_nonneg
    rw [hG_slope] at hm
    linarith
  have hterm2_nonneg : 0 ≤ deriv (fun σ => Y (c σ)) s₀ ⬝ᵥ fderiv ℝ (fderiv ℝ X) z₀ (deriv ζ s₀) 1 := by
    rw [hterm2_eq]
    exact mul_nonneg (sq_nonneg _) hmono_nonneg
  have hcurv_le : deriv (deriv (fun σ => Y (c σ))) s₀ ⬝ᵥ fderiv ℝ X z₀ 1 ≤ 0 := by
    linarith only [h2nd_eq, hu_snd, hterm2_nonneg]
  -- Match with `almostFlatGeodesicCurvature Y ν_c s₀`.
  unfold almostFlatGeodesicCurvature
  have hX1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (c s₀)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z₀ (1 : ℂ)) =
      coordinateToEuclidean (fderiv ℝ X z₀ 1) := by
    have h := (hX_chain z₀ hz₀_mem 1).symm
    have hΦz : Φ z₀ = c s₀ := Diffeomorph.apply_symm_apply Φ (c s₀)
    rw [hΦz] at h
    exact h
  let w_u : TangentSpace 𝓘(ℝ,ℂ) (c s₀) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z₀ (1 : ℂ)
  have hnormal' : (ν_c s₀).snd = -w_u := hnormal
  let v_euc : SurfaceEuclideanSpace :=
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (c s₀) w_u
  have hneg_eq : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (c s₀)
      (-w_u) : SurfaceEuclideanSpace) = -v_euc := map_neg _ w_u
  rw [hnormal', hneg_eq, inner_neg_right, neg_neg]
  change inner ℝ (coordinateToEuclidean (deriv (deriv (fun σ => Y (c σ))) s₀)) v_euc ≤ 0
  change inner ℝ (coordinateToEuclidean (deriv (deriv (fun σ => Y (c σ))) s₀))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (c s₀)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z₀ (1 : ℂ))) ≤ 0
  rw [hX1, almost_flat_fermi_chart_inner_dot]
  exact hcurv_le

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_expDomain_eq_univ_of_compact
#print axioms TwoAxisHelicoid.cm1_geodesic_normal_field
#print axioms TwoAxisHelicoid.cm1_geodesic_fermi_initial_slope_zero
#print axioms TwoAxisHelicoid.cm1_geodesic_fermi_density_ge_one_all
#print axioms TwoAxisHelicoid.cm1_complete_fermi_global_diffeomorph
#print axioms TwoAxisHelicoid.cm1_fermi_max_u_curvature_nonpos
