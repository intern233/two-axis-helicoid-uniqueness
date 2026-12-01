import TwoAxisHelicoid.CM1FermiOutwardAgree

/-!
# Zero-Gauss–Bonnet Non-Return of Outward Normal Geodesics on a Conformal `K ≤ 0` Disk

Proves CM I `(II.0.23)` (`cm1_no_normal_geodesic_return_on_disk`) from `CM1FermiOutwardAgree`
and `CM1CompleteFermiPlane` with zero Gauss–Bonnet.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Private modular helpers for `cm1_no_normal_geodesic_return_on_disk` -/

/-- Orthogonal equal-norm complex numbers differ by `±I`. -/
private theorem cm1_nr_complex_ortho_pm_I {T₀ v₀ : ℂ} (hv0 : v₀ ≠ 0)
    (horth : inner ℝ T₀ v₀ = 0) (hnorm : inner ℝ T₀ T₀ = inner ℝ v₀ v₀) :
    T₀ = I * v₀ ∨ T₀ = -(I * v₀) := by
  have hre1 : T₀.re * v₀.re + T₀.im * v₀.im = 0 := by
    change (v₀ * star T₀).re = 0 at horth
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at horth
    linarith
  have hsq1 : T₀.re ^ 2 + T₀.im ^ 2 = v₀.re ^ 2 + v₀.im ^ 2 := by
    change (T₀ * star T₀).re = (v₀ * star v₀).re at hnorm
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hnorm
    linarith
  have hprod : (T₀.re * v₀.im - T₀.im * v₀.re) ^ 2 = (v₀.re ^ 2 + v₀.im ^ 2) ^ 2 := by
    nlinarith only [hre1, hsq1]
  have hv0_pos : 0 < v₀.re ^ 2 + v₀.im ^ 2 := by
    by_contra hle
    exact hv0 (Complex.ext (by simp only [Complex.zero_re]; nlinarith) (by simp only [Complex.zero_im]; nlinarith))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with hpos_eq | hneg_eq
  · right
    apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    · have hA : (v₀.re ^ 2 + v₀.im ^ 2) * (T₀.re - v₀.im) = 0 := by
        linear_combination v₀.re * hre1 + v₀.im * hpos_eq
      linarith only [(mul_eq_zero.mp hA).resolve_left hv0_pos.ne']
    · have hB : (v₀.re ^ 2 + v₀.im ^ 2) * (T₀.im + v₀.re) = 0 := by
        linear_combination v₀.im * hre1 - v₀.re * hpos_eq
      linarith only [(mul_eq_zero.mp hB).resolve_left hv0_pos.ne']
  · left
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    · have hA : (v₀.re ^ 2 + v₀.im ^ 2) * (T₀.re + v₀.im) = 0 := by
        linear_combination v₀.re * hre1 + v₀.im * hneg_eq
      linarith only [(mul_eq_zero.mp hA).resolve_left hv0_pos.ne']
    · have hB : (v₀.re ^ 2 + v₀.im ^ 2) * (T₀.im - v₀.re) = 0 := by
        linear_combination v₀.im * hre1 - v₀.re * hneg_eq
      linarith only [(mul_eq_zero.mp hB).resolve_left hv0_pos.ne']

/-- Two equal-norm complex numbers orthogonal to a nonzero vector differ by `±1`. -/
private theorem cm1_nr_complex_both_ortho_pm {T_m n_m w_u : ℂ} (hTm : T_m ≠ 0)
    (hn_orth : inner ℝ T_m n_m = 0) (hw_orth : inner ℝ T_m w_u = 0)
    (hnorm : inner ℝ n_m n_m = inner ℝ w_u w_u) :
    n_m = w_u ∨ n_m = -w_u := by
  have hTm_pos : 0 < T_m.re ^ 2 + T_m.im ^ 2 := by
    by_contra hle
    exact hTm (Complex.ext (by simp only [Complex.zero_re]; nlinarith) (by simp only [Complex.zero_im]; nlinarith))
  have h1 : T_m.re * n_m.re + T_m.im * n_m.im = 0 := by
    change (n_m * star T_m).re = 0 at hn_orth
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hn_orth; linarith
  have h2 : T_m.re * w_u.re + T_m.im * w_u.im = 0 := by
    change (w_u * star T_m).re = 0 at hw_orth
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hw_orth; linarith
  have h3 : n_m.re ^ 2 + n_m.im ^ 2 = w_u.re ^ 2 + w_u.im ^ 2 := by
    change (n_m * star n_m).re = (w_u * star w_u).re at hnorm
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hnorm; linarith
  have hdet : n_m.re * w_u.im - n_m.im * w_u.re = 0 := by
    have hA : T_m.re * (n_m.re * w_u.im - n_m.im * w_u.re) = 0 := by
      linear_combination w_u.im * h1 - n_m.im * h2
    have hB : T_m.im * (n_m.re * w_u.im - n_m.im * w_u.re) = 0 := by
      linear_combination -w_u.re * h1 + n_m.re * h2
    have hsq : (T_m.re ^ 2 + T_m.im ^ 2) * (n_m.re * w_u.im - n_m.im * w_u.re) = 0 := by
      linear_combination T_m.re * hA + T_m.im * hB
    exact (mul_eq_zero.mp hsq).resolve_left hTm_pos.ne'
  have hsq_eq : (n_m.re - w_u.re) ^ 2 + (n_m.im - w_u.im) ^ 2 = 0 ∨
      (n_m.re + w_u.re) ^ 2 + (n_m.im + w_u.im) ^ 2 = 0 := by
    have hprod : ((n_m.re - w_u.re) ^ 2 + (n_m.im - w_u.im) ^ 2) *
        ((n_m.re + w_u.re) ^ 2 + (n_m.im + w_u.im) ^ 2) = 0 := by
      have hsum : (n_m.re * w_u.re + n_m.im * w_u.im) ^ 2 = (w_u.re ^ 2 + w_u.im ^ 2) ^ 2 := by
        nlinarith only [h3, hdet]
      nlinarith only [h3, hsum]
    exact mul_eq_zero.mp hprod
  rcases hsq_eq with h | h
  · left; exact Complex.ext (by nlinarith) (by nlinarith)
  · right; exact Complex.ext (by simp only [Complex.neg_re]; nlinarith) (by simp only [Complex.neg_im]; nlinarith)

/-- Smooth lift of a curve `γ : ℝ → cm1OpenDisk 1` into `cm1OpenDisk rb` agreeing on `(a, b)` has
matching tangent velocity at every `s ∈ (a, b)`. -/
private theorem cm1_nr_lifted_curve_vel {rb : ℝ} {γ : ℝ → cm1OpenDisk 1} {γ_rb : ℝ → cm1OpenDisk rb}
    {a b s : ℝ} (hs : s ∈ Ioo a b) (hγ_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ)
    (hγ_rb_sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ_rb s)
    (hval : ∀ τ ∈ Ioo a b, (γ_rb τ).1 = (γ τ).1) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_rb s 1 : ℂ) = (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1 : ℂ) := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (γ_rb s))
    (hγ_rb_sm.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (γ s))
    ((hγ_sm s).mdifferentiableAt (by simp))
  have hev : (fun τ => (γ_rb τ).1) =ᶠ[𝓝 s] (fun τ => (γ τ).1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
    exact hval τ hτ
  have hv1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h1
  have hv2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (γ_rb τ).1) s 1 =
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (γ_rb s)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_rb s 1) at hv1
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (γ τ).1) s 1 =
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk 1 → ℂ) (γ s)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1) at hv2
  rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) (γ_rb s)] at hv1
  rw [mfderiv_subtype_val_apply (cm1OpenDisk 1) (γ s)] at hv2
  have hf : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (γ_rb τ).1) s 1 =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => (γ τ).1) s 1 := by
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hev.fderiv_eq
  exact hv1.symm.trans (hf.trans hv2)

/-- Case 2 (`(ν s_max).snd = -∂_u Φ(z_max_F)`) gives `almostFlatGeodesicCurvature Y ν s_max ≤ 0`. -/
private theorem cm1_nr_minus_sign_curv_nonpos
    {ra rb : ℝ} (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    (gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w)
    {Y : cm1OpenDisk 1 → Fin 3 → ℝ}
    (hY_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hY_iso : ∀ (x : cm1OpenDisk 1) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {ν_L : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)} (hcurve_L : AlmostFlatNormalCurve gtilde ν_L)
    (hdom_L : almostFlatFermiChartDomain gtilde ν_L = univ)
    (Φ : Diffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞)
    (hΦ_eq : ∀ z : ℂ, Φ z = almostFlatFermiMap gtilde ν_L z)
    (hG_mono : ∀ z : ℂ, 0 ≤ z.re →
      0 ≤ radialPartial (almostFlatFermiChartLateralSquare gtilde ν_L) z)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1)}
    {γ_rb : ℝ → cm1OpenDisk rb} {a b s_max : ℝ} (hs_max_ab : s_max ∈ Ioo a b)
    (hγ_rb_val : ∀ s ∈ Ioo a b, (γ_rb s).1 = ((ν s).proj : ℂ))
    (hγ_rb_sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ_rb s_max)
    (hγ_ra : ((ν s_max).proj : ℂ) ∈ ball (0 : ℂ) ra)
    (hu_nn : 0 ≤ (Φ.symm (γ_rb s_max)).re)
    (hu_d1 : deriv (fun s => (Φ.symm (γ_rb s)).re) s_max = 0)
    (hu_d2 : deriv (deriv (fun s => (Φ.symm (γ_rb s)).re)) s_max ≤ 0)
    (hminus : ((ν s_max).snd : ℂ) = -(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (Φ.symm (γ_rb s_max)) (1 : ℂ))) :
    almostFlatGeodesicCurvature Y ν s_max ≤ 0 := by
  let Y_rb : cm1OpenDisk rb → Fin 3 → ℝ := fun x => Y ⟨x.1, ball_subset_ball hrb1.le x.2⟩
  let U_ra : Set (cm1OpenDisk rb) := {x : cm1OpenDisk rb | (x : ℂ) ∈ ball (0 : ℂ) ra}
  have hU_open : IsOpen U_ra := isOpen_ball.preimage continuous_subtype_val
  have hι_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun x : cm1OpenDisk rb => (⟨x.1, ball_subset_ball hrb1.le x.2⟩ : cm1OpenDisk 1)) := by
    let ψ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk 1) ℂ ∞ :=
      DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk 1) ⟨(ν s_max).proj⟩
    let Φ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk 1) ∞ := ψ1.symm
    have hsrc1 : Φ1.source = ball (0 : ℂ) 1 :=
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk 1) ⟨(ν s_max).proj⟩
    have hval1 : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), Φ1 w = ⟨w, hw⟩ := fun w hw => by
      have hw' : w ∈ ψ1.target := by change w ∈ Φ1.source; rw [hsrc1]; exact hw
      exact Subtype.ext (ψ1.right_inv hw')
    intro x
    have hfun : (fun y : cm1OpenDisk rb => (⟨y.1, ball_subset_ball hrb1.le y.2⟩ : cm1OpenDisk 1)) =
        fun y => Φ1 y.1 := funext fun y => (hval1 y.1 (ball_subset_ball hrb1.le y.2)).symm
    rw [hfun]
    exact (Φ1.contMDiffOn_toFun.contMDiffAt (Φ1.open_source.mem_nhds
      (by rw [hsrc1]; exact ball_subset_ball hrb1.le x.2))).comp x (contMDiff_subtype_val (n := ∞)).contMDiffAt
  have hY_rb_sm : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y_rb U_ra :=
    (hY_sm.comp hι_sm).contMDiffOn
  have hι_mf : ∀ x : cm1OpenDisk rb, ∀ v : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
        (fun y : cm1OpenDisk rb => (⟨y.1, ball_subset_ball hrb1.le y.2⟩ : cm1OpenDisk 1)) x v = v := by
    intro x v
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) x
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) ⟨x.1, ball_subset_ball hrb1.le x.2⟩)
      ((hι_sm x).mdifferentiableAt (by simp))
    have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h1
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) x v =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk 1 → ℂ) ⟨x.1, ball_subset_ball hrb1.le x.2⟩
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
          (fun y : cm1OpenDisk rb => (⟨y.1, ball_subset_ball hrb1.le y.2⟩ : cm1OpenDisk 1)) x v) at hv
    rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) x v,
      mfderiv_subtype_val_apply (cm1OpenDisk 1) _ _] at hv
    exact hv.symm
  have hY_rb_iso : ∀ x ∈ U_ra, ∀ (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb) x w) =
          gtilde.inner x v w := by
    intro x hx v w
    have hcomp := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace)) x
      ((coordinateToEuclidean.contDiff.contMDiff.comp hY_sm).mdifferentiable (by simp)
        ⟨x.1, ball_subset_ball hrb1.le x.2⟩)
      ((hι_sm x).mdifferentiableAt (by simp))
    have hmv : ∀ u : ℂ,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb) x u =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
            ⟨x.1, ball_subset_ball hrb1.le x.2⟩ u := fun u => by
      have h := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L u) hcomp
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb) x u =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
          ⟨x.1, ball_subset_ball hrb1.le x.2⟩
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
            (fun y : cm1OpenDisk rb => (⟨y.1, ball_subset_ball hrb1.le y.2⟩ : cm1OpenDisk 1)) x u) at h
      rw [hι_mf x u] at h; exact h
    rw [hmv v, hmv w, hY_iso ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w, hagree x hx v w]
  let ν_c : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) := fun s =>
    TotalSpace.mk' ℂ (γ_rb s) (ν s).snd
  have hcurv_le : almostFlatGeodesicCurvature Y_rb ν_c s_max ≤ 0 :=
    cm1_fermi_max_u_curvature_nonpos gtilde hcurve_L hdom_L Φ hΦ_eq hG_mono
      hU_open hY_rb_sm hY_rb_iso hγ_rb_sm
      (by change (γ_rb s_max).1 ∈ ball (0 : ℂ) ra; rw [hγ_rb_val s_max hs_max_ab]; exact hγ_ra)
      hu_nn hu_d1 hu_d2 hminus
  have hcurv_eq : almostFlatGeodesicCurvature Y_rb ν_c s_max =
      almostFlatGeodesicCurvature Y ν s_max := by
    unfold almostFlatGeodesicCurvature
    have hev_Y : (fun σ => Y_rb (ν_c σ).proj) =ᶠ[𝓝 s_max] (fun σ => Y (ν σ).proj) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs_max_ab] with σ hσ
      dsimp [Y_rb, ν_c]
      congr 1; apply Subtype.ext; exact hγ_rb_val σ hσ
    have hd2 : deriv (deriv (fun σ => Y_rb (ν_c σ).proj)) s_max =
        deriv (deriv (fun σ => Y (ν σ).proj)) s_max := hev_Y.deriv.deriv_eq
    have hmf_eq : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb)
        (γ_rb s_max) (ν s_max).snd =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
          (ν s_max).proj (ν s_max).snd := by
      have hcomp := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace))
        (γ_rb s_max)
        ((coordinateToEuclidean.contDiff.contMDiff.comp hY_sm).mdifferentiable (by simp)
          ⟨(γ_rb s_max).1, ball_subset_ball hrb1.le (γ_rb s_max).2⟩)
        ((hι_sm (γ_rb s_max)).mdifferentiableAt (by simp))
      have h := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L (ν s_max).snd) hcomp
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb)
          (γ_rb s_max) (ν s_max).snd =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
          ⟨(γ_rb s_max).1, ball_subset_ball hrb1.le (γ_rb s_max).2⟩
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
            (fun y : cm1OpenDisk rb => (⟨y.1, ball_subset_ball hrb1.le y.2⟩ : cm1OpenDisk 1))
            (γ_rb s_max) (ν s_max).snd) at h
      rw [hι_mf (γ_rb s_max) (ν s_max).snd] at h
      have hpt : (⟨(γ_rb s_max).1, ball_subset_ball hrb1.le (γ_rb s_max).2⟩ : cm1OpenDisk 1) =
          (ν s_max).proj := Subtype.ext (hγ_rb_val s_max hs_max_ab)
      rw [hpt] at h; exact h
    rw [hd2]
    change -inner ℝ (coordinateToEuclidean (deriv (deriv fun σ => Y (ν σ).proj) s_max))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_rb)
          (γ_rb s_max) (ν s_max).snd) = _
    rw [hmf_eq]
  linarith only [hcurv_le, hcurv_eq]

/-! ### 4. Zero-Gauss–Bonnet non-return of outward normal geodesics on a conformal `K ≤ 0` disk -/

/-- **CM I `(II.0.23)` — Zero-Gauss–Bonnet outward normal geodesic non-return**:
On a conformal `K ≤ 0` disk `(cm1OpenDisk 1, g, Y)` with a smooth curve `γ` (`AlmostFlatNormalCurve`)
having strictly positive geodesic curvature `k_g > 0` on `(a, b)` and lying on the boundary `C_big`
of a Jordan domain `W = param_disk_minp_inside C_big` whose `-ν` side lies in `outside C_big`, no
outward normal geodesic `σ(t) = expMap g (γ s₀) (t • ν(s₀))` entering `W` on `(0, t₁)` can return
to `γ(s₁)` (`s₁ ∈ (a, b)`). -/
theorem cm1_no_normal_geodesic_return_on_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    {lam : ℂ → ℝ} (hlam_sm : ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1))
    (hlam_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < lam z)
    (hconf : ∀ (x : cm1OpenDisk 1) (v w : ℂ),
      g.inner x v w = (lam x.1) ^ 2 * inner ℝ v w)
    (hnonpos : ∀ (x : cm1OpenDisk 1) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {Y : cm1OpenDisk 1 → Fin 3 → ℝ}
    (hY_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hY_iso : ∀ (x : cm1OpenDisk 1) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1)} (curve : AlmostFlatNormalCurve g ν)
    {a b : ℝ} (hab : a < b)
    (hγ_inj : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
    (hcurv_pos : ∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature Y ν s)
    {C_big : Set ℂ} (hC_big : param_disk_minp_jordan C_big)
    (hγ_sub_Cbig : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆ C_big)
    (hneg_outside : ∀ s ∈ Ioo a b, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (-δ) 0,
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj ∧
      (Exponential.expMap g (ν s).proj (t • (ν s).snd)).1 ∈ param_disk_minp_outside C_big)
    {s₀ s₁ t₁ : ℝ} (hs₀ : s₀ ∈ Ioo a b) (hs₁ : s₁ ∈ Ioo a b) (ht₁ : 0 < t₁)
    (hσ_dom : ∀ t ∈ Icc 0 t₁, t • (ν s₀).snd ∈ Exponential.expDomain g (ν s₀).proj)
    (hσ_inW : ∀ t ∈ Ioo 0 t₁,
      (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 ∈ param_disk_minp_inside C_big)
    (hσ_end : Exponential.expMap g (ν s₀).proj (t₁ • (ν s₀).snd) = (ν s₁).proj) :
    False := by
  classical
  let γ : ℝ → cm1OpenDisk 1 := fun s => (ν s).proj
  let σ : ℝ → cm1OpenDisk 1 := fun t => Exponential.expMap g (γ s₀) (t • (ν s₀).snd)
  have hγ_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))).comp curve.smooth
  have hγ_cont : Continuous (fun s : ℝ => (γ s).1) :=
    continuous_subtype_val.comp hγ_sm.continuous
  have hσ_cont : ContinuousOn (fun t : ℝ => (σ t).1) (Icc 0 t₁) := by
    intro t ht
    have hsm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ σ t := by
      have hz : polarParameterCLM (t, s₀) ∈ almostFlatFermiChartDomain g ν := by
        rw [almost_flat_fermi_chart_mem_domain_iff]; exact hσ_dom t ht
      simpa only [almost_flat_fermi_chart_ray_eq] using
        almost_flat_fermi_chart_ray_smooth g curve.smooth hz
    exact (continuous_subtype_val.continuousAt.comp hsm.continuousAt).continuousWithinAt
  have hσ0_val : (σ 0).1 = (γ s₀).1 := by
    have hz : (0 : ℝ) • (ν s₀).snd = (0 : TangentSpace 𝓘(ℝ,ℂ) (ν s₀).proj) := zero_smul ℝ _
    change (Exponential.expMap g (γ s₀) ((0 : ℝ) • (ν s₀).snd)).1 = (γ s₀).1
    rw [hz, Exponential.expMap_zero]
  have hσt1_val : (σ t₁).1 = (γ s₁).1 := congrArg Subtype.val hσ_end
  -- 1. Choose `0 < ra < rb < 1` with `γ([a, b]) ∪ σ([0, t₁]) ⊆ ball 0 ra`.
  let K : Set ℂ := ((fun s => (γ s).1) '' Icc a b) ∪ ((fun t => (σ t).1) '' Icc 0 t₁)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image hγ_cont).union (isCompact_Icc.image_of_continuousOn hσ_cont)
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := by
    rintro z (⟨s, -, rfl⟩ | ⟨t, -, rfl⟩)
    · exact (γ s).2
    · exact (σ t).2
  have hK_ne : K.Nonempty := ⟨(γ a).1, Or.inl ⟨a, left_mem_Icc.mpr hab.le, rfl⟩⟩
  obtain ⟨z_max, hz_max, hmax_norm⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  have hrmax_lt : ‖z_max‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz_max)
  set ra : ℝ := (max ‖z_max‖ 0 + 1) / 2
  set rb : ℝ := (ra + 1) / 2
  have hra_pos : 0 < ra := by dsimp [ra]; linarith [le_max_right ‖z_max‖ 0]
  have hra_lt1 : ra < 1 := by dsimp [ra]; linarith [max_lt hrmax_lt zero_lt_one]
  have hrab : ra < rb := by dsimp [rb]; linarith
  have hrb1 : rb < 1 := by dsimp [rb]; linarith
  have hrb_pos : 0 < rb := hra_pos.trans hrab
  have hK_ra : K ⊆ ball (0 : ℂ) ra := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hle : ‖z‖ ≤ ‖z_max‖ := hmax_norm hz
    have hlt : ‖z_max‖ < ra := by dsimp [ra]; linarith [le_max_left ‖z_max‖ 0, max_lt hrmax_lt zero_lt_one]
    exact lt_of_le_of_lt hle hlt
  have hγ_ra : ∀ s ∈ Icc a b, (γ s).1 ∈ ball (0 : ℂ) ra := fun s hs => hK_ra (Or.inl ⟨s, hs, rfl⟩)
  have hσ_ra : ∀ t ∈ Icc 0 t₁, (σ t).1 ∈ ball (0 : ℂ) ra := fun t ht => hK_ra (Or.inr ⟨t, ht, rfl⟩)
  -- 2. Complete `(g, ball 0 1)` to `(gtilde, cm1OpenDisk rb)` agreeing with `g` on `ball 0 ra`.
  obtain ⟨gtilde, hagree, hgt_nonpos, hgt_compact, hgt_inj⟩ :=
    cm1_conformal_disk_complete_nonpositive g hlam_sm hlam_pos hconf hnonpos hra_pos hrab hrb1
  have _ : LocallyCompactSpace (cm1OpenDisk rb) := isOpen_ball.locallyCompactSpace
  let cm1NRDiskSigma : SigmaCompactSpace (cm1OpenDisk rb) := inferInstance
  have hgt_full : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain gtilde x :=
    cm1_expDomain_eq_univ_of_compact gtilde hgt_compact
  let p₀ : cm1OpenDisk rb := ⟨(γ s₀).1, ball_subset_ball hrab.le (hγ_ra s₀ (Ioo_subset_Icc_self hs₀))⟩
  let v₀ : ℂ := (ν s₀).snd
  -- 3. `σ` agrees with the `gtilde`-geodesic `t ↦ expMap gtilde p₀ (t • v₀)` on `[0, t₁]`.
  have hσ_eq_gt : ∀ t ∈ Icc 0 t₁, (σ t).1 = (Exponential.expMap gtilde p₀ (t • v₀)).1 :=
    cm1_expMap_eq_of_agree_on_openDisk hra_pos hrab hrb1 g gtilde hagree ht₁.le
      (hσ_dom t₁ (right_mem_Icc.mpr ht₁.le)) hσ_ra
  have hv₀_gt_unit : gtilde.inner p₀ v₀ v₀ = 1 := by
    rw [hagree p₀ (hγ_ra s₀ (Ioo_subset_Icc_self hs₀)) v₀ v₀]
    exact curve.unit s₀
  have hσ_inj : InjOn (fun t => (σ t).1) (Icc 0 t₁) := by
    intro t ht t' ht' heq
    let e := normalFrame gtilde p₀
    let w₀ : ℂ := e.symm v₀
    have hew₀ : (e w₀ : ℂ) = v₀ := e.apply_symm_apply v₀
    have hw₀_norm : ‖w₀‖ = 1 := by
      have h1 := normalFrame_sqrt gtilde p₀ w₀
      change Real.sqrt (gtilde.inner p₀ (e w₀) (e w₀)) = ‖w₀‖ at h1
      rw [hew₀, hv₀_gt_unit, Real.sqrt_one] at h1
      exact h1.symm
    have hfe : framedExpMap gtilde p₀ (t • w₀) = framedExpMap gtilde p₀ (t' • w₀) := by
      apply Subtype.ext
      have h1 : (framedExpMap gtilde p₀ (t • w₀)).1 = (σ t).1 := by
        rw [framedExpMap_apply, map_smul]
        change (Exponential.expMap gtilde p₀ (t • (e w₀ : ℂ))).1 = (σ t).1
        rw [hew₀]; exact (hσ_eq_gt t ht).symm
      have h2 : (framedExpMap gtilde p₀ (t' • w₀)).1 = (σ t').1 := by
        rw [framedExpMap_apply, map_smul]
        change (Exponential.expMap gtilde p₀ (t' • (e w₀ : ℂ))).1 = (σ t').1
        rw [hew₀]; exact (hσ_eq_gt t' ht').symm
      rw [h1, h2]; exact heq
    have hmem1 : t • w₀ ∈ ball (0 : ℂ) (t₁ + 1) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hw₀_norm, mul_one]
      linarith [ht.2]
    have hmem2 : t' • w₀ ∈ ball (0 : ℂ) (t₁ + 1) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1, hw₀_norm, mul_one]
      linarith [ht'.2]
    have hsm : t • w₀ = t' • w₀ := hgt_inj p₀ (t₁ + 1) (by linarith) hmem1 hmem2 hfe
    have hw₀_ne : w₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hw₀_norm; linarith
    exact smul_left_injective ℝ hw₀_ne hsm
  have hs₀_ne_s₁ : s₀ ≠ s₁ := by
    intro hEq
    have h01 : (σ 0).1 = (σ t₁).1 := by rw [hσ0_val, hσt1_val, hEq]
    have h0eq := hσ_inj (left_mem_Icc.mpr ht₁.le) (right_mem_Icc.mpr ht₁.le) h01
    linarith
  -- 4. Build the global Fermi diffeomorphism `Φ : ℂ ≃ₘ cm1OpenDisk rb` along `L(v) = expMap gtilde p₀ (v • v₀)`.
  set s_lo : ℝ := min s₀ s₁ with hs_lo_eq
  set s_hi : ℝ := max s₀ s₁ with hs_hi_eq
  have hs_lo_lt : s_lo < s_hi := by
    rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
    · simp only [s_lo, s_hi, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [s_lo, s_hi, min_eq_right h.le, max_eq_left h.le]; exact h
  have hs_sub : Icc s_lo s_hi ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le (lt_min hs₀.1 hs₁.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hs₀.2 hs₁.2)⟩
  have hI_orth : gtilde.inner p₀ v₀ (I * v₀) = 0 := by
    rw [hagree p₀ (hγ_ra s₀ (Ioo_subset_Icc_self hs₀)), hconf]
    have hin : inner ℝ v₀ (I * v₀) = 0 := by
      change ((I * v₀) * star v₀).re = 0
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hin, mul_zero]
  have hI_unit : gtilde.inner p₀ (I * v₀) (I * v₀) = 1 := by
    have h1 : gtilde.inner p₀ (I * v₀) (I * v₀) = gtilde.inner p₀ v₀ v₀ := by
      rw [hagree p₀ (hγ_ra s₀ (Ioo_subset_Icc_self hs₀)), hconf,
        hagree p₀ (hγ_ra s₀ (Ioo_subset_Icc_self hs₀)), hconf]
      have hin : inner ℝ (I * v₀) (I * v₀) = inner ℝ v₀ v₀ := by
        change ((I * v₀) * star (I * v₀)).re = (v₀ * star v₀).re
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      rw [hin]
    exact h1.trans hv₀_gt_unit
  have hvel_pm : (almostFlatCurveVelocity ν s₀ : ℂ) = I * v₀ ∨
      (almostFlatCurveVelocity ν s₀ : ℂ) = -(I * v₀) := by
    let T₀ : ℂ := almostFlatCurveVelocity ν s₀
    have hpos : 0 < (lam (γ s₀).1) ^ 2 := sq_pos_of_pos (hlam_pos _ (γ s₀).2)
    have hv0_ne : v₀ ≠ 0 := by
      intro h0
      have hu : g.inner (γ s₀) v₀ v₀ = 1 := curve.unit s₀
      rw [hconf, h0, inner_zero_right, mul_zero] at hu; linarith
    refine cm1_nr_complex_ortho_pm_I hv0_ne ?_ ?_
    · have h : (lam (γ s₀).1) ^ 2 * inner ℝ T₀ v₀ = 0 :=
        (hconf (γ s₀) T₀ v₀).symm.trans (curve.normal s₀)
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
    · have h1 : (lam (γ s₀).1) ^ 2 * inner ℝ T₀ T₀ = 1 :=
        (hconf (γ s₀) T₀ T₀).symm.trans (curve.speed s₀)
      have h2 : (lam (γ s₀).1) ^ 2 * inner ℝ v₀ v₀ = 1 :=
        (hconf (γ s₀) v₀ v₀).symm.trans (curve.unit s₀)
      exact mul_left_cancel₀ hpos.ne' (h1.trans h2.symm)
  let σ_γ : ℝ := if (almostFlatCurveVelocity ν s₀ : ℂ) = I * v₀ then 1 else -1
  have hvel_eq_σ : (almostFlatCurveVelocity ν s₀ : ℂ) = σ_γ • (I * v₀) := by
    dsimp [σ_γ]
    split_ifs with h
    · simp only [Complex.ofReal_one, one_mul]; exact h
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]; exact hvel_pm.resolve_left h
  let σ_sign : ℝ := if s₀ < s₁ then σ_γ else -σ_γ
  have hσ_sq : σ_sign ^ 2 = 1 := by
    dsimp [σ_sign, σ_γ]; split_ifs <;> norm_num
  obtain ⟨ν_L, hcurve_L, hνL_proj, hνL_geo, _, _, hνL_snd0⟩ :=
    cm1_geodesic_normal_field hrb_pos gtilde hgt_full p₀ v₀ hv₀_gt_unit hσ_sq
  have hνL_snd0_eq : ((ν_L 0).snd : ℂ) = σ_sign • (I * v₀) := by
    have h := hνL_snd0 hI_orth
    rw [hI_unit, Real.sqrt_one, div_one] at h
    exact h
  obtain ⟨Φ, hΦ_eq, _, hG_mono⟩ :=
    cm1_complete_fermi_global_diffeomorph hrb_pos gtilde hgt_nonpos hgt_compact hcurve_L hνL_geo
  have hdom_L : almostFlatFermiChartDomain gtilde ν_L = univ := by
    ext z; simp [almostFlatFermiChartDomain, hgt_full]
  let γ_rb : ℝ → cm1OpenDisk rb := fun s =>
    if h : (γ s).1 ∈ ball (0 : ℂ) rb then ⟨(γ s).1, h⟩ else p₀
  have hγ_rb_val : ∀ s ∈ Icc a b, (γ_rb s).1 = (γ s).1 := fun s hs => by
    have hmem : (γ s).1 ∈ ball (0 : ℂ) rb := ball_subset_ball hrab.le (hγ_ra s hs)
    simp only [γ_rb, hmem, dite_true]
  have hγ_rb_sm : ∀ s ∈ Ioo a b, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ_rb s := by
    intro s hs
    let ψ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk rb) ℂ ∞ :=
      DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk rb) ⟨p₀⟩
    let Φ_open : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞ := ψ.symm
    have hsrc : Φ_open.source = ball (0 : ℂ) rb :=
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk rb) ⟨p₀⟩
    have hval : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) rb), Φ_open w = ⟨w, hw⟩ := fun w hw => by
      have hw' : w ∈ ψ.target := by change w ∈ Φ_open.source; rw [hsrc]; exact hw
      exact Subtype.ext (ψ.right_inv hw')
    have hev : γ_rb =ᶠ[𝓝 s] fun τ => Φ_open (γ τ).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hmem : (γ τ).1 ∈ ball (0 : ℂ) rb := ball_subset_ball hrab.le (hγ_ra τ (Ioo_subset_Icc_self hτ))
      simp only [γ_rb, hmem, dite_true, hval (γ τ).1 hmem]
    have h1 : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun τ => (γ τ).1) s :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.comp s (hγ_sm s)
    have h2 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ_open (γ s).1 :=
      Φ_open.contMDiffOn_toFun.contMDiffAt (Φ_open.open_source.mem_nhds
        (by rw [hsrc]; exact ball_subset_ball hrab.le (hγ_ra s (Ioo_subset_Icc_self hs))))
    exact (h2.comp s h1).congr_of_eventuallyEq hev
  let ζ : ℝ → ℂ := fun s => Φ.symm (γ_rb s)
  let u : ℝ → ℝ := fun s => (ζ s).re
  have hζ_sm : ∀ s ∈ Ioo a b, ContDiffAt ℝ ∞ ζ s := fun s hs =>
    (Φ.symm.contMDiff.contMDiffAt.comp s (hγ_rb_sm s hs)).contDiffAt
  have hu_cont : ContinuousOn u (Icc s_lo s_hi) := fun s hs =>
    (Complex.continuous_re.continuousAt.comp (hζ_sm s (hs_sub hs)).continuousAt).continuousWithinAt
  have hΦ_line : ∀ t : ℝ, Φ (polarParameterCLM (0, t)) = Exponential.expMap gtilde p₀ (t • v₀) := by
    intro t
    rw [hΦ_eq, almost_flat_fermi_chart_base, hνL_proj t]
  have hζ_s₀ : ζ s₀ = 0 := by
    apply Φ.injective
    change Φ (Φ.symm (γ_rb s₀)) = Φ 0
    rw [Diffeomorph.apply_symm_apply]
    have h0 : (0 : ℂ) = polarParameterCLM (0, 0) := by simp [polarParameterCLM_apply]
    have hz : (0 : ℝ) • (v₀ : TangentSpace 𝓘(ℝ,ℂ) p₀) = (0 : TangentSpace 𝓘(ℝ,ℂ) p₀) := zero_smul ℝ _
    rw [h0, hΦ_line 0]
    change γ_rb s₀ = Exponential.expMap gtilde p₀ ((0 : ℝ) • (v₀ : TangentSpace 𝓘(ℝ,ℂ) p₀))
    rw [hz, Exponential.expMap_zero]
    apply Subtype.ext; exact hγ_rb_val s₀ (Ioo_subset_Icc_self hs₀)
  have hζ_s₁ : ζ s₁ = polarParameterCLM (0, t₁) := by
    apply Φ.injective
    change Φ (Φ.symm (γ_rb s₁)) = Φ (polarParameterCLM (0, t₁))
    rw [Diffeomorph.apply_symm_apply, hΦ_line t₁]
    apply Subtype.ext
    rw [hγ_rb_val s₁ (Ioo_subset_Icc_self hs₁), ← hσt1_val]
    exact hσ_eq_gt t₁ (right_mem_Icc.mpr ht₁.le)
  have hu_lo : u s_lo = 0 := by
    rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
    · have : s_lo = s₀ := min_eq_left h.le
      dsimp [u]; rw [this, hζ_s₀, Complex.zero_re]
    · have : s_lo = s₁ := min_eq_right h.le
      dsimp [u]; rw [this, hζ_s₁, polarParameterCLM_re]
  have hu_hi : u s_hi = 0 := by
    rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
    · have : s_hi = s₁ := max_eq_right h.le
      dsimp [u]; rw [this, hζ_s₁, polarParameterCLM_re]
    · have : s_hi = s₀ := max_eq_left h.le
      dsimp [u]; rw [this, hζ_s₀, Complex.zero_re]
  have hderiv_u_s₀ : deriv u s₀ = if s₀ < s₁ then 1 else -1 := by
    have hmf_Φ1 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (1 : ℂ) : ℂ) = σ_sign • (I * v₀) := by
      have hfun : (Φ : ℂ → cm1OpenDisk rb) = almostFlatFermiMap gtilde ν_L := funext hΦ_eq
      rw [hfun]
      have h0 : (0 : ℂ) = polarParameterCLM (0, 0) := by simp [polarParameterCLM_apply]
      rw [h0]
      exact (almost_flat_fermi_chart_radial_base gtilde hcurve_L.smooth 0).trans hνL_snd0_eq
    have hvel_γrb : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_rb s₀ (1 : ℝ) : ℂ) = σ_γ • (I * v₀) :=
      (cm1_nr_lifted_curve_vel hs₀ hγ_sm (hγ_rb_sm s₀ hs₀)
        (fun τ hτ => hγ_rb_val τ (Ioo_subset_Icc_self hτ))).trans hvel_eq_σ
    have hcomp_eq : (fun τ => Φ (ζ τ)) = γ_rb := funext fun τ => Diffeomorph.apply_symm_apply Φ (γ_rb τ)
    have hchain := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s₀
      (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((hζ_sm s₀ hs₀).differentiableAt (by simp)).mdifferentiableAt
    have hch1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hchain
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => Φ (ζ τ)) s₀ 1 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (ζ s₀) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ζ s₀ 1) at hch1
    have hmf_ζ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ζ s₀ 1 = deriv ζ s₀ := by rw [mfderiv_eq_fderiv]; rfl
    rw [hmf_ζ] at hch1
    have hch_lhs : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => Φ (ζ τ)) s₀ 1 : ℂ) = σ_γ • (I * v₀) :=
      (congrArg (fun f => (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) f s₀ 1 : ℂ)) hcomp_eq).trans hvel_γrb
    have hch2 : σ_γ • (I * v₀) = (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (deriv ζ s₀) : ℂ) := by
      have h1 := hch_lhs.symm.trans hch1
      rw [hζ_s₀] at h1
      exact h1
    let ε_dir : ℝ := if s₀ < s₁ then 1 else -1
    let w₀_Φ : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (1 : ℂ)
    have hdir_eq : σ_γ • (I * v₀) = ε_dir • w₀_Φ := by
      have hw : w₀_Φ = σ_sign • (I * v₀) := hmf_Φ1
      have hreal : σ_γ = ε_dir * σ_sign := by dsimp [ε_dir, σ_sign]; split_ifs <;> ring
      rw [hw, smul_smul, hreal]
    have hmf_inj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0) :=
      (Φ.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv (by simp) |>.injective
    have hdζ : deriv ζ s₀ = ε_dir • (1 : ℂ) := by
      apply hmf_inj
      have hsm : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (ε_dir • (1 : ℂ)) : ℂ) = ε_dir • w₀_Φ :=
        map_smul (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0) ε_dir (1 : ℂ)
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (deriv ζ s₀) : ℂ) =
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ 0 (ε_dir • (1 : ℂ)) : ℂ)
      rw [hsm, ← hdir_eq, hch2]
    have hdu : deriv u s₀ = (deriv ζ s₀).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀
        ((hζ_sm s₀ hs₀).differentiableAt (by simp)).hasDerivAt).deriv
    rw [hdu, hdζ]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_re]
    rfl
  -- 5. Find interior maximum `s_max ∈ (s_lo, s_hi)` with `u s_max > 0`, `u' = 0`, `u'' ≤ 0`.
  have hexists_pos : ∃ s_pos ∈ Ioo s_lo s_hi, 0 < u s_pos := by
    have hu_diff : HasDerivAt u (deriv u s₀) s₀ :=
      (Complex.reCLM.contDiff.contDiffAt.comp s₀ (hζ_sm s₀ hs₀)).differentiableAt (by simp) |>.hasDerivAt
    rcases lt_or_gt_of_ne hs₀_ne_s₁ with hlt | hgt
    · have hd1 : deriv u s₀ = 1 := by rw [hderiv_u_s₀]; simp [hlt]
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (hd1 ▸ hu_diff)).mono_left
        (nhdsWithin_mono s₀ (fun _ hx => ne_of_gt hx))
      have hev : ∀ᶠ s in 𝓝[>] s₀, 0 < slope u s₀ s ∧ s ∈ Ioo s₀ s₁ := by
        filter_upwards [hlim.eventually (Ioi_mem_nhds zero_lt_one), Ioo_mem_nhdsGT hlt] with s h1 h2
        exact ⟨h1, h2⟩
      obtain ⟨s_pos, hslope, hs_mem⟩ := hev.exists
      have hsub : 0 < s_pos - s₀ := sub_pos.mpr hs_mem.1
      rw [slope_def_field, show u s₀ = 0 by dsimp [u]; rw [hζ_s₀, Complex.zero_re], sub_zero,
        div_pos_iff_of_pos_right hsub] at hslope
      refine ⟨s_pos, ?_, hslope⟩
      simp only [s_lo, s_hi, min_eq_left hlt.le, max_eq_right hlt.le]; exact hs_mem
    · have hd1 : deriv u s₀ = -1 := by rw [hderiv_u_s₀]; simp [not_lt.mpr hgt.le]
      have hlim := (hasDerivAt_iff_tendsto_slope.mp (hd1 ▸ hu_diff)).mono_left
        (nhdsWithin_mono s₀ (fun _ hx => ne_of_lt hx))
      have hev : ∀ᶠ s in 𝓝[<] s₀, slope u s₀ s < 0 ∧ s ∈ Ioo s₁ s₀ := by
        filter_upwards [hlim.eventually (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
          Ioo_mem_nhdsLT hgt] with s h1 h2
        exact ⟨h1, h2⟩
      obtain ⟨s_pos, hslope, hs_mem⟩ := hev.exists
      have hsub : s_pos - s₀ < 0 := sub_neg.mpr hs_mem.2
      rw [slope_def_field, show u s₀ = 0 by dsimp [u]; rw [hζ_s₀, Complex.zero_re], sub_zero,
        div_neg_iff] at hslope
      have hu_pos : 0 < u s_pos := by rcases hslope with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [h1, h2, hsub]
      refine ⟨s_pos, ?_, hu_pos⟩
      simp only [s_lo, s_hi, min_eq_right hgt.le, max_eq_left hgt.le]; exact hs_mem
  obtain ⟨s_pos, hs_pos_mem, hu_pos⟩ := hexists_pos
  obtain ⟨s_max, hs_max_Icc, hmax_u⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s_pos, Ioo_subset_Icc_self hs_pos_mem⟩ hu_cont
  have hu_max_pos : 0 < u s_max := lt_of_lt_of_le hu_pos (hmax_u (Ioo_subset_Icc_self hs_pos_mem))
  have hs_max_Ioo : s_max ∈ Ioo s_lo s_hi := by
    refine ⟨lt_of_le_of_ne hs_max_Icc.1 ?_, lt_of_le_of_ne hs_max_Icc.2 ?_⟩
    · intro h; rw [← h, hu_lo] at hu_max_pos; linarith only [hu_max_pos]
    · intro h; rw [h, hu_hi] at hu_max_pos; linarith only [hu_max_pos]
  have hs_max_ab : s_max ∈ Ioo a b := hs_sub hs_max_Icc
  have hlocal_max : IsLocalMax u s_max := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_max_Ioo] with s hs
    exact hmax_u (Ioo_subset_Icc_self hs)
  have hu_C2 : ContDiffAt ℝ 2 u s_max :=
    (Complex.reCLM.contDiff.contDiffAt.comp s_max (hζ_sm s_max hs_max_ab)).of_le (by simp)
  obtain ⟨hu_deriv0, hu_snd_le0⟩ := cm1_second_deriv_nonpos_of_isLocalMax hu_C2 hlocal_max
  -- 6. Build the Jordan curve `C = γ([s_lo, s_hi]) ∪ σ([0, t₁])`, `outside C_big ⊆ outside C`, and ray in `outside C`.
  let A_γ : Set ℂ := (fun s => (γ s).1) '' Icc s_lo s_hi
  let A_σ : Set ℂ := (fun t => (σ t).1) '' Icc 0 t₁
  let C : Set ℂ := A_γ ∪ A_σ
  have hAγ_arc : param_disk_sep_arc A_γ (γ s_lo).1 (γ s_hi).1 := by
    let f_γ : ℝ → ℂ := fun τ => (γ (s_lo + τ * (s_hi - s_lo))).1
    have hmap : MapsTo (fun τ : ℝ => s_lo + τ * (s_hi - s_lo)) unitInterval (Icc s_lo s_hi) := by
      intro τ hτ
      exact ⟨by nlinarith only [hτ.1, hs_lo_lt], by nlinarith only [hτ.2, hs_lo_lt]⟩
    refine ⟨f_γ, (hγ_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn,
      ?_, ?_, by simp [f_γ], by simp [f_γ]⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 := hγ_inj (Ioo_subset_Icc_self (hs_sub (hmap hτ₁)))
        (Ioo_subset_Icc_self (hs_sub (hmap hτ₂))) heq
      have hsub_pos : 0 < s_hi - s_lo := sub_pos.mpr hs_lo_lt
      nlinarith only [h1, hsub_pos]
    · ext z; constructor
      · rintro ⟨τ, hτ, rfl⟩; exact ⟨s_lo + τ * (s_hi - s_lo), hmap hτ, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨(s - s_lo) / (s_hi - s_lo),
          ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hs_lo_lt).le,
           (div_le_one (sub_pos.mpr hs_lo_lt)).mpr (sub_le_sub_right hs.2 s_lo)⟩, ?_⟩
        dsimp [f_γ]; rw [div_mul_cancel₀ _ (sub_pos.mpr hs_lo_lt).ne', add_sub_cancel]
  have hAσ_arc_raw : param_disk_sep_arc A_σ (γ s₀).1 (γ s₁).1 := by
    let f_σ : ℝ → ℂ := fun τ => (σ (τ * t₁)).1
    have hmap : MapsTo (fun τ : ℝ => τ * t₁) unitInterval (Icc 0 t₁) := fun τ hτ =>
      ⟨mul_nonneg hτ.1 ht₁.le, by nlinarith only [hτ.2, ht₁]⟩
    refine ⟨f_σ, hσ_cont.comp (continuous_id.mul continuous_const).continuousOn hmap, ?_, ?_, ?_, ?_⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      exact mul_right_cancel₀ ht₁.ne' (hσ_inj (hmap hτ₁) (hmap hτ₂) heq)
    · ext z; constructor
      · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ * t₁, hmap hτ, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t / t₁, ⟨div_nonneg ht.1 ht₁.le, (div_le_one ht₁).mpr ht.2⟩, ?_⟩
        dsimp [f_σ]; rw [div_mul_cancel₀ _ ht₁.ne']
    · dsimp [f_σ]; rw [zero_mul]; exact hσ0_val
    · dsimp [f_σ]; rw [one_mul]; exact hσt1_val
  have hAσ_arc : param_disk_sep_arc A_σ (γ s_hi).1 (γ s_lo).1 := by
    rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
    · have hlo : s_lo = s₀ := min_eq_left h.le
      have hhi : s_hi = s₁ := max_eq_right h.le
      rw [hlo, hhi]; exact hAσ_arc_raw.symm
    · have hlo : s_lo = s₁ := min_eq_right h.le
      have hhi : s_hi = s₀ := max_eq_left h.le
      rw [hlo, hhi]; exact hAσ_arc_raw
  have hC_jordan : param_disk_minp_jordan C := by
    refine param_disk_sep_jordan_of_arcs hAγ_arc hAσ_arc ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hteq⟩
    dsimp only at hteq ⊢
    by_cases ht0 : t = 0
    · subst ht0
      rw [← hteq, hσ0_val]
      rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
      · exact Or.inl (by simp [s_lo, min_eq_left h.le])
      · exact Or.inr (by simp [s_hi, max_eq_left h.le])
    · by_cases ht1 : t = t₁
      · subst ht1
        rw [← hteq, hσt1_val]
        rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
        · exact Or.inr (by simp [s_hi, max_eq_right h.le])
        · exact Or.inl (by simp [s_lo, min_eq_right h.le])
      · have hinW : (γ s).1 ∈ param_disk_minp_inside C_big := by
          have h : (σ t).1 ∈ param_disk_minp_inside C_big :=
            hσ_inW t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          rwa [hteq] at h
        have honCbig : (γ s).1 ∈ C_big := hγ_sub_Cbig ⟨s, Ioo_subset_Icc_self (hs_sub hs), rfl⟩
        exact absurd honCbig (param_disk_minp_inside_not_mem hinW)
  have hC_sub_ra : C ⊆ ball (0 : ℂ) ra := by
    rintro z (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hγ_ra s (Ioo_subset_Icc_self (hs_sub hs))
    · exact hσ_ra t ht
  have hC_sub_clW : C ⊆ param_disk_minp_inside C_big ∪ C_big := by
    rintro z (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inr (hγ_sub_Cbig ⟨s, Ioo_subset_Icc_self (hs_sub hs), rfl⟩)
    · by_cases ht0 : t = 0
      · subst ht0
        exact Or.inr (hγ_sub_Cbig ⟨s₀, Ioo_subset_Icc_self hs₀, hσ0_val.symm⟩)
      · by_cases ht1 : t = t₁
        · subst ht1
          exact Or.inr (hγ_sub_Cbig ⟨s₁, Ioo_subset_Icc_self hs₁, hσt1_val.symm⟩)
        · exact Or.inl (hσ_inW t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩)
  have hout_sub : param_disk_minp_outside C_big ⊆ param_disk_minp_outside C :=
    cm1_outside_subset_of_curve_subset_closure hC_big hC_jordan hC_sub_clW
  let z_max_F : ℂ := ζ s_max
  have hray_miss_C : ∀ τ : ℝ, 0 < τ → (Φ (z_max_F + (τ : ℂ))).1 ∉ C := by
    intro τ hτ hmem
    rcases hmem with ⟨s, hs, hseq⟩ | ⟨t, ht, hteq⟩
    · have heq_rb : Φ (z_max_F + (τ : ℂ)) = γ_rb s := by
        apply Subtype.ext
        rw [hγ_rb_val s (Ioo_subset_Icc_self (hs_sub hs))]; exact hseq.symm
      have harg : z_max_F + (τ : ℂ) = ζ s := by
        apply Φ.injective
        change Φ (z_max_F + (τ : ℂ)) = Φ (ζ s)
        rw [heq_rb, Diffeomorph.apply_symm_apply]
      have hre := congrArg Complex.re harg
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      have hle : u s ≤ u s_max := hmax_u hs
      change u s_max + τ = u s at hre
      linarith
    · have heq_rb : Φ (z_max_F + (τ : ℂ)) = Φ (polarParameterCLM (0, t)) := by
        apply Subtype.ext
        rw [hΦ_line t, ← hσ_eq_gt t ht]; exact hteq.symm
      have harg : z_max_F + (τ : ℂ) = polarParameterCLM (0, t) := Φ.injective heq_rb
      have hre := congrArg Complex.re harg
      simp only [Complex.add_re, Complex.ofReal_re, polarParameterCLM_re] at hre
      change u s_max + τ = 0 at hre
      linarith [hu_max_pos]
  have hray_out : ∀ τ : ℝ, 0 < τ → (Φ (z_max_F + (τ : ℂ))).1 ∈ param_disk_minp_outside C :=
    cm1_fermi_ray_in_outside hra_pos hrab hrb1 hC_sub_ra Φ z_max_F hray_miss_C
  -- 7. At `s_max`, `γ'(s_max)` is orthogonal to `∂_u Φ(z_max_F)`, so `(ν s_max).snd = ± ∂_u Φ(z_max_F)`.
  let w_u : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (1 : ℂ)
  have hΦ_zmax : Φ z_max_F = γ_rb s_max := Diffeomorph.apply_symm_apply Φ (γ_rb s_max)
  have hwu_unit : g.inner (γ s_max) w_u w_u = 1 := by
    have hpb := almost_flat_fermi_chart_pullback gtilde hcurve_L (z := z_max_F)
      (by rw [hdom_L]; trivial) 1 1
    rw [pullbackMetricCoefficients_apply] at hpb
    have hfun : (Φ : ℂ → cm1OpenDisk rb) = almostFlatFermiMap gtilde ν_L := funext hΦ_eq
    rw [← hfun, hΦ_zmax] at hpb
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at hpb
    have h1 := hagree (γ_rb s_max)
      (by rw [hγ_rb_val s_max (Ioo_subset_Icc_self hs_max_ab)]; exact hγ_ra s_max (Ioo_subset_Icc_self hs_max_ab))
      w_u w_u
    have hpt : (⟨(γ_rb s_max).1, ball_subset_ball hrb1.le (γ_rb s_max).2⟩ : cm1OpenDisk 1) = γ s_max :=
      Subtype.ext (hγ_rb_val s_max (Ioo_subset_Icc_self hs_max_ab))
    rw [hpt] at h1
    exact h1.symm.trans hpb
  have hwu_orth : g.inner (γ s_max) (almostFlatCurveVelocity ν s_max) w_u = 0 := by
    have hcomp_eq : (fun τ => Φ (ζ τ)) = γ_rb := funext fun τ => Diffeomorph.apply_symm_apply Φ (γ_rb τ)
    have hchain := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s_max
      (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((hζ_sm s_max hs_max_ab).differentiableAt (by simp)).mdifferentiableAt
    have hch1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hchain
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => Φ (ζ τ)) s_max 1 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ζ s_max 1) at hch1
    rw [hcomp_eq] at hch1
    have hmf_ζ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ζ s_max 1 = deriv ζ s_max := by rw [mfderiv_eq_fderiv]; rfl
    rw [hmf_ζ] at hch1
    have hdu0 : (deriv ζ s_max).re = 0 := by
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s_max
        ((hζ_sm s_max hs_max_ab).differentiableAt (by simp)).hasDerivAt).deriv
      exact h.symm.trans hu_deriv0
    have hvel_eq : (almostFlatCurveVelocity ν s_max : ℂ) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_rb s_max 1 :=
      (cm1_nr_lifted_curve_vel hs_max_ab hγ_sm (hγ_rb_sm s_max hs_max_ab)
        (fun τ hτ => hγ_rb_val τ (Ioo_subset_Icc_self hτ))).symm
    have hpb := almost_flat_fermi_chart_pullback gtilde hcurve_L (z := z_max_F)
      (by rw [hdom_L]; trivial) (deriv ζ s_max) 1
    rw [pullbackMetricCoefficients_apply] at hpb
    have hfun : (Φ : ℂ → cm1OpenDisk rb) = almostFlatFermiMap gtilde ν_L := funext hΦ_eq
    rw [← hfun, hΦ_zmax, hdu0] at hpb
    simp only [Complex.one_re, Complex.one_im, zero_mul, mul_zero, add_zero] at hpb
    have h1 := hagree (γ_rb s_max)
      (by rw [hγ_rb_val s_max (Ioo_subset_Icc_self hs_max_ab)]; exact hγ_ra s_max (Ioo_subset_Icc_self hs_max_ab))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (deriv ζ s_max)) w_u
    have hpt : (⟨(γ_rb s_max).1, ball_subset_ball hrb1.le (γ_rb s_max).2⟩ : cm1OpenDisk 1) = γ s_max :=
      Subtype.ext (hγ_rb_val s_max (Ioo_subset_Icc_self hs_max_ab))
    rw [hpt] at h1
    change g.inner (γ s_max) (almostFlatCurveVelocity ν s_max : ℂ) w_u = 0
    have hch1' : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_rb s_max 1 : ℂ) =
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (deriv ζ s_max) : ℂ) := hch1
    rw [hvel_eq, hch1']
    exact h1.symm.trans hpb
  have hν_pm : ((ν s_max).snd : ℂ) = w_u ∨ ((ν s_max).snd : ℂ) = -w_u := by
    let T_m : ℂ := almostFlatCurveVelocity ν s_max
    let n_m : ℂ := (ν s_max).snd
    have hpos : 0 < (lam (γ s_max).1) ^ 2 := sq_pos_of_pos (hlam_pos _ (γ s_max).2)
    have hTm_ne : T_m ≠ 0 := by
      intro h0
      have hs : (lam (γ s_max).1) ^ 2 * inner ℝ T_m T_m = 1 :=
        (hconf (γ s_max) T_m T_m).symm.trans (curve.speed s_max)
      rw [h0, inner_zero_right, mul_zero] at hs; linarith
    refine cm1_nr_complex_both_ortho_pm hTm_ne ?_ ?_ ?_
    · have h : (lam (γ s_max).1) ^ 2 * inner ℝ T_m n_m = 0 :=
        (hconf (γ s_max) T_m n_m).symm.trans (curve.normal s_max)
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
    · have h : (lam (γ s_max).1) ^ 2 * inner ℝ T_m w_u = 0 :=
        (hconf (γ s_max) T_m w_u).symm.trans hwu_orth
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
    · have h1 : (lam (γ s_max).1) ^ 2 * inner ℝ n_m n_m = 1 :=
        (hconf (γ s_max) n_m n_m).symm.trans (curve.unit s_max)
      have h2 : (lam (γ s_max).1) ^ 2 * inner ℝ w_u w_u = 1 :=
        (hconf (γ s_max) w_u w_u).symm.trans hwu_unit
      exact mul_left_cancel₀ hpos.ne' (h1.trans h2.symm)
  -- 8. Split on the two signs: `+w_u` → local-sides contradiction; `-w_u` → `k_g(s_max) ≤ 0`.
  rcases hν_pm with hplus | hminus
  · exact cm1_outward_plus_sign_absurd hrab hrb1 g curve hγ_inj hC_jordan hγ_sub_Cbig hout_sub
      hs₀ hs₁ hs₀_ne_s₁ hs_lo_eq hs_hi_eq hs_sub hs_max_Ioo hs_max_ab ht₁ hσ_cont hσ_inW hσ_end
      rfl (hneg_outside s_max hs_max_ab) Φ z_max_F
      (by rw [hΦ_zmax]; exact hγ_rb_val s_max (Ioo_subset_Icc_self hs_max_ab))
      hray_out hplus
  · have hcurv_le : almostFlatGeodesicCurvature Y ν s_max ≤ 0 :=
      cm1_nr_minus_sign_curv_nonpos hrb1 g gtilde hagree hY_sm hY_iso hcurve_L hdom_L Φ hΦ_eq
        hG_mono hs_max_ab (fun s hs => hγ_rb_val s (Ioo_subset_Icc_self hs))
        (hγ_rb_sm s_max hs_max_ab) (hγ_ra s_max (Ioo_subset_Icc_self hs_max_ab))
        hu_max_pos.le hu_deriv0 hu_snd_le0 hminus
    have hcurv_pos_at := hcurv_pos s_max hs_max_ab
    linarith only [hcurv_le, hcurv_pos_at]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_no_normal_geodesic_return_on_disk
