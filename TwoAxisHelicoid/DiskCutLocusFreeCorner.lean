import TwoAxisHelicoid.DiskCutLocusFreeMinimizing
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.Radial
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Flow.Uniqueness
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Equation.ProjectionDerivative

/-!
# Two minimizing geodesics stop minimizing

On a surface with `K ≤ 0` and a compact closed ball `B̄_R(p)`, let `u ≠ u'` be two minimizing
exponential parameters in `D_R` with the same image `y = exp_p u = exp_p u'`. Then the radial
geodesic through `u` stops minimizing at `y` (`disk_cut_free_not_min_beyond`): for `t > 1` close
to `1`, `d(p, exp_p (t u)) < t |u|`.

Proof. Let `ψ` be the local inverse of `exp_p` near `u'`. By the Gauss lemma the derivative of
`t ↦ |ψ (exp_p (t u))|` at `t = 1` is `g(V', V) / |u|`, where `V, V'` are the velocities of the two
radial geodesics at `y` (both of length `|u|`). This is `< |u|` unless `V = V'`, and `V = V'` is
impossible: the two geodesics would then coincide (uniqueness of integral curves of the geodesic
vector field, `disk_cut_free_velocity_injective`), so `u = u'`. Hence
`d(p, exp_p (t u)) ≤ |ψ (exp_p (t u))| < t |u|` for `t > 1` close to `1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The velocity of the radial geodesic `t ↦ exp_p (t u)` at time `t`. -/
theorem disk_cut_free_radial_velocity (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {u : ℂ} {t : ℝ} (domain : normalFrame g p (t • u) ∈ expDomain g p) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => framedExpMap g p (s • u)) t (1:ℝ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (t • u) u := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have chain := mfderiv_comp (f := (L : ℝ → ℂ)) (g := framedExpMap g p) t
    ((contMDiffAt_framedExpMap g p domain).mdifferentiableAt (by simp))
    ((L.contMDiff (n := (∞:ℕ∞ω))).mdifferentiableAt (by simp))
  rw [L.mfderiv_eq] at chain
  have applied := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) chain
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => framedExpMap g p (s • u)) t : ℝ →L[ℝ] ℂ) 1 =
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (t • u) : ℂ →L[ℝ] ℂ) (L 1) at applied
  have atOne : L 1 = u := by simp [L]
  rw [atOne] at applied
  exact applied

omit [T2Space M] [SigmaCompactSpace M] in
/-- The velocity of `t ↦ exp_p (t u)` at `t = 1`. -/
theorem disk_cut_free_radial_velocity_one (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {u : ℂ} (domain : normalFrame g p u ∈ expDomain g p) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => framedExpMap g p (s • u)) 1 (1:ℝ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u u := by
  have h := disk_cut_free_radial_velocity g p (u := u) (t := 1) (by rw [one_smul]; exact domain)
  rw [one_smul] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
/-- The derivative at `t = 1` of `t ↦ φ (exp_p (t u))` for a map `φ` into `ℂ`. -/
theorem disk_cut_free_comp_radial_hasDerivAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {u : ℂ} (domain : normalFrame g p u ∈ expDomain g p) {φ : M → ℂ}
    (hφ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ (framedExpMap g p u)) :
    HasDerivAt (fun t : ℝ => φ (framedExpMap g p (t • u)))
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ (framedExpMap g p u))
        ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u) u)) 1 := by
  have dom1 : normalFrame g p ((1:ℝ) • u) ∈ expDomain g p := by rw [one_smul]; exact domain
  have radialDiff : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)
      (fun s : ℝ => framedExpMap g p (s • u)) 1 := by
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • u) 1 := contDiffAt_id.smul contDiffAt_const
    exact ((contMDiffAt_framedExpMap g p dom1).comp (f := fun s : ℝ => s • u) 1
      linear.contMDiffAt).mdifferentiableAt (by simp)
  have hφ' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ (framedExpMap g p ((1:ℝ) • u)) := by
    rw [one_smul]; exact hφ
  have comp := HasMFDerivAt.comp (f := fun s : ℝ => framedExpMap g p (s • u)) (1:ℝ)
    hφ'.hasMFDerivAt radialDiff.hasMFDerivAt
  set X : ℝ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ (framedExpMap g p ((1:ℝ) • u))).comp
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => framedExpMap g p (s • u)) 1) with hX
  have fd : HasFDerivAt (fun t : ℝ => φ (framedExpMap g p (t • u))) X 1 :=
    hasMFDerivAt_iff_hasFDerivAt.mp comp
  refine fd.hasDerivAt.congr_deriv ?_
  rw [hX, one_smul]
  exact congrArg (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ (framedExpMap g p u))
    (disk_cut_free_radial_velocity_one g p domain)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The radial geodesic through `u` is the projection of an integral curve of the geodesic
vector field, whose velocity at time `1` is `d(exp_p)_u u`. -/
theorem disk_cut_free_radial_integral_curve (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {u : ℂ} {r : ℝ} (hr : 1 < r) (domain : normalFrame g p (r • u) ∈ expDomain g p) :
    ∃ (f : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (J : Set ℝ), IsOpen J ∧ IsPreconnected J ∧
      (0:ℝ) ∈ J ∧ (1:ℝ) ∈ J ∧ IsMIntegralCurveOn f (geodesicVectorField g) J ∧
      f 0 = (⟨p, normalFrame g p u⟩ : TangentBundle 𝓘(ℝ,ℂ) M) ∧
      (f 1).proj = framedExpMap g p u ∧
      (f 1).snd = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u u := by
  have hr' : r • normalFrame g p u ∈ expDomain g p := by
    rw [← map_smul]; exact domain
  obtain ⟨γ, J, hJ, hconn, hsub, ⟨f, hproj, hf0, hfon⟩, heq⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap hr'
  have h0J : (0:ℝ) ∈ J := hsub left_mem_uIcc
  have h1J : (1:ℝ) ∈ J := hsub (by
    rw [uIcc_of_le (zero_lt_one.trans hr).le]; exact ⟨zero_le_one, hr.le⟩)
  have curve : ∀ t ∈ J, (f t).proj = framedExpMap g p (t • u) := by
    intro t ht
    rw [hproj t, heq ht, framedExpMap_apply, map_smul]
  refine ⟨f, J, hJ, hconn, h0J, h1J, hfon, hf0, by rw [curve 1 h1J, one_smul], ?_⟩
  have atOne : IsMIntegralCurveAt f (geodesicVectorField g) 1 :=
    hfon.isMIntegralCurveAt (hJ.mem_nhds h1J)
  have hsrc : (f 1).proj ∈ (chartAt ℂ (f 1).proj).source := mem_chart_source ℂ _
  have chartForm := (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (f 1).proj hsrc).mpr atOne
  have velocity := IsMIntegralCurveAt.mfderiv_proj_one chartForm hsrc
  have locally : (fun t => (f t).proj) =ᶠ[𝓝 (1:ℝ)] fun s : ℝ => framedExpMap g p (s • u) :=
    eventually_of_mem (hJ.mem_nhds h1J) curve
  have domain1 : normalFrame g p ((1:ℝ) • u) ∈ expDomain g p := by
    have rpos : 0 < r := zero_lt_one.trans hr
    have h := smul_mem_expDomain hr' (c := r⁻¹) ⟨(inv_pos.mpr rpos).le, inv_le_one_of_one_le₀ hr.le⟩
    rw [smul_smul, inv_mul_cancel₀ rpos.ne', one_smul] at h
    rw [one_smul]
    exact h
  have radialDiff : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)
      (fun s : ℝ => framedExpMap g p (s • u)) 1 := by
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • u) 1 := contDiffAt_id.smul contDiffAt_const
    exact ((contMDiffAt_framedExpMap g p domain1).comp (f := fun s : ℝ => s • u) 1
      linear.contMDiffAt).mdifferentiableAt (by simp)
  have hproj := radialDiff.hasMFDerivAt.congr_of_eventuallyEq locally
  have v1 : (f 1).snd = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) ((1:ℝ) • u) u := by
    rw [← velocity, hproj.mfderiv]
    exact disk_cut_free_radial_velocity g p domain1
  rw [one_smul] at v1
  exact v1

/-- **Velocities determine radial geodesics.** Two parameters in `D_R` with the same image and the
same radial velocity there coincide. -/
theorem disk_cut_free_velocity_injective (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {u u' : ℂ} (hu : u ∈ ball (0:ℂ) R) (hu' : u' ∈ ball (0:ℂ) R)
    (same : framedExpMap g p u = framedExpMap g p u')
    (velocity : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u u =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' u') : u = u' := by
  have beyond (v : ℂ) (hv : v ∈ ball (0:ℂ) R) : ∃ r : ℝ, 1 < r ∧ r • v ∈ ball (0:ℂ) R := by
    have cont : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
    have near : ∀ᶠ t in 𝓝 (1:ℝ), t • v ∈ ball (0:ℂ) R :=
      cont.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact isOpen_ball.mem_nhds hv)
    have near' : ∀ᶠ t in 𝓝[>] (1:ℝ), t • v ∈ ball (0:ℂ) R := nhdsWithin_le_nhds near
    obtain ⟨r, hr, h1⟩ := (near'.and self_mem_nhdsWithin).exists
    exact ⟨r, h1, hr⟩
  obtain ⟨r, hr, hrb⟩ := beyond u hu
  obtain ⟨r', hr', hrb'⟩ := beyond u' hu'
  obtain ⟨f, J, hJ, hJc, h0J, h1J, hf, hf0, hf1p, hf1s⟩ :=
    disk_cut_free_radial_integral_curve g p hr (disk_cut_free_domain g p compact hrb)
  obtain ⟨f', J', hJ', hJc', h0J', h1J', hf', hf0', hf1p', hf1s'⟩ :=
    disk_cut_free_radial_integral_curve g p hr' (disk_cut_free_domain g p compact hrb')
  have atOne : f 1 = f' 1 := by
    have hproj : (f 1).proj = (f' 1).proj := by rw [hf1p, hf1p', same]
    have hsnd : (f 1).snd = (f' 1).snd := by rw [hf1s, hf1s']; exact velocity
    exact Bundle.TotalSpace.ext hproj (heq_of_eq hsnd)
  have conn : IsPreconnected (J ∩ J') := (hJc.ordConnected.inter hJc'.ordConnected).isPreconnected
  have eqOn := integralCurve_eqOn g (hJ.inter hJ') conn ⟨h1J, h1J'⟩ (hf.mono inter_subset_left)
    (hf'.mono inter_subset_right) atOne
  have atZero := eqOn ⟨h0J, h0J'⟩
  rw [hf0, hf0'] at atZero
  exact (normalFrame g p).injective (TotalSpace.mk_inj.mp atZero)

/-- **Two distinct minimizing parameters with the same image stop minimizing there.** -/
theorem disk_cut_free_not_min_beyond (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {u u' : ℂ} (hu : u ∈ ball (0:ℂ) R) (hu' : u' ∈ ball (0:ℂ) R) (ne : u ≠ u')
    (same : framedExpMap g p u = framedExpMap g p u')
    (minu : DiskCutFreeMinimizing g p u) (minu' : DiskCutFreeMinimizing g p u') :
    ∀ᶠ t in 𝓝[>] (1:ℝ), ¬ DiskCutFreeMinimizing g p (t • u) := by
  have normEq : ‖u‖ = ‖u'‖ := disk_cut_free_min_norm_eq g p same minu minu'
  have loc' := disk_cut_free_local_diffeo g p compact nonpositive ⟨u', hu'⟩
  set ψ := loc'.localInverse with hψ
  set y := framedExpMap g p u' with hy
  have ysrc : y ∈ ψ.source := loc'.localInverse_mem_source
  have ψy : ψ y = u' := loc'.localInverse_left_inv loc'.localInverse_mem_target
  have domu : normalFrame g p u ∈ expDomain g p := disk_cut_free_domain g p compact hu
  have domu' : normalFrame g p u' ∈ expDomain g p := disk_cut_free_domain g p compact hu'
  have Ediff' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' :=
    (contMDiffAt_framedExpMap g p domu').mdifferentiableAt (by simp)
  have ψdiff : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ y :=
    loc'.mdifferentiableAt_localInverse (by simp)
  set V : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u : ℂ →L[ℝ] ℂ) u with hV
  set V' : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' : ℂ →L[ℝ] ℂ) u' with hV'
  set w : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ y : ℂ →L[ℝ] ℂ) V with hw
  -- `d(exp_p)_{u'} ∘ dψ_y = id`
  have inverseDeriv : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' : ℂ →L[ℝ] ℂ) w = V := by
    have Ediff'' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (ψ y) := by
      rw [ψy]; exact Ediff'
    have comp := Ediff''.hasMFDerivAt.comp y ψdiff.hasMFDerivAt
    have ident := (hasMFDerivAt_id (I := 𝓘(ℝ,ℂ)) y).congr_of_eventuallyEq
      loc'.localInverse_eventuallyEq_right
    have equal := comp.mfderiv.symm.trans ident.mfderiv
    have applied := congrArg (fun D : TangentSpace 𝓘(ℝ,ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) y => D V)
      equal
    change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (ψ y) : ℂ →L[ℝ] ℂ) w = V at applied
    rw [ψy] at applied
    exact applied
  -- the Gauss lemma at `u'` and at `u`
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner y with hB
  have gaussMixed : B V' V = inner ℝ u' w := by
    have h := gauss_lemma_framedExpMap g p w domu'
    rw [inverseDeriv] at h
    exact h
  have gaussV' : B V' V' = ‖u‖ ^ 2 := by
    have h := gauss_lemma_framedExpMap g p u' domu'
    rw [real_inner_self_eq_norm_sq, ← normEq] at h
    exact h
  have gaussV : B V V = ‖u‖ ^ 2 := by
    have h := gauss_lemma_framedExpMap g p u domu
    rw [real_inner_self_eq_norm_sq, same] at h
    exact h
  have symmB : B V V' = B V' V := g.symm y V V'
  -- Cauchy--Schwarz with equal norms, and strictness from uniqueness of geodesics
  have expand : B (V' - V) (V' - V) = 2 * ‖u‖ ^ 2 - 2 * B V' V := by
    simp only [map_sub, sub_apply]
    rw [gaussV', gaussV, symmB]
    ring
  have mixedLe : B V' V ≤ ‖u‖ ^ 2 := by
    have nonneg : 0 ≤ B (V' - V) (V' - V) := metric_inner_self_nonneg g y (V' - V)
    rw [expand] at nonneg
    linarith
  have mixedLt : inner ℝ u' w < ‖u‖ ^ 2 := by
    rw [← gaussMixed]
    refine lt_of_le_of_ne mixedLe fun eq => ne ?_
    have zero : B (V' - V) (V' - V) = 0 := by rw [expand, eq]; ring
    have vanish : V' - V = 0 := by
      by_contra nz
      exact (g.pos y (V' - V) nz).ne' zero
    have vel : V = V' := (sub_eq_zero.mp vanish).symm
    exact disk_cut_free_velocity_injective g p compact hu hu' same vel
  -- the curve `c t = ψ (exp_p (t u))`
  set c : ℝ → ℂ := fun t => ψ (framedExpMap g p (t • u)) with hc
  have lineCont : Continuous fun t : ℝ => t • u := continuous_id.smul continuous_const
  have yAt : framedExpMap g p ((1:ℝ) • u) = y := by rw [one_smul, same]
  have ψdiffu : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ (framedExpMap g p u) := by
    rw [same]; exact ψdiff
  have cDeriv0 := disk_cut_free_comp_radial_hasDerivAt g p domu ψdiffu
  rw [same] at cDeriv0
  have cDeriv : HasDerivAt c w 1 := cDeriv0
  have c1 : c 1 = u' := by
    change ψ (framedExpMap g p ((1:ℝ) • u)) = u'
    rw [yAt, ψy]
  -- `k t = t^2 |u|^2 - |c t|^2` has positive derivative at `1`
  set k : ℝ → ℝ := fun t => t ^ 2 * ‖u‖ ^ 2 - ‖c t‖ ^ 2 with hk
  have kDeriv : HasDerivAt k (2 * ‖u‖ ^ 2 - 2 * inner ℝ u' w) 1 := by
    have sq := (hasDerivAt_pow 2 (1:ℝ)).mul_const (‖u‖ ^ 2)
    have nsq := cDeriv.norm_sq
    rw [c1] at nsq
    convert sq.sub nsq using 1
    simp only [one_pow, mul_one, Nat.cast_ofNat]
  have kOne : k 1 = 0 := by
    change (1:ℝ) ^ 2 * ‖u‖ ^ 2 - ‖c 1‖ ^ 2 = 0
    rw [c1, one_pow, one_mul, ← normEq, sub_self]
  have kpos : 0 < 2 * ‖u‖ ^ 2 - 2 * inner ℝ u' w := by linarith
  have slopePos : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 < k t := by
    have tend := hasDerivAt_iff_tendsto_slope.mp kDeriv
    have ev := (tend.eventually (lt_mem_nhds kpos))
    have ev' : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 < slope k 1 t :=
      nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (1:ℝ)) => ne_of_gt ht) ev
    filter_upwards [ev', self_mem_nhdsWithin] with t ht ht1
    rw [slope_def_field, kOne, sub_zero] at ht
    have pos : 0 < t - 1 := sub_pos.mpr ht1
    exact (div_pos_iff_of_pos_right pos).mp ht
  -- the curve stays in the source of `ψ` and in `D_R`
  have inSource : ∀ᶠ t in 𝓝 (1:ℝ), framedExpMap g p (t • u) ∈ ψ.source := by
    have cont : ContinuousAt (fun t : ℝ => framedExpMap g p (t • u)) 1 := by
      have h := (disk_cut_free_continuousAt g p compact (by rw [one_smul]; exact hu :
        (1:ℝ) • u ∈ ball (0:ℂ) R)).comp (f := fun t : ℝ => t • u) lineCont.continuousAt
      exact h
    exact cont.preimage_mem_nhds (by
      show ψ.source ∈ 𝓝 (framedExpMap g p ((1:ℝ) • u))
      rw [yAt]; exact ψ.open_source.mem_nhds ysrc)
  have inBall : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ ball (0:ℂ) R :=
    cDeriv.continuousAt.preimage_mem_nhds (by rw [c1]; exact isOpen_ball.mem_nhds hu')
  filter_upwards [slopePos, nhdsWithin_le_nhds inSource, nhdsWithin_le_nhds inBall,
    self_mem_nhdsWithin] with t hkt hsrc hball ht1
  intro hmin
  have tpos : 0 < t := zero_lt_one.trans ht1
  have normt : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos tpos]
  have back : framedExpMap g p (c t) = framedExpMap g p (t • u) :=
    loc'.localInverse_right_inv hsrc
  have short : ‖c t‖ < t * ‖u‖ := by
    have h : ‖c t‖ ^ 2 < (t * ‖u‖) ^ 2 := by
      have := hkt
      simp only [hk] at this
      rw [mul_pow]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg tpos.le (norm_nonneg u)) h
  have bound := disk_cut_free_dist_le g p compact hball
  rw [back] at bound
  unfold DiskCutFreeMinimizing at hmin
  rw [hmin, normt] at bound
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp bound) (not_le.mpr short)

/-- The radial geodesic through one of two distinct minimizing parameters with the same image is
not minimizing beyond it (for every larger parameter in `D_R`). -/
theorem disk_cut_free_not_min_of_gt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {u u' : ℂ} (hu : u ∈ ball (0:ℂ) R) (hu' : u' ∈ ball (0:ℂ) R) (ne : u ≠ u')
    (same : framedExpMap g p u = framedExpMap g p u')
    (minu : DiskCutFreeMinimizing g p u) (minu' : DiskCutFreeMinimizing g p u')
    {t : ℝ} (ht : 1 < t) (htu : t • u ∈ ball (0:ℂ) R) :
    ¬ DiskCutFreeMinimizing g p (t • u) := by
  intro hmin
  obtain ⟨s, hs, hs1, hst⟩ : ∃ s, ¬ DiskCutFreeMinimizing g p (s • u) ∧ 1 < s ∧ s ≤ t := by
    have ev := (disk_cut_free_not_min_beyond g p compact nonpositive hu hu' ne same minu minu').and
      (Ioc_mem_nhdsGT ht)
    obtain ⟨s, h₁, h₂⟩ := ev.exists
    exact ⟨s, h₁, h₂.1, h₂.2⟩
  apply hs
  have unit : s / t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (zero_lt_one.trans hs1).le (zero_lt_one.trans ht).le,
      (div_le_one (zero_lt_one.trans ht)).mpr hst⟩
  have h := disk_cut_free_min_smul g p compact htu hmin unit
  rwa [smul_smul, div_mul_cancel₀ s (zero_lt_one.trans ht).ne'] at h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_radial_velocity
#print axioms TwoAxisHelicoid.disk_cut_free_velocity_injective
#print axioms TwoAxisHelicoid.disk_cut_free_not_min_beyond
#print axioms TwoAxisHelicoid.disk_cut_free_not_min_of_gt
