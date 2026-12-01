import TwoAxisHelicoid.DiskCutLocusFreeCorner
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.HopfRinow.CompactBall
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Flow.VelocityLift
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.Smoothness.Domain

/-!
# Exponential-domain geodesic tools on a compact subset without completeness

Generalizes the minimizing-parameter and corner lemmas of `DiskCutLocusFreeMinimizing` and
`DiskCutLocusFreeCorner` from a compact distance ball `B̄_R(p)` to arbitrary points of the open
exponential domain `expDomain g p`, and proves compactness continuation along radial geodesics
staying in a compact subset `K ⊆ M` (`disk_cut_free_local_mem_expDomain_of_compact` and
`disk_cut_free_local_mem_expDomain_of_tendsto_in_compact`).

These tools allow the cut-locus contradiction inside a compact Jordan domain `closure Ω` to run
without assuming that `closure Ω` lies inside a compact distance ball `B̄_R(p)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Riemannian.HopfRinow
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The framed exponential domain `{z : ℂ | normalFrame g p z ∈ expDomain g p}` is open. -/
theorem disk_cut_free_local_expDomain_isOpen (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) :
    IsOpen {z : ℂ | normalFrame g p z ∈ expDomain g p} :=
  (isOpen_expDomain g p).preimage (normalFrame g p).continuous

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Shrinking along a radial ray preserves membership in the framed exponential domain. -/
theorem disk_cut_free_local_smul_mem (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    normalFrame g p (s • z) ∈ expDomain g p := by
  rw [map_smul]
  exact smul_mem_expDomain hz hs

omit [SigmaCompactSpace M] in
/-- `framedExpMap g p` is a local diffeomorphism on its entire open exponential domain when
`K ≤ 0`. -/
theorem disk_cut_free_local_diffeo_expDomain (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p)
      {z : ℂ | normalFrame g p z ∈ expDomain g p} :=
  (finite_exponential_metric_data g p (disk_cut_free_local_expDomain_isOpen g p)
    (fun _ hz => hz) nonpositive).2.2.2.2

omit [T2Space M] [SigmaCompactSpace M] in
/-- `framedExpMap g p` is continuous at every point of its exponential domain. -/
theorem disk_cut_free_local_continuousAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p) : ContinuousAt (framedExpMap g p) z :=
  (contMDiffAt_framedExpMap g p hz).continuousAt

omit [SigmaCompactSpace M] in
/-- `framedExpMap g p` is locally injective at every point of its exponential domain when
`K ≤ 0`. -/
theorem disk_cut_free_local_locally_injective (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {z : ℂ} (hz : normalFrame g p z ∈ expDomain g p) :
    ∃ U ∈ 𝓝 z, InjOn (framedExpMap g p) U := by
  have h := disk_cut_free_local_diffeo_expDomain g p nonpositive ⟨z, hz⟩
  refine ⟨h.localInverse.target, h.localInverse.open_target.mem_nhds h.localInverse_mem_target,
    fun a ha b hb same => ?_⟩
  have key := congrArg h.localInverse same
  rwa [h.localInverse_left_inv ha, h.localInverse_left_inv hb] at key

omit [T2Space M] [SigmaCompactSpace M] in
/-- Intrinsic distance along any radial geodesic segment in `expDomain g p`. -/
theorem disk_cut_free_local_segment_dist (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    riemannianEDistOf g (framedExpMap g p (a • z)) (framedExpMap g p (b • z)) ≤
      ENNReal.ofReal ((b - a) * ‖z‖) := by
  let γ := fun t : ℝ => framedExpMap g p (t • z)
  have domainCurve (t : ℝ) (ht : t ∈ Icc a b) : normalFrame g p (t • z) ∈ expDomain g p :=
    disk_cut_free_local_smul_mem g p hz ⟨ha.trans ht.1, ht.2.trans hb⟩
  have smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc a b) := by
    intro t ht
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • z) t := contDiffAt_id.smul contDiffAt_const
    have smoothAt : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t :=
      (contMDiffAt_framedExpMap g p (domainCurve t ht)).comp
        (f := fun s : ℝ => s • z) t linear.contMDiffAt
    exact (smoothAt.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contMDiffWithinAt
  have length := riemannianCurveELength_le g (C := ⟨‖z‖, norm_nonneg z⟩) (a := a) (b := b)
    (fun t ht => (finite_exponential_radial_speed g p (domainCurve t ht)).le)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) (γ a) (γ b) ≤ _
  have distance := riemannianEDist_le_pathELength smooth rfl rfl hab
  rw [← riemannianCurveELength_eq_pathELength] at distance
  apply distance.trans (length.trans_eq ?_)
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨‖z‖, norm_nonneg z⟩)).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Intrinsic distance from `p` to `framedExpMap g p z` is at most `‖z‖` on `expDomain g p`. -/
theorem disk_cut_free_local_dist_le (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p) :
    riemannianEDistOf g p (framedExpMap g p z) ≤ ENNReal.ofReal ‖z‖ := by
  have h := disk_cut_free_local_segment_dist g p hz le_rfl zero_le_one le_rfl
  rw [zero_smul, disk_cut_free_exp_zero, one_smul, sub_zero, one_mul] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
/-- Minimizing parameters in `expDomain g p` are closed under shrinking along the ray. -/
theorem disk_cut_free_local_min_smul (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p) (hmin : DiskCutFreeMinimizing g p z)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : DiskCutFreeMinimizing g p (s • z) := by
  have hsz : normalFrame g p (s • z) ∈ expDomain g p := disk_cut_free_local_smul_mem g p hz hs
  have norm_sz : ‖s • z‖ = s * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have segment := disk_cut_free_local_segment_dist g p hz hs.1 hs.2 le_rfl
  rw [one_smul] at segment
  have tri := riemannianEDistOf_triangle g p (framedExpMap g p (s • z)) (framedExpMap g p z)
  unfold DiskCutFreeMinimizing at hmin ⊢
  apply le_antisymm (disk_cut_free_local_dist_le g p hsz)
  rw [norm_sz]
  have split : ENNReal.ofReal ‖z‖ =
      ENNReal.ofReal (s * ‖z‖) + ENNReal.ofReal ((1 - s) * ‖z‖) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hs.1 (norm_nonneg z))
      (mul_nonneg (sub_nonneg.mpr hs.2) (norm_nonneg z))]
    congr 1
    ring
  have key : ENNReal.ofReal (s * ‖z‖) + ENNReal.ofReal ((1 - s) * ‖z‖) ≤
      riemannianEDistOf g p (framedExpMap g p (s • z)) + ENNReal.ofReal ((1 - s) * ‖z‖) := by
    rw [← split, ← hmin]
    exact tri.trans (add_le_add le_rfl segment)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp key

omit [SigmaCompactSpace M] in
/-- The minimizing condition is closed inside `expDomain g p`. -/
theorem disk_cut_free_local_min_of_tendsto [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {ι : Type*} {l : Filter ι} [l.NeBot] {zs : ι → ℂ} {z : ℂ}
    (hz : normalFrame g p z ∈ expDomain g p)
    (lim : Tendsto zs l (𝓝 z)) (hmin : ∀ᶠ i in l, DiskCutFreeMinimizing g p (zs i)) :
    DiskCutFreeMinimizing g p z := by
  have left : Tendsto (fun i => riemannianEDistOf g p (framedExpMap g p (zs i))) l
      (𝓝 (riemannianEDistOf g p (framedExpMap g p z))) :=
    ((disk_cut_free_dist_continuous g p).continuousAt.comp
      (disk_cut_free_local_continuousAt g p hz)).tendsto.comp lim
  have right : Tendsto (fun i => ENNReal.ofReal ‖zs i‖) l (𝓝 (ENNReal.ofReal ‖z‖)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (continuous_norm.tendsto z |>.comp lim)
  exact tendsto_nhds_unique (left.congr' (hmin.mono fun _ h => h)) right

omit [T2Space M] [SigmaCompactSpace M] in
/-- Two parameters in `expDomain g p` with the same image and radial velocity coincide. -/
theorem disk_cut_free_local_velocity_injective (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {u u' : ℂ} (hu : normalFrame g p u ∈ expDomain g p) (hu' : normalFrame g p u' ∈ expDomain g p)
    (same : framedExpMap g p u = framedExpMap g p u')
    (velocity : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u u =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' u') : u = u' := by
  have beyond (v : ℂ) (hv : normalFrame g p v ∈ expDomain g p) :
      ∃ r : ℝ, 1 < r ∧ normalFrame g p (r • v) ∈ expDomain g p := by
    have cont : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
    have near : ∀ᶠ t in 𝓝 (1:ℝ), normalFrame g p (t • v) ∈ expDomain g p :=
      cont.continuousAt.preimage_mem_nhds
        (t := {z : ℂ | normalFrame g p z ∈ expDomain g p})
        (by rw [one_smul]; exact (disk_cut_free_local_expDomain_isOpen g p).mem_nhds hv)
    have near' : ∀ᶠ t in 𝓝[>] (1:ℝ), normalFrame g p (t • v) ∈ expDomain g p :=
      nhdsWithin_le_nhds near
    obtain ⟨r, hr, h1⟩ := (near'.and self_mem_nhdsWithin).exists
    exact ⟨r, h1, hr⟩
  obtain ⟨r, hr, hrb⟩ := beyond u hu
  obtain ⟨r', hr', hrb'⟩ := beyond u' hu'
  obtain ⟨f, J, hJ, hJc, h0J, h1J, hf, hf0, hf1p, hf1s⟩ :=
    disk_cut_free_radial_integral_curve g p hr hrb
  obtain ⟨f', J', hJ', hJc', h0J', h1J', hf', hf0', hf1p', hf1s'⟩ :=
    disk_cut_free_radial_integral_curve g p hr' hrb'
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

omit [SigmaCompactSpace M] in
/-- **Two distinct minimizing parameters in `expDomain g p` with the same image stop minimizing
immediately beyond their common endpoint.** -/
theorem disk_cut_free_local_not_min_beyond (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {u u' : ℂ} (hu : normalFrame g p u ∈ expDomain g p) (hu' : normalFrame g p u' ∈ expDomain g p)
    (ne : u ≠ u') (same : framedExpMap g p u = framedExpMap g p u')
    (minu : DiskCutFreeMinimizing g p u) (minu' : DiskCutFreeMinimizing g p u') :
    ∀ᶠ t in 𝓝[>] (1:ℝ), ¬ DiskCutFreeMinimizing g p (t • u) := by
  have normEq : ‖u‖ = ‖u'‖ := disk_cut_free_min_norm_eq g p same minu minu'
  have loc' := disk_cut_free_local_diffeo_expDomain g p nonpositive ⟨u', hu'⟩
  set ψ := loc'.localInverse with hψ
  set y := framedExpMap g p u' with hy
  have ysrc : y ∈ ψ.source := loc'.localInverse_mem_source
  have ψy : ψ y = u' := loc'.localInverse_left_inv loc'.localInverse_mem_target
  have Ediff' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' :=
    (contMDiffAt_framedExpMap g p hu').mdifferentiableAt (by simp)
  have ψdiff : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ y :=
    loc'.mdifferentiableAt_localInverse (by simp)
  set V : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u : ℂ →L[ℝ] ℂ) u with hV
  set V' : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) u' : ℂ →L[ℝ] ℂ) u' with hV'
  set w : ℂ := (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ y : ℂ →L[ℝ] ℂ) V with hw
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
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner y with hB
  have gaussMixed : B V' V = inner ℝ u' w := by
    have h := gauss_lemma_framedExpMap g p w hu'
    rw [inverseDeriv] at h
    exact h
  have gaussV' : B V' V' = ‖u‖ ^ 2 := by
    have h := gauss_lemma_framedExpMap g p u' hu'
    rw [real_inner_self_eq_norm_sq, ← normEq] at h
    exact h
  have gaussV : B V V = ‖u‖ ^ 2 := by
    have h := gauss_lemma_framedExpMap g p u hu
    rw [real_inner_self_eq_norm_sq, same] at h
    exact h
  have symmB : B V V' = B V' V := g.symm y V V'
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
    exact disk_cut_free_local_velocity_injective g p hu hu' same vel
  set c : ℝ → ℂ := fun t => ψ (framedExpMap g p (t • u)) with hc
  have lineCont : Continuous fun t : ℝ => t • u := continuous_id.smul continuous_const
  have yAt : framedExpMap g p ((1:ℝ) • u) = y := by rw [one_smul, same]
  have ψdiffu : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ψ (framedExpMap g p u) := by
    rw [same]; exact ψdiff
  have cDeriv0 := disk_cut_free_comp_radial_hasDerivAt g p hu ψdiffu
  rw [same] at cDeriv0
  have cDeriv : HasDerivAt c w 1 := cDeriv0
  have c1 : c 1 = u' := by
    change ψ (framedExpMap g p ((1:ℝ) • u)) = u'
    rw [yAt, ψy]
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
    have ev := tend.eventually (lt_mem_nhds kpos)
    have ev' : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 < slope k 1 t :=
      nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (1:ℝ)) => ne_of_gt ht) ev
    filter_upwards [ev', self_mem_nhdsWithin] with t ht ht1
    rw [slope_def_field, kOne, sub_zero] at ht
    have pos : 0 < t - 1 := sub_pos.mpr ht1
    exact (div_pos_iff_of_pos_right pos).mp ht
  have inSource : ∀ᶠ t in 𝓝 (1:ℝ), framedExpMap g p (t • u) ∈ ψ.source := by
    have cont : ContinuousAt (fun t : ℝ => framedExpMap g p (t • u)) 1 :=
      (disk_cut_free_local_continuousAt g p (by rw [one_smul]; exact hu)).comp
        (f := fun t : ℝ => t • u) lineCont.continuousAt
    exact cont.preimage_mem_nhds (by
      show ψ.source ∈ 𝓝 (framedExpMap g p ((1:ℝ) • u))
      rw [yAt]; exact ψ.open_source.mem_nhds ysrc)
  have inDom : ∀ᶠ t in 𝓝 (1:ℝ), normalFrame g p (c t) ∈ expDomain g p :=
    cDeriv.continuousAt.preimage_mem_nhds
      (t := {z : ℂ | normalFrame g p z ∈ expDomain g p})
      (by rw [c1]; exact (disk_cut_free_local_expDomain_isOpen g p).mem_nhds hu')
  filter_upwards [slopePos, nhdsWithin_le_nhds inSource, nhdsWithin_le_nhds inDom,
    self_mem_nhdsWithin] with t hkt hsrc hdom ht1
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
  have bound := disk_cut_free_local_dist_le g p hdom
  rw [back] at bound
  unfold DiskCutFreeMinimizing at hmin
  rw [hmin, normt] at bound
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp bound) (not_le.mpr short)

omit [SigmaCompactSpace M] in
/-- A radial geodesic through one of two distinct minimizing parameters in `expDomain g p` with
the same image is not minimizing at any strictly larger parameter in `expDomain g p`. -/
theorem disk_cut_free_local_not_min_of_gt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {u u' : ℂ} (hu : normalFrame g p u ∈ expDomain g p) (hu' : normalFrame g p u' ∈ expDomain g p)
    (ne : u ≠ u') (same : framedExpMap g p u = framedExpMap g p u')
    (minu : DiskCutFreeMinimizing g p u) (minu' : DiskCutFreeMinimizing g p u')
    {t : ℝ} (ht : 1 < t) (htu : normalFrame g p (t • u) ∈ expDomain g p) :
    ¬ DiskCutFreeMinimizing g p (t • u) := by
  intro hmin
  obtain ⟨s, hs, hs1, hst⟩ : ∃ s, ¬ DiskCutFreeMinimizing g p (s • u) ∧ 1 < s ∧ s ≤ t := by
    have ev := (disk_cut_free_local_not_min_beyond g p nonpositive hu hu' ne same minu minu').and
      (Ioc_mem_nhdsGT ht)
    obtain ⟨s, h₁, h₂⟩ := ev.exists
    exact ⟨s, h₁, h₂.1, h₂.2⟩
  apply hs
  have unit : s / t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (zero_lt_one.trans hs1).le (zero_lt_one.trans ht).le,
      (div_le_one (zero_lt_one.trans ht)).mpr hst⟩
  have h := disk_cut_free_local_min_smul g p htu hmin unit
  rwa [smul_smul, div_mul_cancel₀ s (zero_lt_one.trans ht).ne'] at h

/-- **Compactness continuation along a radial geodesic.** If the geodesic starting at `p` with
initial velocity `v` stays inside a compact set `K` for all times `t ∈ (0, 1)` at which `t • v`
lies in `expDomain g p`, then `v ∈ expDomain g p`. -/
theorem disk_cut_free_local_mem_expDomain_of_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {K : Set M} (hK : IsCompact K)
    (v : TangentSpace 𝓘(ℝ,ℂ) p)
    (stay : ∀ t ∈ Ioo (0:ℝ) 1, t • v ∈ expDomain g p → expMap g p (t • v) ∈ K) :
    v ∈ expDomain g p := by
  by_cases hv0 : v = 0
  · subst hv0
    exact zero_mem_expDomain g p
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x w₁ w₂; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ,ℂ) M
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
    intro x w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  set c : ℝ := Real.sqrt (g.inner p v v) with hc_def
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hinner_nonneg : 0 ≤ g.inner p v v := (g.pos p v hv0).le
  obtain ⟨η, δ, hδ, hη_zero, _hη_cont_zero, hη_deriv, hη_mdiff, _hη_src, hη_geo⟩ :=
    exists_isGeodesicOn_Ioo_at_velocity (I := 𝓘(ℝ,ℂ)) g p v
  have hη_cont : ContinuousOn η (Set.Ioo (-δ) δ) := fun t ht =>
    (hη_mdiff t ht).continuousAt.continuousWithinAt
  have hη_speed :
      (g.inner (η 0)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 1) ≤ c ^ 2 := by
    have hc_sq : c ^ 2 = (g.inner (η 0)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 1)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 1) := by
      rw [hc_def, Real.sq_sqrt hinner_nonneg, hη_zero]
      exact (congrArg (fun w : TangentSpace 𝓘(ℝ,ℂ) p => g.inner p w w) hη_deriv).symm
    exact hc_sq.symm.le
  have hendpoint : ∀ (γ : ℝ → M) (b : ℝ), 0 < b → b ≤ 1 →
      IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ (Set.Ioo (-δ) b) →
      ContinuousOn γ (Set.Ioo (-δ) b) →
      (∀ t < δ, t < b → γ t = η t) →
      HasEndpointContinuation (I := 𝓘(ℝ,ℂ)) g γ b := by
    intro γ b hb hb1 hγ hγ_cont hagree
    have hγ_smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Set.Ioo (-δ) b) :=
      isGeodesicOn_contMDiffOn_one (I := 𝓘(ℝ,ℂ)) g isOpen_Ioo hγ hγ_cont
    have hγ_eq_η : γ =ᶠ[𝓝 0] η := by
      filter_upwards [Iio_mem_nhds hδ, Iio_mem_nhds hb] with t htδ htb
      exact hagree t htδ htb
    have hγ_zero : γ 0 = p := hγ_eq_η.eq_of_nhds.trans hη_zero
    have hγ_zero_seed : γ 0 = η 0 := hγ_eq_η.eq_of_nhds
    have hγ_deriv_seed : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 :=
      hγ_eq_η.mfderiv_eq
    have hγ_vel0 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ 0 (1:ℝ) : ℂ) = (v : ℂ) := by
      rw [hγ_deriv_seed]; exact hη_deriv
    have hSpeedSq : ∀ s ∈ Set.Ioo (-δ) b,
        (g.inner (γ s)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1) ≤ c ^ 2 := by
      intro s hs
      have hIcc : Set.Icc (min 0 s) (max 0 s) ⊆ Set.Ioo (-δ) b := by
        intro t ht
        exact ⟨lt_of_lt_of_le (lt_min (by linarith) hs.1) ht.1,
          lt_of_le_of_lt ht.2 (max_lt hb hs.2)⟩
      have hconst := isGeodesicOn_speedSq_const (I := 𝓘(ℝ,ℂ)) g isOpen_Ioo hγ hγ_smooth hIcc
      rw [← hconst, hγ_zero_seed, hγ_deriv_seed]
      exact hη_speed
    have hSpeedBound : ∀ s ∈ Set.Ioo (-δ) b,
        ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1:ℝ)‖ₑ ≤ ENNReal.ofReal c := by
      intro s hs
      rw [hEnorm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        Real.sqrt ((g.inner (γ s)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s 1)) ≤ Real.sqrt (c ^ 2) :=
          Real.sqrt_le_sqrt (hSpeedSq s hs)
        _ = c := Real.sqrt_sq hc_nonneg
    have hlift0 : velocityLift (I := 𝓘(ℝ,ℂ)) γ 0 = (⟨p, v⟩ : TangentBundle 𝓘(ℝ,ℂ) M) := by
      apply TotalSpace.ext hγ_zero
      exact heq_of_eq hγ_vel0
    have hinit : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) g γ (Set.Ioo (-δ) b) p v :=
      ⟨velocityLift (I := 𝓘(ℝ,ℂ)) γ, DifferentialGeometry.velocityLift_proj (I := 𝓘(ℝ,ℂ)) γ,
        hlift0, isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g isOpen_Ioo hγ hγ_cont⟩
    have hγK : ∀ᶠ t in 𝓝[<] b, γ t ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      have htJ : t ∈ Set.Ioo (-δ) b := ⟨by linarith [ht.1], ht.2⟩
      have h0J : (0:ℝ) ∈ Set.Ioo (-δ) b := ⟨by linarith, hb⟩
      have ht_dom : t • v ∈ expDomain g p :=
        smul_mem_expDomain_iff.mpr ⟨γ, Set.Ioo (-δ) b, isOpen_Ioo, isPreconnected_Ioo, h0J, htJ,
          hinit⟩
      have heq : expMap g p (t • v) = γ t :=
        (expMap_smul g p v t).trans
          (maximalGeodesic_eqOn g isOpen_Ioo isPreconnected_Ioo h0J hinit htJ)
      rw [← heq]
      exact stay t ⟨ht.1, ht.2.trans_le hb1⟩ ht_dom
    exact endpointCont_compact (I := 𝓘(ℝ,ℂ)) g (by linarith) hc_nonneg hγ_smooth
      hSpeedBound hSpeedSq hγ hK hγK
  obtain ⟨γ, hγ_geo, hγ_cont, hagree⟩ := isGeodesicOn_Ioo_of_endpointContinuation (I := 𝓘(ℝ,ℂ)) g
    (a₀ := -δ) (b₀ := δ) (B := 1) (by linarith) hδ hη_geo hη_cont
    (fun γ b hb hb1 => hendpoint γ b hb hb1.le)
  have hcont1 := hendpoint γ 1 zero_lt_one le_rfl hγ_geo hγ_cont hagree
  obtain ⟨γ', b', hb'1, hγ'_geo, hγ'_cont, hγ'_agree⟩ :=
    isGeodesicOn_Ioo_extend (I := 𝓘(ℝ,ℂ)) g (by linarith : -δ < (1:ℝ)) hγ_geo hγ_cont hcont1
  have hγ'_eq_η : γ' =ᶠ[𝓝 0] η := by
    filter_upwards [Iio_mem_nhds hδ, Iio_mem_nhds zero_lt_one] with t htδ ht1
    exact (hγ'_agree t ht1).trans (hagree t htδ ht1)
  have hγ'_zero : γ' 0 = p := hγ'_eq_η.eq_of_nhds.trans hη_zero
  have hγ'_vel0 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ' 0 (1:ℝ) : ℂ) = (v : ℂ) := by
    rw [hγ'_eq_η.mfderiv_eq]; exact hη_deriv
  have hlift0 : velocityLift (I := 𝓘(ℝ,ℂ)) γ' 0 = (⟨p, v⟩ : TangentBundle 𝓘(ℝ,ℂ) M) := by
    apply TotalSpace.ext hγ'_zero
    exact heq_of_eq hγ'_vel0
  have hinit : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) g γ' (Set.Ioo (-δ) b') p v :=
    ⟨velocityLift (I := 𝓘(ℝ,ℂ)) γ', DifferentialGeometry.velocityLift_proj (I := 𝓘(ℝ,ℂ)) γ',
      hlift0, isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g isOpen_Ioo hγ'_geo hγ'_cont⟩
  rw [mem_expDomain_iff]
  exact ⟨γ', Set.Ioo (-δ) b', isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, zero_lt_one.trans hb'1⟩, ⟨by linarith, hb'1⟩, hinit⟩

/-- **Limit of radial geodesics staying in a compact set `K`.** If `vs n → v₀` and each radial
segment `t ↦ framedExpMap g p (t • vs n)` (`t ∈ [0, 1]`) stays in a compact set `K`, then `v₀`
lies in `expDomain g p` and its radial segment stays in `K`. -/
theorem disk_cut_free_local_mem_expDomain_of_tendsto_in_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {K : Set M} (hK : IsCompact K)
    {vs : ℕ → ℂ} {v₀ : ℂ} (lim : Tendsto vs atTop (𝓝 v₀))
    (inK : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, framedExpMap g p (t • vs n) ∈ K) :
    normalFrame g p v₀ ∈ expDomain g p ∧ ∀ t ∈ Icc (0:ℝ) 1, framedExpMap g p (t • v₀) ∈ K := by
  have stayAt : ∀ t ∈ Icc (0:ℝ) 1, normalFrame g p (t • v₀) ∈ expDomain g p →
      framedExpMap g p (t • v₀) ∈ K := by
    intro t ht hdom
    have tlim : Tendsto (fun n => t • vs n) atTop (𝓝 (t • v₀)) :=
      (continuous_const_smul t).continuousAt.tendsto.comp lim
    have imgLim : Tendsto (fun n => framedExpMap g p (t • vs n)) atTop
        (𝓝 (framedExpMap g p (t • v₀))) :=
      (disk_cut_free_local_continuousAt g p hdom).tendsto.comp tlim
    exact hK.isClosed.mem_of_tendsto imgLim (Eventually.of_forall fun n => inK n t ht)
  have hdom₀ : normalFrame g p v₀ ∈ expDomain g p := by
    refine disk_cut_free_local_mem_expDomain_of_compact g p hK (normalFrame g p v₀) ?_
    intro t ht htv
    have htv' : normalFrame g p (t • v₀) ∈ expDomain g p := by rw [map_smul]; exact htv
    simpa only [framedExpMap_apply, map_smul] using stayAt t ⟨ht.1.le, ht.2.le⟩ htv'
  exact ⟨hdom₀, fun t ht => stayAt t ht (disk_cut_free_local_smul_mem g p hdom₀ ht)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_local_diffeo_expDomain
#print axioms TwoAxisHelicoid.disk_cut_free_local_dist_le
#print axioms TwoAxisHelicoid.disk_cut_free_local_min_smul
#print axioms TwoAxisHelicoid.disk_cut_free_local_not_min_beyond
#print axioms TwoAxisHelicoid.disk_cut_free_local_not_min_of_gt
#print axioms TwoAxisHelicoid.disk_cut_free_local_mem_expDomain_of_compact
#print axioms TwoAxisHelicoid.disk_cut_free_local_mem_expDomain_of_tendsto_in_compact
