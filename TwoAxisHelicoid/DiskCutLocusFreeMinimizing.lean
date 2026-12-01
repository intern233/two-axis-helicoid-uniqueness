import TwoAxisHelicoid.NormalIntrinsicBallInjective

/-!
# Minimizing exponential parameters on a surface with `K ≤ 0`

Let `E = exp_p ∘ (orthonormal frame) : ℂ → M` be the framed exponential map of a surface with
nonpositive curvature whose closed intrinsic ball `B̄_R(p)` is compact. A parameter `z` is
*minimizing* (`DiskCutFreeMinimizing g p z`) when `d(p, E z) = |z|`, i.e. the radial geodesic to
`E z` realizes the intrinsic distance. This file collects the elementary cut-locus facts used by
the proof that a topological disk `B_r(p)` avoids the cut locus (TwoAxisHelicoid/DiskCutLocusFreeLocal):

* `disk_cut_free_min_smul`: minimizing parameters are closed under `z ↦ s • z`, `s ∈ [0, 1]`;
* `disk_cut_free_min_of_tendsto`: the minimizing condition is closed on `D_R`;
* `disk_cut_free_exists_min`: every point of `B_R(p)` has a minimizing parameter;
* `disk_cut_free_locally_injective`, `disk_cut_free_small_min`: `E` is locally injective on
  `D_R` (no conjugate points) and every short parameter is minimizing;
* `disk_cut_free_second_preimage`: a parameter at which the radial geodesic stops minimizing has
  a second minimizing parameter with the same image (no conjugate points);
* `disk_cut_free_pair_of_not_injOn`: if `E` is not injective on `D_r`, `r ≤ R`, some point of
  `B_r(p)` has two distinct minimizing parameters.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The exponential parameter `z` is minimizing: `d(p, exp_p z) = |z|`. -/
def DiskCutFreeMinimizing (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (z : ℂ) : Prop :=
  riemannianEDistOf g p (framedExpMap g p z) = ENNReal.ofReal ‖z‖

theorem disk_cut_free_min_norm_eq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {a b : ℂ}
    (same : framedExpMap g p a = framedExpMap g p b)
    (ha : DiskCutFreeMinimizing g p a) (hb : DiskCutFreeMinimizing g p b) : ‖a‖ = ‖b‖ := by
  unfold DiskCutFreeMinimizing at ha hb
  rw [same, hb] at ha
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp ha.symm

variable [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] in
theorem disk_cut_free_exp_zero (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) :
    framedExpMap g p 0 = p := by
  simp only [framedExpMap_apply, map_zero, expMap_zero]

omit [T2Space M] [SigmaCompactSpace M] in
theorem disk_cut_free_min_zero (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) :
    DiskCutFreeMinimizing g p 0 := by
  unfold DiskCutFreeMinimizing
  rw [disk_cut_free_exp_zero, riemannianEDistOf_self, norm_zero, ENNReal.ofReal_zero]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
theorem disk_cut_free_domain (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : normalFrame g p z ∈ expDomain g p :=
  framed_exp_domain_of_compact_distance_ball g p compact hz

/-- `E` is a local diffeomorphism on `D_R` (no conjugate points). -/
theorem disk_cut_free_local_diffeo (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) (ball (0:ℂ) R) :=
  (finite_exponential_metric_data g p isOpen_ball
    (fun _ hz => disk_cut_free_domain g p compact hz) nonpositive).2.2.2.2

theorem disk_cut_free_continuousAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ContinuousAt (framedExpMap g p) z :=
  (contMDiffAt_framedExpMap g p (disk_cut_free_domain g p compact hz)).continuousAt

theorem disk_cut_free_continuousOn (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R}) :
    ContinuousOn (framedExpMap g p) (ball (0:ℂ) R) :=
  fun _ hz => (disk_cut_free_continuousAt g p compact hz).continuousWithinAt

theorem disk_cut_free_dist_le (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    riemannianEDistOf g p (framedExpMap g p z) ≤ ENNReal.ofReal ‖z‖ :=
  finite_exponential_distance_le_norm g p (fun _ hw => disk_cut_free_domain g p compact hw) hz

/-- The intrinsic distance between two points of one radial geodesic is at most their parameter
distance. -/
theorem disk_cut_free_segment_dist (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    riemannianEDistOf g (framedExpMap g p (a • z)) (framedExpMap g p (b • z)) ≤
      ENNReal.ofReal ((b - a) * ‖z‖) := by
  let γ := fun t : ℝ => framedExpMap g p (t • z)
  have domainCurve (t : ℝ) (ht : t ∈ Icc a b) : normalFrame g p (t • z) ∈ expDomain g p :=
    disk_cut_free_domain g p compact
      (smul_mem_centered_ball_of_mem_unit_interval hz ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc a b) := by
    intro t ht
    have linear : ContDiffAt ℝ ∞ (fun s : ℝ => s • z) t := contDiffAt_id.smul contDiffAt_const
    have smoothAt : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t :=
      (contMDiffAt_framedExpMap g p (domainCurve t ht)).comp
        (f := fun s : ℝ => s • z) t linear.contMDiffAt
    exact (smoothAt.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contMDiffWithinAt
  have length := riemannianCurveELength_le g (C := ⟨‖z‖,norm_nonneg z⟩) (a := a) (b := b)
    (fun t ht => (finite_exponential_radial_speed g p (domainCurve t ht)).le)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) (γ a) (γ b) ≤ _
  have distance := riemannianEDist_le_pathELength smooth rfl rfl hab
  rw [←riemannianCurveELength_eq_pathELength] at distance
  apply distance.trans (length.trans_eq ?_)
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨‖z‖,norm_nonneg z⟩)).symm

/-- Minimizing parameters are closed under shrinking along the ray. -/
theorem disk_cut_free_min_smul (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (hmin : DiskCutFreeMinimizing g p z)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : DiskCutFreeMinimizing g p (s • z) := by
  have hsz : s • z ∈ ball (0:ℂ) R := smul_mem_centered_ball_of_mem_unit_interval hz hs
  have norm_sz : ‖s • z‖ = s * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have segment := disk_cut_free_segment_dist g p compact hz hs.1 hs.2 le_rfl
  rw [one_smul] at segment
  have tri := riemannianEDistOf_triangle g p (framedExpMap g p (s • z)) (framedExpMap g p z)
  unfold DiskCutFreeMinimizing at hmin ⊢
  apply le_antisymm (disk_cut_free_dist_le g p compact hsz)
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

variable [PreconnectedSpace M]

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The intrinsic distance from `p` is continuous. -/
theorem disk_cut_free_dist_continuous (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) :
    Continuous fun x : M => riemannianEDistOf g p x := by
  let := intrinsicSurfaceMetric g
  have same : (fun x : M => riemannianEDistOf g p x) = fun x => edist p x :=
    funext fun x => (intrinsicSurfaceMetric_edist g p x).symm
  rw [same]
  exact continuous_const.edist continuous_id

/-- The minimizing condition is closed on `D_R`. -/
theorem disk_cut_free_min_of_tendsto (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {ι : Type*} {l : Filter ι} [l.NeBot] {zs : ι → ℂ} {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (lim : Tendsto zs l (𝓝 z)) (hmin : ∀ᶠ i in l, DiskCutFreeMinimizing g p (zs i)) :
    DiskCutFreeMinimizing g p z := by
  have left : Tendsto (fun i => riemannianEDistOf g p (framedExpMap g p (zs i))) l
      (𝓝 (riemannianEDistOf g p (framedExpMap g p z))) :=
    ((disk_cut_free_dist_continuous g p).continuousAt.comp
      (disk_cut_free_continuousAt g p compact hz)).tendsto.comp lim
  have right : Tendsto (fun i => ENNReal.ofReal ‖zs i‖) l (𝓝 (ENNReal.ofReal ‖z‖)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (continuous_norm.tendsto z |>.comp lim)
  exact tendsto_nhds_unique (left.congr' (hmin.mono fun _ h => h)) right

omit [PreconnectedSpace M] in
/-- `E` is injective near every point of `D_R`. -/
theorem disk_cut_free_locally_injective (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ∃ U ∈ 𝓝 z, InjOn (framedExpMap g p) U := by
  have h := disk_cut_free_local_diffeo g p compact nonpositive ⟨z, hz⟩
  refine ⟨h.localInverse.target, h.localInverse.open_target.mem_nhds h.localInverse_mem_target,
    fun a ha b hb same => ?_⟩
  have key := congrArg h.localInverse same
  rwa [h.localInverse_left_inv ha, h.localInverse_left_inv hb] at key

omit [PreconnectedSpace M] in
/-- Short parameters are minimizing, and `E` is injective on a small disk. -/
theorem disk_cut_free_small_min (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) (hR : 0 < R) :
    ∃ ε > 0, ε ≤ R ∧ InjOn (framedExpMap g p) (ball (0:ℂ) ε) ∧
      ∀ z ∈ ball (0:ℂ) ε, DiskCutFreeMinimizing g p z := by
  obtain ⟨U, hU, inj⟩ := disk_cut_free_locally_injective g p compact nonpositive
    (mem_ball_self hR)
  obtain ⟨ε₀, ε₀pos, sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min ε₀ R, lt_min ε₀pos hR, min_le_right _ _,
    inj.mono ((ball_subset_ball (min_le_left _ _)).trans sub), ?_⟩
  have normal := normal_intrinsic_ball_of_injOn g p compact nonpositive (min_le_right ε₀ R)
    (inj.mono ((ball_subset_ball (min_le_left _ _)).trans sub))
  exact fun z hz => normal.distance z hz

omit [PreconnectedSpace M] in
/-- Every point of `B_R(p)` has a minimizing parameter. -/
theorem disk_cut_free_exists_min (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {y : M} (hy : riemannianEDistOf g p y < ENNReal.ofReal R) :
    ∃ z ∈ ball (0:ℂ) R, framedExpMap g p z = y ∧ DiskCutFreeMinimizing g p z := by
  set δ := (riemannianEDistOf g p y).toReal with hδdef
  have fin : riemannianEDistOf g p y ≠ ⊤ := ne_top_of_lt hy
  have hδ : riemannianEDistOf g p y = ENNReal.ofReal δ := (ENNReal.ofReal_toReal fin).symm
  have δR : δ < R := by
    rw [hδ] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hy).1
  have δ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  set ρ := (δ + R) / 2 with hρ
  have δρ : δ < ρ := by rw [hρ]; linarith
  have ρR : ρ < R := by rw [hρ]; linarith
  have pre : ∀ ρ', δ < ρ' → ρ' ≤ R → ∃ z ∈ ball (0:ℂ) ρ', framedExpMap g p z = y :=
    fun ρ' h₁ h₂ => normal_intrinsic_ball_exists_preimage g p compact nonpositive h₂
      (by rw [hδ]; exact (ENNReal.ofReal_lt_ofReal_iff (δ0.trans_lt h₁)).mpr h₁)
  set S := closedBall (0:ℂ) ρ ∩ framedExpMap g p ⁻¹' {y} with hS
  have closedS : IsClosed S :=
    ((disk_cut_free_continuousOn g p compact).mono (closedBall_subset_ball ρR)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton
  have compactS : IsCompact S :=
    (isCompact_closedBall (0:ℂ) ρ).of_isClosed_subset closedS inter_subset_left
  obtain ⟨z₁, hz₁, hz₁y⟩ := pre ρ δρ ρR.le
  have neS : S.Nonempty := ⟨z₁, ball_subset_closedBall hz₁, hz₁y⟩
  obtain ⟨z₀, hz₀, minimal⟩ := compactS.exists_isMinOn neS continuous_norm.continuousOn
  have small : ‖z₀‖ ≤ δ := by
    by_contra big
    rw [not_le] at big
    obtain ⟨z', hz', hz'y⟩ := pre (min ρ ‖z₀‖) (lt_min δρ big) ((min_le_left _ _).trans ρR.le)
    have inS : z' ∈ S := ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz'), hz'y⟩
    have le := minimal inS
    have lt : ‖z'‖ < min ρ ‖z₀‖ := mem_ball_zero_iff.mp hz'
    have := lt.trans_le (min_le_right _ _)
    exact absurd le (not_le.mpr this)
  have z₀R : z₀ ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (small.trans_lt δR)
  refine ⟨z₀, z₀R, hz₀.2, ?_⟩
  unfold DiskCutFreeMinimizing
  rw [hz₀.2]
  apply le_antisymm
  · rw [← hz₀.2]
    exact disk_cut_free_dist_le g p compact z₀R
  · rw [hδ]
    exact ENNReal.ofReal_le_ofReal small

/-- **A cut point has a second minimizing parameter.** If the radial geodesic through a
minimizing parameter `z` stops minimizing immediately after `z`, some other minimizing parameter
has the same image (otherwise `E` would fail to be locally injective at `z`). -/
theorem disk_cut_free_second_preimage (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (hcut : ∀ᶠ t in 𝓝[>] (1:ℝ), ¬ DiskCutFreeMinimizing g p (t • z)) :
    ∃ w ∈ ball (0:ℂ) R, w ≠ z ∧ framedExpMap g p w = framedExpMap g p z ∧
      DiskCutFreeMinimizing g p w := by
  have lineCont : Continuous fun t : ℝ => t • z := continuous_id.smul continuous_const
  have inBall : ∀ᶠ t in 𝓝 (1:ℝ), t • z ∈ ball (0:ℂ) R :=
    lineCont.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact isOpen_ball.mem_nhds hz)
  have both : ∀ᶠ t in 𝓝[>] (1:ℝ), ¬ DiskCutFreeMinimizing g p (t • z) ∧
      t • z ∈ ball (0:ℂ) R :=
    hcut.and (nhdsWithin_le_nhds inBall)
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp both
  let t : ℕ → ℝ := fun n => 1 + ε / (n + 2)
  have tgt (n : ℕ) : 1 < t n := by
    have : 0 < ε / ((n:ℝ) + 2) := div_pos εpos (by positivity)
    simp only [t]; linarith
  have tclose (n : ℕ) : t n ∈ ball (1:ℝ) ε := by
    rw [mem_ball, Real.dist_eq]
    have pos : 0 < ε / ((n:ℝ) + 2) := div_pos εpos (by positivity)
    have lt : ε / ((n:ℝ) + 2) < ε := div_lt_self εpos (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [t, add_sub_cancel_left, abs_of_pos pos]
    exact lt
  have prop (n : ℕ) := hε ⟨tclose n, tgt n⟩
  have tlim : Tendsto t atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => ε / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_const_div_atTop_nhds_zero_nat ε
      have shift := (tendsto_add_atTop_iff_nat 2).mpr h
      refine shift.congr fun n => ?_
      push_cast
      ring
    simpa [t] using (tendsto_const_nhds (x := (1:ℝ))).add this
  have tnorm (n : ℕ) : ‖t n • z‖ = t n * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans (tgt n))]
  have strict (n : ℕ) : riemannianEDistOf g p (framedExpMap g p (t n • z)) <
      ENNReal.ofReal (t n * ‖z‖) := by
    rw [← tnorm]
    exact lt_of_le_of_ne (disk_cut_free_dist_le g p compact (prop n).2) (prop n).1
  have below (n : ℕ) : riemannianEDistOf g p (framedExpMap g p (t n • z)) < ENNReal.ofReal R :=
    (disk_cut_free_dist_le g p compact (prop n).2).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _)
        (mem_ball_zero_iff.mp (prop n).2))).mpr (mem_ball_zero_iff.mp (prop n).2))
  choose w hwR hwE hwmin using fun n => disk_cut_free_exists_min g p compact nonpositive (below n)
  have wnorm (n : ℕ) : ‖w n‖ < t n * ‖z‖ := by
    have h := hwmin n
    unfold DiskCutFreeMinimizing at h
    have s := strict n
    rw [← hwE n, h] at s
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp s).1
  obtain ⟨w₀, -, φ, mono, lim⟩ := tendsto_subseq_of_bounded (isBounded_ball (x := (0:ℂ)) (r := R))
    hwR
  have tφ : Tendsto (t ∘ φ) atTop (𝓝 1) := tlim.comp mono.tendsto_atTop
  have w₀norm : ‖w₀‖ ≤ ‖z‖ := by
    have upper : Tendsto (fun n => t (φ n) * ‖z‖) atTop (𝓝 (1 * ‖z‖)) :=
      tφ.mul_const _
    rw [one_mul] at upper
    exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto w₀).comp lim) upper
      (Eventually.of_forall fun n => (wnorm (φ n)).le)
  have w₀R : w₀ ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (w₀norm.trans_lt (mem_ball_zero_iff.mp hz))
  have imageLim : Tendsto (fun n => framedExpMap g p (w (φ n))) atTop
      (𝓝 (framedExpMap g p w₀)) :=
    (disk_cut_free_continuousAt g p compact w₀R).tendsto.comp lim
  have lineLim : Tendsto (fun n => t (φ n) • z) atTop (𝓝 z) := by
    have h := (lineCont.tendsto 1).comp tφ
    rw [one_smul] at h
    exact h
  have imageLim' : Tendsto (fun n => framedExpMap g p (w (φ n))) atTop
      (𝓝 (framedExpMap g p z)) := by
    have h := (disk_cut_free_continuousAt g p compact hz).tendsto.comp lineLim
    exact h.congr fun n => (hwE (φ n)).symm
  have same : framedExpMap g p w₀ = framedExpMap g p z := tendsto_nhds_unique imageLim imageLim'
  have minw₀ : DiskCutFreeMinimizing g p w₀ :=
    disk_cut_free_min_of_tendsto g p compact w₀R lim (Eventually.of_forall fun n => hwmin (φ n))
  refine ⟨w₀, w₀R, ?_, same, minw₀⟩
  intro eq
  rw [eq] at lim
  obtain ⟨U, hU, inj⟩ := disk_cut_free_locally_injective g p compact nonpositive hz
  obtain ⟨n, hn₁, hn₂⟩ := ((lim.eventually hU).and (lineLim.eventually hU)).exists
  have := inj hn₁ hn₂ (hwE (φ n))
  have normEq := congrArg norm this
  rw [tnorm] at normEq
  exact absurd normEq (ne_of_lt (wnorm (φ n)))

/-- **Two minimizing parameters.** If `E` is not injective on `D_r`, `r ≤ R`, some point of
`B_r(p)` has two distinct minimizing parameters in `D_r`. -/
theorem disk_cut_free_pair_of_not_injOn (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {r R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) (hrR : r ≤ R)
    (notInj : ¬ InjOn (framedExpMap g p) (ball (0:ℂ) r)) :
    ∃ a b : ℂ, a ∈ ball (0:ℂ) r ∧ b ∈ ball (0:ℂ) r ∧ a ≠ b ∧
      framedExpMap g p a = framedExpMap g p b ∧
      DiskCutFreeMinimizing g p a ∧ DiskCutFreeMinimizing g p b := by
  simp only [InjOn, not_forall] at notInj
  obtain ⟨z₁, hz₁, z₂, hz₂, same, ne⟩ := notInj
  have z₁R : z₁ ∈ ball (0:ℂ) R := ball_subset_ball hrR hz₁
  have z₂R : z₂ ∈ ball (0:ℂ) R := ball_subset_ball hrR hz₂
  have rpos : 0 < r := lt_of_le_of_lt (norm_nonneg z₁) (mem_ball_zero_iff.mp hz₁)
  have Rpos : 0 < R := rpos.trans_le hrR
  set y := framedExpMap g p z₁ with hy
  have dy : riemannianEDistOf g p y < ENNReal.ofReal R :=
    (disk_cut_free_dist_le g p compact z₁R).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff Rpos).mpr (mem_ball_zero_iff.mp z₁R))
  obtain ⟨m, mR, my, mmin⟩ := disk_cut_free_exists_min g p compact nonpositive dy
  -- `m` is no longer than any parameter of `y`
  have mshort (z : ℂ) (hzR : z ∈ ball (0:ℂ) R) (hzy : framedExpMap g p z = y) : ‖m‖ ≤ ‖z‖ := by
    have h := disk_cut_free_dist_le g p compact hzR
    rw [hzy] at h
    unfold DiskCutFreeMinimizing at mmin
    rw [← my, mmin] at h
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg z)).mp h
  -- one of the two parameters differs from `m`
  obtain ⟨z, hzr, hzy, hzm⟩ : ∃ z ∈ ball (0:ℂ) r, framedExpMap g p z = y ∧ z ≠ m := by
    by_cases h : z₁ = m
    · exact ⟨z₂, hz₂, same.symm, fun e => ne (h.trans e.symm)⟩
    · exact ⟨z₁, hz₁, rfl, h⟩
  have zR : z ∈ ball (0:ℂ) R := ball_subset_ball hrR hzr
  have mr : m ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr ((mshort z zR hzy).trans_lt
    (mem_ball_zero_iff.mp hzr))
  by_cases hzmin : DiskCutFreeMinimizing g p z
  · exact ⟨z, m, hzr, mr, hzm, hzy.trans my.symm, hzmin, mmin⟩
  · -- the last minimizing point of the ray through `z`
    set A := {s : ℝ | s ∈ Icc (0:ℝ) 1 ∧ DiskCutFreeMinimizing g p (s • z)} with hA
    have lineCont : Continuous fun s : ℝ => s • z := continuous_id.smul continuous_const
    have closedA : IsClosed A := by
      refine isClosed_of_closure_subset fun s hs => ?_
      have hsI : s ∈ Icc (0:ℝ) 1 := isClosed_Icc.closure_subset (closure_mono (fun _ h => h.1) hs)
      obtain ⟨seq, mem, lim⟩ := mem_closure_iff_seq_limit.mp hs
      exact ⟨hsI, disk_cut_free_min_of_tendsto g p compact
        (smul_mem_centered_ball_of_mem_unit_interval zR hsI)
        ((lineCont.tendsto s).comp lim) (Eventually.of_forall fun n => (mem n).2)⟩
    have boundedA : BddAbove A := ⟨1, fun s hs => hs.1.2⟩
    have zeroA : (0:ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by rw [zero_smul]; exact disk_cut_free_min_zero g p⟩
    set s₀ := sSup A with hs₀
    have s₀A : s₀ ∈ A := closedA.csSup_mem ⟨0, zeroA⟩ boundedA
    have s₀lt : s₀ < 1 := by
      refine lt_of_le_of_ne s₀A.1.2 fun e => hzmin ?_
      have h := s₀A.2
      rwa [e, one_smul] at h
    obtain ⟨ε, εpos, -, -, small⟩ := disk_cut_free_small_min g p compact nonpositive Rpos
    have s₀pos : 0 < s₀ := by
      have znz : z ≠ 0 := fun h => hzmin (by rw [h]; exact disk_cut_free_min_zero g p)
      have znorm : 0 < ‖z‖ := norm_pos_iff.mpr znz
      have znorm' : ‖z‖ ≠ 0 := znorm.ne'
      set s₁ := min (1/2) (ε / (2 * ‖z‖)) with hs₁
      have s₁pos : 0 < s₁ := lt_min (by norm_num) (div_pos εpos (by positivity))
      have s₁A : s₁ ∈ A := by
        refine ⟨⟨s₁pos.le, (min_le_left _ _).trans (by norm_num)⟩, small _ ?_⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos s₁pos]
        calc s₁ * ‖z‖ ≤ ε / (2 * ‖z‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)
          _ = ε / 2 := by field_simp
          _ < ε := by linarith
      exact s₁pos.trans_le (le_csSup boundedA s₁A)
    set z₀ := s₀ • z with hz₀
    have z₀R : z₀ ∈ ball (0:ℂ) R := smul_mem_centered_ball_of_mem_unit_interval zR s₀A.1
    have cut : ∀ᶠ t in 𝓝[>] (1:ℝ), ¬ DiskCutFreeMinimizing g p (t • z₀) := by
      have near : ∀ᶠ t in 𝓝 (1:ℝ), t * s₀ < 1 := by
        have h : Tendsto (fun t : ℝ => t * s₀) (𝓝 1) (𝓝 (1 * s₀)) :=
          (continuous_id.mul continuous_const).tendsto 1
        rw [one_mul] at h
        exact h.eventually (gt_mem_nhds s₀lt)
      filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with t ht ht1
      intro hmin
      rw [hz₀, smul_smul] at hmin
      have mem : t * s₀ ∈ A := ⟨⟨(mul_pos (zero_lt_one.trans ht1) s₀pos).le, ht.le⟩, hmin⟩
      have := le_csSup boundedA mem
      rw [← hs₀] at this
      have : 1 * s₀ < t * s₀ := mul_lt_mul_of_pos_right ht1 s₀pos
      linarith
    obtain ⟨w, wR, wne, wsame, wmin⟩ :=
      disk_cut_free_second_preimage g p compact nonpositive z₀R cut
    have wnorm : ‖w‖ = ‖z₀‖ := disk_cut_free_min_norm_eq g p wsame wmin s₀A.2
    have z₀r : z₀ ∈ ball (0:ℂ) r := smul_mem_centered_ball_of_mem_unit_interval hzr s₀A.1
    have wr : w ∈ ball (0:ℂ) r := by
      rw [mem_ball_zero_iff, wnorm]; exact mem_ball_zero_iff.mp z₀r
    exact ⟨z₀, w, z₀r, wr, wne.symm, wsame.symm, s₀A.2, wmin⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_min_smul
#print axioms TwoAxisHelicoid.disk_cut_free_min_of_tendsto
#print axioms TwoAxisHelicoid.disk_cut_free_exists_min
#print axioms TwoAxisHelicoid.disk_cut_free_small_min
#print axioms TwoAxisHelicoid.disk_cut_free_second_preimage
#print axioms TwoAxisHelicoid.disk_cut_free_pair_of_not_injOn
