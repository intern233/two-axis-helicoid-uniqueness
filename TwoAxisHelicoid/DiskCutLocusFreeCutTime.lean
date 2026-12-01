import TwoAxisHelicoid.DiskCutLocusFreeCorner

/-!
# The cut time of the exponential map on a surface with `K ≤ 0`

For a direction `θ` let `τ θ ∈ (0, ρ]` be the last time `t ≤ ρ` at which the radial geodesic
`t ↦ exp_p (t e^{iθ})` is minimizing (`diskCutFreeCutTime g p ρ θ`), for a fixed `ρ` smaller than
the radius `R` of a compact closed intrinsic ball `B̄_R(p)`. On a surface with nonpositive
curvature:

* `disk_cut_free_cutTime_min`, `disk_cut_free_cutTime_pos`, `disk_cut_free_cutTime_not_min`:
  the geodesic minimizes exactly up to `τ θ`, and `τ θ > 0`;
* `disk_cut_free_cutTime_continuous`: `τ` is continuous (a cut point has a second minimizing
  geodesic, and two minimizing geodesics stop minimizing at their common end);
* `disk_cut_free_cut_point_not_interior`: a cut point `exp_p (τ θ e^{iθ})` with `τ θ < ρ` is not an
  interior point of any minimizing radial segment;
* `disk_cut_free_cutTime_eq_of_pair`: at a point reached by two distinct minimizing geodesics the
  cut time is their common length.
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

/-- The unit vector of angle `θ`. -/
def diskCutFreeDir (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem disk_cut_free_dir_norm (θ : ℝ) : ‖diskCutFreeDir θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

theorem disk_cut_free_dir_continuous : Continuous diskCutFreeDir :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem disk_cut_free_smul_dir_norm {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖t • diskCutFreeDir θ‖ = t := by
  rw [norm_smul, disk_cut_free_dir_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]

theorem disk_cut_free_smul_dir_mem {R ρ : ℝ} (hρR : ρ < R) {t : ℝ} (ht : t ∈ Icc 0 ρ) (θ : ℝ) :
    t • diskCutFreeDir θ ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, disk_cut_free_smul_dir_norm ht.1]
  exact ht.2.trans_lt hρR

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- The cut time in direction `θ`, capped at `ρ`. -/
def diskCutFreeCutTime (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (ρ θ : ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)}

section CutTime

variable (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R ρ : ℝ}
  (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
  (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
include compact

theorem disk_cut_free_cutSet_closed (hρR : ρ < R) (θ : ℝ) :
    IsClosed {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} := by
  refine isClosed_of_closure_subset fun t ht => ?_
  have htI : t ∈ Icc 0 ρ := isClosed_Icc.closure_subset (closure_mono (fun _ h => h.1) ht)
  obtain ⟨seq, mem, lim⟩ := mem_closure_iff_seq_limit.mp ht
  have line : Continuous fun s : ℝ => s • diskCutFreeDir θ := continuous_id.smul continuous_const
  exact ⟨htI, disk_cut_free_min_of_tendsto g p compact (disk_cut_free_smul_dir_mem hρR htI θ)
    ((line.tendsto t).comp lim) (Eventually.of_forall fun n => (mem n).2)⟩

theorem disk_cut_free_cutTime_mem (hρ : 0 ≤ ρ) (hρR : ρ < R) (θ : ℝ) :
    diskCutFreeCutTime g p ρ θ ∈ Icc 0 ρ ∧
      DiskCutFreeMinimizing g p (diskCutFreeCutTime g p ρ θ • diskCutFreeDir θ) := by
  have ne : {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)}.Nonempty :=
    ⟨0, ⟨le_rfl, hρ⟩, by rw [zero_smul]; exact disk_cut_free_min_zero g p⟩
  have bdd : BddAbove {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} :=
    ⟨ρ, fun t ht => ht.1.2⟩
  exact (disk_cut_free_cutSet_closed g p compact hρR θ).csSup_mem ne bdd

theorem disk_cut_free_cutTime_min (hρ : 0 ≤ ρ) (hρR : ρ < R) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (diskCutFreeCutTime g p ρ θ)) :
    DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) := by
  obtain ⟨memτ, minτ⟩ := disk_cut_free_cutTime_mem g p compact hρ hρR θ
  set τ := diskCutFreeCutTime g p ρ θ with hτ
  rcases eq_or_lt_of_le ht.1 with zero | pos
  · rw [← zero, zero_smul]; exact disk_cut_free_min_zero g p
  · have τpos : 0 < τ := pos.trans_le ht.2
    have h := disk_cut_free_min_smul g p compact (disk_cut_free_smul_dir_mem hρR memτ θ)
      minτ (s := t / τ) ⟨div_nonneg ht.1 τpos.le, (div_le_one τpos).mpr ht.2⟩
    rwa [smul_smul, div_mul_cancel₀ t τpos.ne'] at h

theorem disk_cut_free_cutTime_not_min (hρ : 0 ≤ ρ) (hρR : ρ < R) (θ : ℝ) {t : ℝ}
    (ht : diskCutFreeCutTime g p ρ θ < t) (htρ : t ≤ ρ) :
    ¬ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) := by
  intro hmin
  have bdd : BddAbove {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} :=
    ⟨ρ, fun t ht => ht.1.2⟩
  have nonneg := (disk_cut_free_cutTime_mem g p compact hρ hρR θ).1.1
  have := le_csSup bdd ⟨⟨nonneg.trans ht.le, htρ⟩, hmin⟩
  exact absurd this (not_le.mpr ht)

omit [PreconnectedSpace M] in
include nonpositive in
theorem disk_cut_free_cutTime_pos (hρ : 0 < ρ) (hρR : ρ < R) (θ : ℝ) :
    0 < diskCutFreeCutTime g p ρ θ := by
  obtain ⟨ε, εpos, -, -, small⟩ := disk_cut_free_small_min g p compact nonpositive (hρ.trans hρR)
  set t := min (ε / 2) ρ with ht
  have tpos : 0 < t := lt_min (by linarith) hρ
  have mem : t ∈ {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} := by
    refine ⟨⟨tpos.le, min_le_right _ _⟩, small _ ?_⟩
    rw [mem_ball_zero_iff, disk_cut_free_smul_dir_norm tpos.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  have bdd : BddAbove {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} :=
    ⟨ρ, fun t ht => ht.1.2⟩
  exact tpos.trans_le (le_csSup bdd mem)

/-- If the radial geodesic minimizes exactly up to `t₀ < ρ`, the cut time is `t₀`. -/
theorem disk_cut_free_cutTime_eq (hρ : 0 ≤ ρ) (hρR : ρ < R) (θ : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 ρ) (minimal : DiskCutFreeMinimizing g p (t₀ • diskCutFreeDir θ))
    (beyond : ∀ t, t₀ < t → t ≤ ρ → ¬ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)) :
    diskCutFreeCutTime g p ρ θ = t₀ := by
  have bdd : BddAbove {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} :=
    ⟨ρ, fun t ht => ht.1.2⟩
  apply le_antisymm
  · by_contra big
    rw [not_le] at big
    obtain ⟨memτ, minτ⟩ := disk_cut_free_cutTime_mem g p compact hρ hρR θ
    exact beyond _ big memτ.2 minτ
  · exact le_csSup bdd ⟨ht₀, minimal⟩

include nonpositive in
/-- **At a point with two minimizing parameters the cut time is their length.** -/
theorem disk_cut_free_cutTime_eq_of_pair (hρ : 0 ≤ ρ) (hρR : ρ < R) {θ t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 ρ) (pos : 0 < t₀) {b : ℂ} (hb : b ∈ ball (0:ℂ) R)
    (ne : t₀ • diskCutFreeDir θ ≠ b)
    (same : framedExpMap g p (t₀ • diskCutFreeDir θ) = framedExpMap g p b)
    (mina : DiskCutFreeMinimizing g p (t₀ • diskCutFreeDir θ))
    (minb : DiskCutFreeMinimizing g p b) :
    diskCutFreeCutTime g p ρ θ = t₀ := by
  refine disk_cut_free_cutTime_eq g p compact hρ hρR θ ht₀ mina fun t ht htρ => ?_
  have ha : t₀ • diskCutFreeDir θ ∈ ball (0:ℂ) R :=
    disk_cut_free_smul_dir_mem hρR ht₀ θ
  have key := disk_cut_free_not_min_of_gt g p compact nonpositive ha hb ne same mina minb
    (t := t / t₀) ((one_lt_div pos).mpr ht) (by
      rw [smul_smul, div_mul_cancel₀ t pos.ne']
      exact disk_cut_free_smul_dir_mem hρR ⟨pos.le.trans ht.le, htρ⟩ θ)
  rwa [smul_smul, div_mul_cancel₀ t pos.ne'] at key

include nonpositive in
/-- **A cut point is not an interior point of a minimizing segment.** -/
theorem disk_cut_free_cut_point_not_interior (hρ : 0 ≤ ρ) (hρR : ρ < R) {θ : ℝ}
    (cut : diskCutFreeCutTime g p ρ θ < ρ) {v : ℂ} (hv : v ∈ ball (0:ℂ) R)
    (minv : DiskCutFreeMinimizing g p v) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    framedExpMap g p (s • v) ≠
      framedExpMap g p (diskCutFreeCutTime g p ρ θ • diskCutFreeDir θ) := by
  intro same
  obtain ⟨memτ, minτ⟩ := disk_cut_free_cutTime_mem g p compact hρ hρR θ
  set τ := diskCutFreeCutTime g p ρ θ with hτ
  have hsv : s • v ∈ ball (0:ℂ) R :=
    smul_mem_centered_ball_of_mem_unit_interval hv ⟨hs.1.le, hs.2.le⟩
  have minsv := disk_cut_free_min_smul g p compact hv minv ⟨hs.1.le, hs.2.le⟩
  have hu : τ • diskCutFreeDir θ ∈ ball (0:ℂ) R := disk_cut_free_smul_dir_mem hρR memτ θ
  by_cases eq : s • v = τ • diskCutFreeDir θ
  · -- then `v` lies further along the same ray and is minimizing
    have veq : v = (τ / s) • diskCutFreeDir θ := by
      calc v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
        _ = s⁻¹ • (τ • diskCutFreeDir θ) := by rw [eq]
        _ = (τ / s) • diskCutFreeDir θ := by rw [smul_smul, div_eq_inv_mul]
    have τpos : 0 < τ :=
      disk_cut_free_cutTime_pos g p compact nonpositive (lt_of_le_of_lt memτ.1 cut) hρR θ
    have bigger : τ < τ / s := by
      rw [lt_div_iff₀ hs.1]
      nlinarith [hs.2]
    set t := min (τ / s) ρ with ht
    have tρ : t ≤ ρ := min_le_right _ _
    have τt : τ < t := lt_min bigger cut
    have mint : DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) := by
      have tpos : 0 < τ / s := τpos.trans bigger
      have h := disk_cut_free_min_smul g p compact hv minv (s := t / (τ / s))
        ⟨div_nonneg (τpos.trans τt).le tpos.le, (div_le_one tpos).mpr (min_le_left _ _)⟩
      rwa [veq, smul_smul, div_mul_cancel₀ t tpos.ne'] at h
    exact disk_cut_free_cutTime_not_min g p compact hρ hρR θ τt tρ mint
  · have key := disk_cut_free_not_min_of_gt g p compact nonpositive hsv hu eq same minsv minτ
      (t := 1 / s) ((one_lt_div hs.1).mpr hs.2) (by
        rw [smul_smul, one_div, inv_mul_cancel₀ hs.1.ne', one_smul]; exact hv)
    rw [smul_smul, one_div, inv_mul_cancel₀ hs.1.ne', one_smul] at key
    exact key minv

include nonpositive in
/-- **The cut time is continuous.** -/
theorem disk_cut_free_cutTime_continuous (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    Continuous (diskCutFreeCutTime g p ρ) := by
  rw [continuous_iff_seqContinuous]
  intro θs θ₀ lim
  set τ := diskCutFreeCutTime g p ρ with hτ
  have bdd (θ : ℝ) : BddAbove {t : ℝ | t ∈ Icc 0 ρ ∧ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} :=
    ⟨ρ, fun t ht => ht.1.2⟩
  have pointCont : Continuous fun q : ℝ × ℝ => q.1 • diskCutFreeDir q.2 :=
    continuous_fst.smul (disk_cut_free_dir_continuous.comp continuous_snd)
  -- a limit of minimizing cut parameters is minimizing
  have limitMin {ψ : ℕ → ℝ} {T : ℝ} (hψ : Tendsto ψ atTop (𝓝 θ₀)) (ts : ℕ → ℝ)
      (hts : Tendsto ts atTop (𝓝 T)) (hT : T ∈ Icc 0 ρ)
      (hmin : ∀ n, DiskCutFreeMinimizing g p (ts n • diskCutFreeDir (ψ n))) :
      DiskCutFreeMinimizing g p (T • diskCutFreeDir θ₀) :=
    disk_cut_free_min_of_tendsto g p compact (disk_cut_free_smul_dir_mem hρR hT θ₀)
      ((pointCont.tendsto (T, θ₀)).comp (hts.prodMk_nhds hψ)) (Eventually.of_forall hmin)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  set θ' : ℕ → ℝ := θs ∘ ns with hθ'
  have lim' : Tendsto θ' atTop (𝓝 θ₀) := lim.comp hns
  by_cases capped : ∃ᶠ n in atTop, τ (θ' n) = ρ
  · obtain ⟨φ, mono, hφ⟩ := extraction_of_frequently_atTop capped
    refine ⟨φ, ?_⟩
    have atCap : τ θ₀ = ρ := by
      apply le_antisymm (disk_cut_free_cutTime_mem g p compact hρ hρR θ₀).1.2
      apply le_csSup (bdd θ₀)
      refine ⟨⟨hρ, le_rfl⟩, limitMin (lim'.comp mono.tendsto_atTop) (fun _ => ρ) tendsto_const_nhds
        ⟨hρ, le_rfl⟩ fun n => ?_⟩
      have h : DiskCutFreeMinimizing g p (τ (θ' (φ n)) • diskCutFreeDir (θ' (φ n))) :=
        (disk_cut_free_cutTime_mem g p compact hρ hρR (θ' (φ n))).2
      rwa [hφ n] at h
    have : (fun n => (τ ∘ θs) (ns (φ n))) = fun _ => ρ := funext fun n => hφ n
    rw [this, atCap]
    exact tendsto_const_nhds
  · have below : ∀ᶠ n in atTop, τ (θ' n) < ρ := by
      rw [not_frequently] at capped
      filter_upwards [capped] with n hn
      exact lt_of_le_of_ne (disk_cut_free_cutTime_mem g p compact hρ hρR (θ' n)).1.2 hn
    -- the second minimizing parameter at each cut point
    have second (n : ℕ) : ∃ w ∈ closedBall (0:ℂ) R, τ (θ' n) < ρ → (w ∈ ball (0:ℂ) R ∧
        w ≠ τ (θ' n) • diskCutFreeDir (θ' n) ∧
        framedExpMap g p w = framedExpMap g p (τ (θ' n) • diskCutFreeDir (θ' n)) ∧
        DiskCutFreeMinimizing g p w) := by
      by_cases hn : τ (θ' n) < ρ
      · obtain ⟨memτ, minτ⟩ := disk_cut_free_cutTime_mem g p compact hρ hρR (θ' n)
        have hz := disk_cut_free_smul_dir_mem hρR memτ (θ' n)
        have τpos := disk_cut_free_cutTime_pos g p compact nonpositive
          (lt_of_le_of_lt memτ.1 hn) hρR (θ' n)
        have cutAt : ∀ᶠ t in 𝓝[>] (1:ℝ),
            ¬ DiskCutFreeMinimizing g p (t • τ (θ' n) • diskCutFreeDir (θ' n)) := by
          have near : ∀ᶠ t in 𝓝 (1:ℝ), t * τ (θ' n) < ρ := by
            have h : Tendsto (fun t : ℝ => t * τ (θ' n)) (𝓝 1) (𝓝 (1 * τ (θ' n))) :=
              (continuous_id.mul continuous_const).tendsto 1
            rw [one_mul] at h
            exact h.eventually (gt_mem_nhds hn)
          filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with t ht ht1
          rw [smul_smul]
          have ht1' : (1:ℝ) < t := ht1
          exact disk_cut_free_cutTime_not_min g p compact hρ hρR (θ' n)
            (by nlinarith) ht.le
        obtain ⟨w, wR, wne, wsame, wmin⟩ :=
          disk_cut_free_second_preimage g p compact nonpositive hz cutAt
        exact ⟨w, ball_subset_closedBall wR, fun _ => ⟨wR, wne, wsame, wmin⟩⟩
      · exact ⟨0, by
          rw [mem_closedBall, dist_self]
          exact (hρ.trans hρR.le), fun h => absurd h hn⟩
    choose w wbound hw using second
    have inCompact (n : ℕ) : (τ (θ' n), w n) ∈ Icc 0 ρ ×ˢ closedBall (0:ℂ) R :=
      ⟨(disk_cut_free_cutTime_mem g p compact hρ hρR (θ' n)).1, wbound n⟩
    obtain ⟨⟨T, w₀⟩, hTw, φ, mono, conv⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) R)).tendsto_subseq inCompact
    refine ⟨φ, ?_⟩
    have convT : Tendsto (fun n => τ (θ' (φ n))) atTop (𝓝 T) :=
      (continuous_fst.tendsto _).comp conv
    have convW : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) :=
      (continuous_snd.tendsto _).comp conv
    have θφ : Tendsto (fun n => θ' (φ n)) atTop (𝓝 θ₀) := lim'.comp mono.tendsto_atTop
    have minT : DiskCutFreeMinimizing g p (T • diskCutFreeDir θ₀) :=
      limitMin θφ (fun n => τ (θ' (φ n))) convT hTw.1
        (fun n => (disk_cut_free_cutTime_mem g p compact hρ hρR (θ' (φ n))).2)
    have Tle : T ≤ τ θ₀ := le_csSup (bdd θ₀) ⟨hTw.1, minT⟩
    have Tge : τ θ₀ ≤ T := by
      by_contra small
      rw [not_le] at small
      have belowφ : ∀ᶠ n in atTop, τ (θ' (φ n)) < ρ := mono.tendsto_atTop.eventually below
      have normw : ∀ᶠ n in atTop, ‖w (φ n)‖ = τ (θ' (φ n)) := by
        filter_upwards [belowφ] with n hn
        have h := disk_cut_free_min_norm_eq g p (hw _ hn).2.2.1 (hw _ hn).2.2.2
          (disk_cut_free_cutTime_mem g p compact hρ hρR (θ' (φ n))).2
        rwa [disk_cut_free_smul_dir_norm
          (disk_cut_free_cutTime_mem g p compact hρ hρR (θ' (φ n))).1.1] at h
      have w₀norm : ‖w₀‖ = T :=
        tendsto_nhds_unique ((continuous_norm.tendsto _).comp convW)
          (convT.congr' (normw.mono fun n h => h.symm))
      have w₀R : w₀ ∈ ball (0:ℂ) R := by
        rw [mem_ball_zero_iff, w₀norm]; exact hTw.1.2.trans_lt hρR
      have Tdir : T • diskCutFreeDir θ₀ ∈ ball (0:ℂ) R :=
        disk_cut_free_smul_dir_mem hρR hTw.1 θ₀
      have pts : Tendsto (fun n => τ (θ' (φ n)) • diskCutFreeDir (θ' (φ n))) atTop
          (𝓝 (T • diskCutFreeDir θ₀)) :=
        (pointCont.tendsto (T, θ₀)).comp (convT.prodMk_nhds θφ)
      have sameE : framedExpMap g p w₀ = framedExpMap g p (T • diskCutFreeDir θ₀) := by
        have l1 := (disk_cut_free_continuousAt g p compact w₀R).tendsto.comp convW
        have l2 := (disk_cut_free_continuousAt g p compact Tdir).tendsto.comp pts
        exact tendsto_nhds_unique l1 (l2.congr' (belowφ.mono fun n hn => ((hw _ hn).2.2.1).symm))
      have minw₀ : DiskCutFreeMinimizing g p w₀ :=
        disk_cut_free_min_of_tendsto g p compact w₀R convW
          (belowφ.mono fun n hn => (hw _ hn).2.2.2)
      by_cases eq : w₀ = T • diskCutFreeDir θ₀
      · obtain ⟨U, hU, inj⟩ := disk_cut_free_locally_injective g p compact nonpositive Tdir
        rw [eq] at convW
        obtain ⟨n, h1, h2, h3⟩ :=
          ((convW.eventually hU).and ((pts.eventually hU).and belowφ)).exists
        exact (hw _ h3).2.1 (inj h1 h2 (hw _ h3).2.2.1)
      · have Tpos : 0 < T := by
          by_contra nonpos
          have zero : T = 0 := le_antisymm (not_lt.mp nonpos) hTw.1.1
          apply eq
          rw [zero, zero_smul]
          exact norm_eq_zero.mp (w₀norm.trans zero)
        have memθ₀ := disk_cut_free_cutTime_mem g p compact hρ hρR θ₀
        have key := disk_cut_free_not_min_of_gt g p compact nonpositive Tdir w₀R (Ne.symm eq)
          sameE.symm minT minw₀ (t := τ θ₀ / T) ((one_lt_div Tpos).mpr small) (by
            rw [smul_smul, div_mul_cancel₀ _ Tpos.ne']
            exact disk_cut_free_smul_dir_mem hρR memθ₀.1 θ₀)
        rw [smul_smul, div_mul_cancel₀ _ Tpos.ne'] at key
        exact key memθ₀.2
    have Teq : T = τ θ₀ := le_antisymm Tle Tge
    rw [← Teq]
    exact convT

end CutTime

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_cutTime_mem
#print axioms TwoAxisHelicoid.disk_cut_free_cutTime_not_min
#print axioms TwoAxisHelicoid.disk_cut_free_cutTime_pos
#print axioms TwoAxisHelicoid.disk_cut_free_cutTime_eq_of_pair
#print axioms TwoAxisHelicoid.disk_cut_free_cut_point_not_interior
#print axioms TwoAxisHelicoid.disk_cut_free_cutTime_continuous
