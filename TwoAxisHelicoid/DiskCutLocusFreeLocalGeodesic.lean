import TwoAxisHelicoid.DiskCutLocusFreeLocalExp
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.MinimizingGeodesic

/-!
# Local geodesic-sphere, velocity-matching, and geodesic-reversal lemmas without completeness

Provides the three local Riemannian-geodesic primitives used by backwards Hopf–Rinow inside a
compact subset (`TwoAxisHelicoid.DiskCutLocusFreeLocalHopfRinow`):

* `disk_cut_free_local_exists_radial_intermediate`: every small geodesic sphere around `x` inside
  an open neighborhood `U` contains an intermediate point minimizing distance to `q`;
* `disk_cut_free_local_geodesic_extend_match`: a minimizing concatenation of two unit-speed
  geodesic segments glues smoothly into a single maximal geodesic (via
  `broken_minimizer_velocity_match`);
* `disk_cut_free_local_reverse_geodesic`: reversing a unit-speed geodesic segment from `y` to `p`
  yields a framed exponential parameter `v : ℂ` at `p`.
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

private local instance diskCutFreeLocalGeodesicFinrankNeZero : NeZero (Module.finrank ℝ ℂ) :=
  ⟨ne_of_gt Module.finrank_pos⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] in
/-- For a short tangent vector `v` at `x` (within `metricCoerciveExpRadius g x`), `v` lies in
`expDomain g x` and the intrinsic distance from `x` to `expMap g x v` equals `‖v‖_g`. -/
private theorem disk_cut_free_local_radial_edist_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) {v : TangentSpace 𝓘(ℝ,ℂ) x}
    (hv : Real.sqrt (g.inner x v v) < metricCoerciveExpRadius g x) :
    v ∈ expDomain g x ∧
      riemannianEDistOf g x (expMap g x v) = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
  let vC : ℂ := v
  have hEucl : ‖vC‖ < expMapC2Radius g x :=
    norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := 𝓘(ℝ,ℂ)) g x (x := vC) hv
  have hdom : v ∈ expDomain g x := mem_expDomain_of_norm_lt_radius (I := 𝓘(ℝ,ℂ)) g x hEucl
  have hball : vC ∈ (normalChartAt (I := 𝓘(ℝ,ℂ)) g x).target :=
    ball_subset_normalChartAt_target (I := 𝓘(ℝ,ℂ)) g x hEucl
  refine ⟨hdom, le_antisymm ?_ ?_⟩
  · set z : ℂ := (normalFrame g x).symm v with hz_def
    have hz_eq : normalFrame g x z = v := ContinuousLinearEquiv.apply_symm_apply _ v
    have hz_dom : normalFrame g x z ∈ expDomain g x := hz_eq.symm ▸ hdom
    have hnorm : ‖z‖ = Real.sqrt (g.inner x v v) := by
      have h := normalFrame_sqrt g x z
      rw [hz_eq] at h
      exact h.symm
    have hle := disk_cut_free_local_dist_le g x hz_dom
    rwa [framedExpMap_apply, hz_eq, hnorm] at hle
  · let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hEnorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
      intro y w
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    exact normalBall_radial_length_le_riemannianEDist (I := 𝓘(ℝ,ℂ)) g x hEnorm hball hv

omit [SigmaCompactSpace M] in
/-- **Local geodesic-sphere intermediate point (without completeness).** For `x ≠ q` with
`d(x, q) = ρ > 0` and any open neighborhood `U` of `x`, every small geodesic sphere around `x`
stays in `U` and contains a point `y = exp_x (δ • w)` with `d(x, y) = δ` and `d(y, q) = ρ - δ`. -/
theorem disk_cut_free_local_exists_radial_intermediate [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x q : M) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hxq : riemannianEDistOf g x q = ENNReal.ofReal ρ)
    {U : Set M} (openU : IsOpen U) (hxU : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ {δ : ℝ}, 0 < δ → δ < R → δ < ρ →
      ∃ (y : M) (w : TangentSpace 𝓘(ℝ,ℂ) x), g.inner x w w = 1 ∧
        (∀ s ∈ Icc (0:ℝ) δ, s • w ∈ expDomain g x ∧ expMap g x (s • w) ∈ U) ∧
        y = expMap g x (δ • w) ∧
        riemannianEDistOf g x y = ENNReal.ofReal δ ∧
        riemannianEDistOf g y q = ENNReal.ofReal (ρ - δ) := by
  classical
  have cont0 : ContinuousAt (framedExpMap g x) 0 :=
    disk_cut_free_local_continuousAt g x (by rw [map_zero]; exact zero_mem_expDomain g x)
  have nhd0 : framedExpMap g x ⁻¹' U ∈ 𝓝 (0:ℂ) :=
    cont0.preimage_mem_nhds (by rw [disk_cut_free_exp_zero]; exact openU.mem_nhds hxU)
  obtain ⟨rU, hrU_pos, hrU⟩ := Metric.mem_nhds_iff.mp nhd0
  refine ⟨min (metricCoerciveExpRadius g x) rU,
    lt_min (metricCoerciveExpRadius_pos (I := 𝓘(ℝ,ℂ)) g x) hrU_pos, ?_⟩
  intro δ hδ_pos hδ_R hδ_lt_ρ
  have hδ_lt_rad : δ < metricCoerciveExpRadius g x := lt_of_lt_of_le hδ_R (min_le_left _ _)
  have hδ_lt_rU : δ < rU := lt_of_lt_of_le hδ_R (min_le_right _ _)
  set sph : Set (TangentSpace 𝓘(ℝ,ℂ) x) := {w : TangentSpace 𝓘(ℝ,ℂ) x | g.inner x w w = 1}
    with hsph_def
  have hsph_ne : sph.Nonempty := by
    refine ⟨normalFrame g x 1, ?_⟩
    change g.inner x (normalFrame g x 1) (normalFrame g x 1) = 1
    rw [normalFrame_normSq, norm_one, one_pow]
  have hsph_compact : IsCompact sph := by
    let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    exact gUnitSphere_isCompact (I := 𝓘(ℝ,ℂ)) g x
  set f : TangentSpace 𝓘(ℝ,ℂ) x → M := fun w => expMap g x (δ • w) with hf_def
  have hsphnorm : ∀ w ∈ sph,
      Real.sqrt (g.inner x (δ • w) (δ • w)) = δ := fun w hw => by
    rw [sqrt_gInner_smul_self (I := 𝓘(ℝ,ℂ)) g x hδ_pos.le w, hw, Real.sqrt_one, mul_one]
  have hf_contOn : ContinuousOn f sph := by
    intro w₀ hw₀
    have hball : Real.sqrt (g.inner x (δ • w₀) (δ • w₀)) < metricCoerciveExpRadius g x := by
      rw [hsphnorm w₀ hw₀]; exact hδ_lt_rad
    have hEucl := norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := 𝓘(ℝ,ℂ)) g x hball
    have hcd := expMap_contMDiffAt2_of_norm_lt_radius (I := 𝓘(ℝ,ℂ)) g x hEucl
    have hscale : ContinuousAt (fun w : TangentSpace 𝓘(ℝ,ℂ) x => ((δ • w : TangentSpace 𝓘(ℝ,ℂ) x) : ℂ)) w₀ :=
      (continuous_const_smul δ).continuousAt
    exact (hcd.continuousAt.comp hscale).continuousWithinAt
  have hS_compact : IsCompact (f '' sph) := hsph_compact.image_of_continuousOn hf_contOn
  have hS_ne : (f '' sph).Nonempty := hsph_ne.image f
  have hcont_to_q : Continuous (fun z : M => riemannianEDistOf g z q) := by
    have heq : (fun z : M => riemannianEDistOf g z q) = fun z => riemannianEDistOf g q z :=
      funext fun z => riemannianEDistOf_comm g z q
    rw [heq]
    exact disk_cut_free_dist_continuous g q
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_compact.exists_isMinOn hS_ne hcont_to_q.continuousOn
  obtain ⟨w, hw_unit, hw_eq⟩ := hy₀_mem
  have hseg : ∀ s ∈ Icc (0:ℝ) δ, s • w ∈ expDomain g x ∧ expMap g x (s • w) ∈ U := by
    intro s hs
    have hsnorm : Real.sqrt (g.inner x (s • w) (s • w)) = s := by
      rw [sqrt_gInner_smul_self (I := 𝓘(ℝ,ℂ)) g x hs.1 w, hw_unit, Real.sqrt_one, mul_one]
    have hlt_rad : Real.sqrt (g.inner x (s • w) (s • w)) < metricCoerciveExpRadius g x := by
      rw [hsnorm]; exact hs.2.trans_lt hδ_lt_rad
    refine ⟨(disk_cut_free_local_radial_edist_eq g x hlt_rad).1, ?_⟩
    set z : ℂ := (normalFrame g x).symm (s • w)
    have hz_eq : normalFrame g x z = s • w := ContinuousLinearEquiv.apply_symm_apply _ _
    have hz_norm : ‖z‖ = s := by
      have h := normalFrame_sqrt g x z
      rw [hz_eq, hsnorm] at h
      exact h.symm
    have hz_ball : z ∈ ball (0:ℂ) rU := by
      rw [mem_ball_zero_iff, hz_norm]; exact hs.2.trans_lt hδ_lt_rU
    have hmem := hrU hz_ball
    change framedExpMap g x z ∈ U at hmem
    rwa [framedExpMap_apply, hz_eq] at hmem
  have hdxy : riemannianEDistOf g x y₀ = ENNReal.ofReal δ := by
    have hlt : Real.sqrt (g.inner x (δ • w) (δ • w)) < metricCoerciveExpRadius g x := by
      rw [hsphnorm w hw_unit]; exact hδ_lt_rad
    have h := (disk_cut_free_local_radial_edist_eq g x hlt).2
    rw [hsphnorm w hw_unit] at h
    rw [← hw_eq]
    exact h
  refine ⟨y₀, w, hw_unit, hseg, hw_eq.symm, hdxy, ?_⟩
  have hρδ_nn : 0 ≤ ρ - δ := sub_nonneg.mpr hδ_lt_ρ.le
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  have hge : ENNReal.ofReal (ρ - δ) ≤ riemannianEDistOf g y₀ q := by
    have htri := riemannianEDistOf_triangle g x y₀ q
    rw [hxq, hdxy] at htri
    have hsplit : ENNReal.ofReal ρ = ENNReal.ofReal δ + ENNReal.ofReal (ρ - δ) := by
      rw [← ENNReal.ofReal_add hδ_nn hρδ_nn]; congr 1; ring
    rw [hsplit] at htri
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri
  have hcore : ∀ ε : ℝ, 0 < ε → riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (ρ - δ + ε) := by
    intro ε hε
    let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hEnorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
      intro y w'
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hlt : riemannianEDist 𝓘(ℝ,ℂ) x q < ENNReal.ofReal (ρ + ε) := by
      change riemannianEDistOf g x q < _
      rw [hxq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ_pos.le).mpr (by linarith)
    obtain ⟨P, hP0, hP1, hP_C1, hP_len⟩ := exists_lt_of_riemannianEDist_lt hlt
    set h : ℝ → ℝ := fun t => (riemannianEDistOf g x (P t)).toReal with hh_def
    have hP_contOn : ContinuousOn P (Set.Icc (0:ℝ) 1) := hP_C1.continuousOn
    have hP_fin : ∀ t ∈ Set.Icc (0:ℝ) 1, riemannianEDistOf g x (P t) ≠ ⊤ := by
      intro t ht
      have hC1_sub : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 P (Set.Icc 0 t) :=
        hP_C1.mono (Set.Icc_subset_Icc le_rfl ht.2)
      have hdist_le : riemannianEDist 𝓘(ℝ,ℂ) x (P t) ≤ pathELength 𝓘(ℝ,ℂ) P 0 t :=
        riemannianEDist_le_pathELength (I := 𝓘(ℝ,ℂ)) (γ := P) (a := 0) (b := t)
          hC1_sub hP0 rfl ht.1
      have hlen_le : pathELength 𝓘(ℝ,ℂ) P 0 t ≤ pathELength 𝓘(ℝ,ℂ) P 0 1 :=
        pathELength_mono le_rfl ht.2
      exact ne_of_lt ((hdist_le.trans hlen_le).trans_lt (hP_len.trans ENNReal.ofReal_lt_top))
    have hh_contOn : ContinuousOn h (Set.Icc (0:ℝ) 1) := by
      have hdistP : ContinuousOn (fun t : ℝ => riemannianEDistOf g x (P t)) (Set.Icc 0 1) :=
        (disk_cut_free_dist_continuous g x).comp_continuousOn hP_contOn
      exact ENNReal.continuousOn_toReal.comp' hdistP fun t ht => hP_fin t ht
    have hh0 : h 0 = 0 := by simp [hh_def, hP0, riemannianEDistOf_self]
    have hh1 : h 1 = ρ := by simp [hh_def, hP1, hxq, ENNReal.toReal_ofReal hρ_pos.le]
    have hδ_mem : δ ∈ Set.Icc (h 0) (h 1) := by rw [hh0, hh1]; exact ⟨hδ_nn, hδ_lt_ρ.le⟩
    obtain ⟨ts, hts_mem, hts_eq⟩ := intermediate_value_Icc zero_le_one hh_contOn hδ_mem
    set z : M := P ts with hz_def
    have hz_fin : riemannianEDist 𝓘(ℝ,ℂ) x z ≠ ⊤ := hP_fin ts hts_mem
    have hdxz : riemannianEDistOf g x z = ENNReal.ofReal δ := by
      have : (riemannianEDistOf g x z).toReal = δ := hts_eq
      rw [← this, ENNReal.ofReal_toReal (hP_fin ts hts_mem)]
    have hz_lt_R : (riemannianEDist 𝓘(ℝ,ℂ) x z).toReal < metricCoerciveExpRadius g x := by
      change (riemannianEDistOf g x z).toReal < _
      rw [show (riemannianEDistOf g x z).toReal = δ from hts_eq]
      exact hδ_lt_rad
    obtain ⟨vz, -, -, hvz_norm, hz_eq⟩ :=
      metricBall_subset_normalBall (I := 𝓘(ℝ,ℂ)) g x hEnorm hz_fin hz_lt_R
    have hvz_norm' : Real.sqrt (g.inner x (show TangentSpace 𝓘(ℝ,ℂ) x from vz)
        (show TangentSpace 𝓘(ℝ,ℂ) x from vz)) = δ := by
      rw [hvz_norm]; exact hts_eq
    set wz : TangentSpace 𝓘(ℝ,ℂ) x := (δ⁻¹ : ℝ) • (show TangentSpace 𝓘(ℝ,ℂ) x from vz)
      with hwz_def
    have hgvz : g.inner x (show TangentSpace 𝓘(ℝ,ℂ) x from vz)
        (show TangentSpace 𝓘(ℝ,ℂ) x from vz) = δ ^ 2 := by
      have := Real.sq_sqrt (gInner_self_nonneg (I := 𝓘(ℝ,ℂ)) g x
        (show TangentSpace 𝓘(ℝ,ℂ) x from vz))
      rw [hvz_norm'] at this; linarith
    have hwz_unit : g.inner x wz wz = 1 := by
      rw [hwz_def, gInner_smul_self (I := 𝓘(ℝ,ℂ)) g x δ⁻¹ _, hgvz,
        show (δ⁻¹) ^ 2 = (δ ^ 2)⁻¹ by rw [inv_pow]]
      exact inv_mul_cancel₀ (by positivity)
    have hδwz : (δ : ℝ) • wz = (show TangentSpace 𝓘(ℝ,ℂ) x from vz) := by
      rw [hwz_def, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    have hz_in_S : z ∈ f '' sph := ⟨wz, hwz_unit, by simp only [hf_def, hδwz, ← hz_eq]⟩
    have hmin_z : riemannianEDistOf g y₀ q ≤ riemannianEDistOf g z q := hy₀_min hz_in_S
    have hC1_left : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 P (Set.Icc 0 ts) :=
      hP_C1.mono (Set.Icc_subset_Icc le_rfl hts_mem.2)
    have hC1_right : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 P (Set.Icc ts 1) :=
      hP_C1.mono (Set.Icc_subset_Icc hts_mem.1 le_rfl)
    have hdxz_path : riemannianEDist 𝓘(ℝ,ℂ) x z ≤ pathELength 𝓘(ℝ,ℂ) P 0 ts :=
      riemannianEDist_le_pathELength (I := 𝓘(ℝ,ℂ)) (γ := P) (a := 0) (b := ts)
        hC1_left hP0 rfl hts_mem.1
    have hdzq_path : riemannianEDist 𝓘(ℝ,ℂ) z q ≤ pathELength 𝓘(ℝ,ℂ) P ts 1 :=
      riemannianEDist_le_pathELength (I := 𝓘(ℝ,ℂ)) (γ := P) (a := ts) (b := 1)
        hC1_right rfl hP1 hts_mem.2
    have hadd : pathELength 𝓘(ℝ,ℂ) P 0 ts + pathELength 𝓘(ℝ,ℂ) P ts 1 = pathELength 𝓘(ℝ,ℂ) P 0 1 :=
      Manifold.pathELength_add hts_mem.1 hts_mem.2
    have hsum_lt : ENNReal.ofReal δ + riemannianEDistOf g z q < ENNReal.ofReal (ρ + ε) := by
      calc ENNReal.ofReal δ + riemannianEDistOf g z q
          = riemannianEDist 𝓘(ℝ,ℂ) x z + riemannianEDist 𝓘(ℝ,ℂ) z q := by rw [← hdxz]; rfl
        _ ≤ pathELength 𝓘(ℝ,ℂ) P 0 ts + pathELength 𝓘(ℝ,ℂ) P ts 1 := add_le_add hdxz_path hdzq_path
        _ = pathELength 𝓘(ℝ,ℂ) P 0 1 := hadd
        _ < ENNReal.ofReal (ρ + ε) := hP_len
    have hsplit2 : ENNReal.ofReal (ρ + ε) = ENNReal.ofReal δ + ENNReal.ofReal (ρ - δ + ε) := by
      rw [← ENNReal.ofReal_add hδ_nn (by linarith)]; congr 1; ring
    rw [hsplit2] at hsum_lt
    have hzq_lt : riemannianEDistOf g z q < ENNReal.ofReal (ρ - δ + ε) :=
      (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum_lt
    exact hmin_z.trans hzq_lt.le
  have hle : riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (ρ - δ) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h1 := hcore ε (by exact_mod_cast hε)
    refine h1.trans ?_
    rw [ENNReal.ofReal_add hρδ_nn (le_of_lt (by exact_mod_cast hε))]
    gcongr
    rw [ENNReal.ofReal_coe_nnreal]
  exact le_antisymm hle hge

omit [T2Space M] [SigmaCompactSpace M] in
/-- Helper: `s ↦ expMap g x (s • u)` is differentiable at `t` whenever `t • u ∈ expDomain g x`. -/
private theorem disk_cut_free_local_expMap_smul_mdiffAt
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) (u : TangentSpace 𝓘(ℝ,ℂ) x) {t : ℝ}
    (ht : t • u ∈ expDomain g x) :
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t := by
  set z : ℂ := (normalFrame g x).symm u
  have hz : normalFrame g x z = u := ContinuousLinearEquiv.apply_symm_apply _ u
  have hcurve : (fun s : ℝ => expMap g x (s • u)) = fun s : ℝ => framedExpMap g x (s • z) := by
    funext s; rw [framedExpMap_apply, map_smul, hz]
  rw [hcurve]
  have hdom : normalFrame g x (t • z) ∈ expDomain g x := by rw [map_smul, hz]; exact ht
  exact ((contMDiffAt_framedExpMap g x hdom).comp (f := fun s : ℝ => s • z) t
    (contDiffAt_id.smul contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Helper: initial velocity of `t ↦ expMap g x (t • u)` at `t = 0` is `u`. -/
private theorem disk_cut_free_local_expMap_smul_vel0
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) (u : TangentSpace 𝓘(ℝ,ℂ) x) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) 0 (1:ℝ) = u := by
  have h0 : (0:ℝ) • u ∈ expDomain g x := by rw [zero_smul]; exact zero_mem_expDomain g x
  obtain ⟨γ, J, hJ, _, hsub, ⟨f, hproj, hf0, hfon⟩, heq⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap h0
  have h0J : (0:ℝ) ∈ J := hsub left_mem_uIcc
  have at0 : IsMIntegralCurveAt f (geodesicVectorField g) 0 := hfon.isMIntegralCurveAt (hJ.mem_nhds h0J)
  have hsrc : (f 0).proj ∈ (chartAt ℂ (f 0).proj).source := mem_chart_source ℂ _
  have chartForm := (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (f 0).proj hsrc).mpr at0
  have vel := IsMIntegralCurveAt.mfderiv_proj_one chartForm hsrc
  have hdiff := disk_cut_free_local_expMap_smul_mdiffAt g x u h0
  have loc : (fun t => (f t).proj) =ᶠ[𝓝 (0:ℝ)] fun s : ℝ => expMap g x (s • u) := by
    filter_upwards [hJ.mem_nhds h0J] with t ht
    rw [hproj t, heq ht]
  have hmf := (hdiff.hasMFDerivAt.congr_of_eventuallyEq loc).mfderiv
  have hval := congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) (0:ℝ) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (f 0).proj =>
    D (1:ℝ)) hmf
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t => (f t).proj) 0) (1:ℝ) =
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) 0) (1:ℝ) at hval
  rw [← hval, vel, hf0]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Helper: speed squared of `t ↦ expMap g x (t • u)` at any `t` with `t • u ∈ expDomain g x`. -/
private theorem disk_cut_free_local_expMap_smul_speedSq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) (u : TangentSpace 𝓘(ℝ,ℂ) x) {t : ℝ}
    (ht : t • u ∈ expDomain g x) :
    g.inner (expMap g x (t • u))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ)) =
      g.inner x u u := by
  set z : ℂ := (normalFrame g x).symm u with hz_def
  have hz_eq : normalFrame g x z = u := ContinuousLinearEquiv.apply_symm_apply _ u
  have hdom : normalFrame g x (t • z) ∈ expDomain g x := by rw [map_smul, hz_eq]; exact ht
  have hcurve : (fun s : ℝ => expMap g x (s • u)) = fun s : ℝ => framedExpMap g x (s • z) := by
    funext s
    rw [framedExpMap_apply, map_smul, hz_eq]
  have hspd := finite_exponential_radial_speed g x hdom
  unfold riemannianCurveSpeed at hspd
  rw [← hcurve] at hspd
  have hnn : 0 ≤ g.inner (expMap g x (t • u))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ)) :=
    metric_inner_self_nonneg g _ _
  have hsq : g.inner (expMap g x (t • u))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g x (s • u)) t (1:ℝ)) = ‖z‖ ^ 2 := by
    rw [← Real.sq_sqrt hnn, hspd]
  rw [hsq, ← normalFrame_normSq g x z, hz_eq]

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
private theorem disk_cut_free_local_inner_eq_of_eq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {p₁ p₂ : M} (hp : p₁ = p₂) {v₁ : TangentSpace 𝓘(ℝ,ℂ) p₁} {v₂ : TangentSpace 𝓘(ℝ,ℂ) p₂}
    (hv : (v₁ : ℂ) = (v₂ : ℂ)) :
    g.inner p₁ v₁ v₁ = g.inner p₂ v₂ v₂ := by
  subst hp
  have : v₁ = v₂ := hv
  rw [this]

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Velocity matching and gluing of two minimizing unit-speed geodesics (without completeness).**
If the concatenation of `t ↦ expMap g y (t • u)` on `[0, t₀]` and `s ↦ expMap g c (s • w₂)` on
`[0, ℓ₂]` (where `c = expMap g y (t₀ • u)`) minimizes distance from `y` to `expMap g c (ℓ₂ • w₂)`,
then `expMap g y` extends up to `(t₀ + ℓ₂) • u` and agrees with `expMap g c` on `[t₀, t₀ + ℓ₂]`. -/
theorem disk_cut_free_local_geodesic_extend_match
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {y : M} {u : TangentSpace 𝓘(ℝ,ℂ) y}
    (hu_unit : g.inner y u u = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀_dom : t₀ • u ∈ expDomain g y)
    {w₂ : TangentSpace 𝓘(ℝ,ℂ) (expMap g y (t₀ • u))}
    (hw₂_unit : g.inner (expMap g y (t₀ • u)) w₂ w₂ = 1)
    {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂)
    (hℓ₂_dom : ℓ₂ • w₂ ∈ expDomain g (expMap g y (t₀ • u)))
    (hmin : riemannianEDistOf g y (expMap g (expMap g y (t₀ • u)) (ℓ₂ • w₂)) =
      ENNReal.ofReal (t₀ + ℓ₂)) :
    (t₀ + ℓ₂) • u ∈ expDomain g y ∧
      ∀ s ∈ Icc (0:ℝ) ℓ₂,
        expMap g y ((t₀ + s) • u) = expMap g (expMap g y (t₀ • u)) (s • w₂) := by
  classical
  let c : M := expMap g y (t₀ • u)
  -- Step 1: velocity matching at `c`
  have hvel_match :
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) t₀ (1:ℝ) = w₂ := by
    let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v₁ v₂; rfl⟩⟩
    have hEnorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g := by
      intro x v
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    obtain ⟨Γ, hΓ_smooth, hΓ_eq⟩ := exists_contMDiff_extension_expMap_smul g y u ht₀_dom
    obtain ⟨Sc, hS_smooth, hS_eq⟩ := exists_contMDiff_extension_expMap_smul g c w₂ hℓ₂_dom
    have hΓ_loc (t : ℝ) (ht : t ∈ Icc (0:ℝ) t₀) :
        Γ =ᶠ[𝓝 t] fun s : ℝ => expMap g y (s • u) :=
      hΓ_eq t (by rw [uIcc_of_le ht₀.le]; exact ht)
    have hS_loc (s : ℝ) (hs : s ∈ Icc (0:ℝ) ℓ₂) :
        Sc =ᶠ[𝓝 s] fun r : ℝ => expMap g c (r • w₂) :=
      hS_eq s (by rw [uIcc_of_le hℓ₂.le]; exact hs)
    have hΓ_dom (t : ℝ) (ht : t ∈ Icc (0:ℝ) t₀) : t • u ∈ expDomain g y := by
      have h := smul_mem_expDomain ht₀_dom (c := t / t₀)
        ⟨div_nonneg ht.1 ht₀.le, (div_le_one ht₀).mpr ht.2⟩
      rwa [smul_smul, div_mul_cancel₀ t ht₀.ne'] at h
    have hS_dom (s : ℝ) (hs : s ∈ Icc (0:ℝ) ℓ₂) : s • w₂ ∈ expDomain g c := by
      have h := smul_mem_expDomain hℓ₂_dom (c := s / ℓ₂)
        ⟨div_nonneg hs.1 hℓ₂.le, (div_le_one hℓ₂).mpr hs.2⟩
      rwa [smul_smul, div_mul_cancel₀ s hℓ₂.ne'] at h
    have hΓ_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g Γ (Icc 0 t₀) := fun t ht =>
      HasGeodesicEquationAt.congr_of_eventuallyEq_at (hΓ_loc t ht).eq_of_nhds (hΓ_loc t ht)
        (hasGeodesicEquationAt_expMap_smul g y u (hΓ_dom t ht))
    have hS_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g Sc (Icc 0 ℓ₂) := fun s hs =>
      HasGeodesicEquationAt.congr_of_eventuallyEq_at (hS_loc s hs).eq_of_nhds (hS_loc s hs)
        (hasGeodesicEquationAt_expMap_smul g c w₂ (hS_dom s hs))
    have hΓ_unit : ∀ t ∈ Icc (0:ℝ) t₀,
        g.inner (Γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Γ t 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Γ t 1) = 1 := by
      intro t ht
      have hdiff := (hΓ_smooth.contMDiffAt (x := t)).mdifferentiableAt (by simp)
      have hmf := (hdiff.hasMFDerivAt.congr_of_eventuallyEq (hΓ_loc t ht).symm).mfderiv
      have hval : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Γ t (1:ℝ) : ℂ) =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun s : ℝ => expMap g y (s • u)) t (1:ℝ) :=
        (congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf).symm
      exact (disk_cut_free_local_inner_eq_of_eq g (hΓ_loc t ht).eq_of_nhds hval).trans
        ((disk_cut_free_local_expMap_smul_speedSq g y u (hΓ_dom t ht)).trans hu_unit)
    have hS_unit : ∀ s ∈ Icc (0:ℝ) ℓ₂,
        g.inner (Sc s) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Sc s 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Sc s 1) = 1 := by
      intro s hs
      have hdiff := (hS_smooth.contMDiffAt (x := s)).mdifferentiableAt (by simp)
      have hmf := (hdiff.hasMFDerivAt.congr_of_eventuallyEq (hS_loc s hs).symm).mfderiv
      have hval : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Sc s (1:ℝ) : ℂ) =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun r : ℝ => expMap g c (r • w₂)) s (1:ℝ) :=
        (congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf).symm
      exact (disk_cut_free_local_inner_eq_of_eq g (hS_loc s hs).eq_of_nhds hval).trans
        ((disk_cut_free_local_expMap_smul_speedSq g c w₂ (hS_dom s hs)).trans hw₂_unit)
    have hΓ0 : Γ 0 = y := by
      rw [(hΓ_loc 0 ⟨le_rfl, ht₀.le⟩).eq_of_nhds, zero_smul, expMap_zero]
    have hΓt₀ : Γ t₀ = c := (hΓ_loc t₀ ⟨ht₀.le, le_rfl⟩).eq_of_nhds
    have hS0 : Sc 0 = c := by
      rw [(hS_loc 0 ⟨le_rfl, hℓ₂.le⟩).eq_of_nhds, zero_smul, expMap_zero]
    have hSℓ₂ : Sc ℓ₂ = expMap g c (ℓ₂ • w₂) := (hS_loc ℓ₂ ⟨hℓ₂.le, le_rfl⟩).eq_of_nhds
    have hvmatch := broken_minimizer_velocity_match (I := 𝓘(ℝ,ℂ)) g hEnorm ht₀ hℓ₂
      hΓ_geo hS_geo hΓ_smooth hS_smooth hΓ_unit hS_unit (hΓt₀.trans hS0.symm)
      (by rw [hΓ0, hSℓ₂]; exact hmin)
    have h1 := ((hΓ_smooth.contMDiffAt (x := t₀)).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq
      (hΓ_loc t₀ ⟨ht₀.le, le_rfl⟩).symm
    have h2 := ((hS_smooth.contMDiffAt (x := 0)).mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq
      (hS_loc 0 ⟨le_rfl, hℓ₂.le⟩).symm
    have hv1 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) t₀ (1:ℝ) : ℂ) =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Γ t₀ (1:ℝ) := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) h1.mfderiv
    have hv2 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun r : ℝ => expMap g c (r • w₂)) 0 (1:ℝ) : ℂ) =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) Sc 0 (1:ℝ) := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) h2.mfderiv
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) t₀ (1:ℝ) : ℂ) = (w₂ : ℂ)
    rw [hv1, hvmatch, ← hv2]
    exact disk_cut_free_local_expMap_smul_vel0 g c w₂
  -- Step 2: glue the two maximal geodesic domains
  obtain ⟨γ₁, J₁, hJ₁_open, hJ₁_conn, hJ₁_sub, hγ₁_init, hγ₁_eq⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap ht₀_dom
  obtain ⟨γ₂, J₂, hJ₂_open, hJ₂_conn, hJ₂_sub, hγ₂_init, hγ₂_eq⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap hℓ₂_dom
  have h0J₁ : (0:ℝ) ∈ J₁ := hJ₁_sub left_mem_uIcc
  have ht₀J₁ : t₀ ∈ J₁ := hJ₁_sub right_mem_uIcc
  have h0J₂ : (0:ℝ) ∈ J₂ := hJ₂_sub left_mem_uIcc
  have hℓ₂J₂ : ℓ₂ ∈ J₂ := hJ₂_sub right_mem_uIcc
  have hγ₁_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ₁ J₁ := fun t ht =>
    (hγ₁_init.isGeodesicAt (hJ₁_open.mem_nhds ht)).hasGeodesicEquationAt g
  have hγ₂_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ₂ J₂ := fun s hs =>
    (hγ₂_init.isGeodesicAt (hJ₂_open.mem_nhds hs)).hasGeodesicEquationAt g
  have hγ₁_cont : ContinuousOn γ₁ J₁ := by
    obtain ⟨f, hproj, -, hfon⟩ := hγ₁_init
    have : γ₁ = (fun q : TangentBundle 𝓘(ℝ,ℂ) M => q.proj) ∘ f := funext fun t => (hproj t).symm
    rw [this]
    exact (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ))).comp_continuousOn hfon.continuousOn
  have hγ₂_cont : ContinuousOn γ₂ J₂ := by
    obtain ⟨f, hproj, -, hfon⟩ := hγ₂_init
    have : γ₂ = (fun q : TangentBundle 𝓘(ℝ,ℂ) M => q.proj) ∘ f := funext fun t => (hproj t).symm
    rw [this]
    exact (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ))).comp_continuousOn hfon.continuousOn
  set J₂' : Set ℝ := (fun t : ℝ => t - t₀) ⁻¹' J₂ with hJ₂'_def
  set γ₂' : ℝ → M := fun t => γ₂ (t - t₀) with hγ₂'_def
  have hJ₂'_open : IsOpen J₂' := hJ₂_open.preimage (continuous_sub_right t₀)
  have hJ₂'_eq_img : J₂' = (fun s : ℝ => s + t₀) '' J₂ := by
    ext t
    constructor
    · intro ht; exact ⟨t - t₀, ht, sub_add_cancel t t₀⟩
    · rintro ⟨s, hs, rfl⟩; show s + t₀ - t₀ ∈ J₂; rwa [add_sub_cancel_right]
  have hJ₂'_conn : IsPreconnected J₂' := by
    rw [hJ₂'_eq_img]; exact hJ₂_conn.image _ (continuous_id.add continuous_const).continuousOn
  have ht₀J₂' : t₀ ∈ J₂' := by show t₀ - t₀ ∈ J₂; rwa [sub_self]
  have hsumJ₂' : t₀ + ℓ₂ ∈ J₂' := by show t₀ + ℓ₂ - t₀ ∈ J₂; rwa [add_sub_cancel_left]
  have hγ₂'_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ₂' J₂' := by
    intro t ht
    have haff := hasGeodesicEquationAt_comp_affine (I := 𝓘(ℝ,ℂ)) (g := g) (γ := γ₂)
      (c := 1) (d := -t₀) (t := t) (by simpa [sub_eq_add_neg] using hγ₂_geo (t - t₀) ht)
    have hfun : (fun s : ℝ => γ₂ (1 * s + -t₀)) = γ₂' := by
      funext s; simp only [hγ₂'_def, one_mul, sub_eq_add_neg]
    rwa [hfun] at haff
  have hγ₂'_cont : ContinuousOn γ₂' J₂' :=
    hγ₂_cont.comp (continuous_sub_right t₀).continuousOn (fun _ ht => ht)
  have hγ₁_t₀ : γ₁ t₀ = c := hγ₁_eq ht₀J₁
  have hγ₂'_t₀ : γ₂' t₀ = c := by
    simp only [hγ₂'_def, sub_self]
    refine (hγ₂_eq h0J₂).trans ?_
    dsimp only
    rw [zero_smul, expMap_zero]
  have hγ₁_vel_t₀ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ₁ t₀ (1:ℝ) = w₂ := by
    have hdiff := disk_cut_free_local_expMap_smul_mdiffAt g y u ht₀_dom
    have loc : γ₁ =ᶠ[𝓝 t₀] fun t => expMap g y (t • u) :=
      eventuallyEq_of_mem (hJ₁_open.mem_nhds ht₀J₁) hγ₁_eq
    have hmf := (hdiff.hasMFDerivAt.congr_of_eventuallyEq loc).mfderiv
    have hval := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ₁ t₀ (1:ℝ) : ℂ) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) t₀ (1:ℝ) at hval
    exact hval.trans hvel_match
  have hγ₂'_vel_t₀ : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ₂' t₀ (1:ℝ) = w₂ := by
    have h0c : (0:ℝ) • w₂ ∈ expDomain g c := by rw [zero_smul]; exact zero_mem_expDomain g c
    have hexp_diff := disk_cut_free_local_expMap_smul_mdiffAt g c w₂ h0c
    have hshift : HasFDerivAt (fun t : ℝ => t - t₀) (ContinuousLinearMap.id ℝ ℝ) t₀ :=
      (hasFDerivAt_id t₀).sub_const t₀
    have hcomp := (show HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun r : ℝ => expMap g c (r • w₂)) (t₀ - t₀)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun r : ℝ => expMap g c (r • w₂)) (t₀ - t₀)) by
        rw [sub_self]; exact hexp_diff.hasMFDerivAt).comp (f := fun t : ℝ => t - t₀) t₀
      (hasMFDerivAt_iff_hasFDerivAt.mpr hshift)
    have loc : γ₂' =ᶠ[𝓝 t₀] fun t => expMap g c ((t - t₀) • w₂) := by
      filter_upwards [hJ₂'_open.mem_nhds ht₀J₂'] with t ht
      exact hγ₂_eq ht
    have hmf := (hcomp.congr_of_eventuallyEq loc).mfderiv
    have hval := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ₂' t₀ (1:ℝ) : ℂ) =
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun r : ℝ => expMap g c (r • w₂)) (t₀ - t₀) : ℝ →L[ℝ] ℂ)
        ((ContinuousLinearMap.id ℝ ℝ) (1:ℝ)) at hval
    rw [ContinuousLinearMap.id_apply, sub_self] at hval
    exact hval.trans (disk_cut_free_local_expMap_smul_vel0 g c w₂)
  have hinter_eq : EqOn γ₁ γ₂' (J₁ ∩ J₂') := by
    have h1 := isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g hJ₁_open hγ₁_geo hγ₁_cont
    have h2 := isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g hJ₂'_open hγ₂'_geo hγ₂'_cont
    have hat : velocityLift (I := 𝓘(ℝ,ℂ)) γ₁ t₀ = velocityLift (I := 𝓘(ℝ,ℂ)) γ₂' t₀ := by
      apply TotalSpace.ext (hγ₁_t₀.trans hγ₂'_t₀.symm)
      exact heq_of_eq (hγ₁_vel_t₀.trans hγ₂'_vel_t₀.symm)
    have hconn : IsPreconnected (J₁ ∩ J₂') :=
      (hJ₁_conn.ordConnected.inter hJ₂'_conn.ordConnected).isPreconnected
    have heq := integralCurve_eqOn g (hJ₁_open.inter hJ₂'_open) hconn ⟨ht₀J₁, ht₀J₂'⟩
      (h1.mono inter_subset_left) (h2.mono inter_subset_right) hat
    intro t ht
    exact congrArg TotalSpace.proj (heq ht)
  set J_glue : Set ℝ := J₁ ∪ J₂' with hJg_def
  set γ_glue : ℝ → M := fun t => if t ∈ J₁ then γ₁ t else γ₂' t with hγg_def
  have hJg_open : IsOpen J_glue := hJ₁_open.union hJ₂'_open
  have hJg_conn : IsPreconnected J_glue :=
    hJ₁_conn.union t₀ ht₀J₁ ht₀J₂' hJ₂'_conn
  have hγg_on1 : ∀ t ∈ J₁, γ_glue t = γ₁ t := fun t ht => by simp [hγg_def, ht]
  have hγg_on2 : ∀ t ∈ J₂', γ_glue t = γ₂' t := fun t ht => by
    simp only [hγg_def]
    split_ifs with h1
    · exact hinter_eq ⟨h1, ht⟩
    · rfl
  have hγg_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ_glue J_glue := by
    intro t ht
    rcases ht with h1 | h2
    · have loc : γ_glue =ᶠ[𝓝 t] γ₁ := eventuallyEq_of_mem (hJ₁_open.mem_nhds h1) hγg_on1
      exact HasGeodesicEquationAt.congr_of_eventuallyEq_at loc.eq_of_nhds loc (hγ₁_geo t h1)
    · have loc : γ_glue =ᶠ[𝓝 t] γ₂' := eventuallyEq_of_mem (hJ₂'_open.mem_nhds h2) hγg_on2
      exact HasGeodesicEquationAt.congr_of_eventuallyEq_at loc.eq_of_nhds loc (hγ₂'_geo t h2)
  have hγg_cont : ContinuousOn γ_glue J_glue := by
    intro t ht
    rcases ht with h1 | h2
    · have loc : γ_glue =ᶠ[𝓝 t] γ₁ := eventuallyEq_of_mem (hJ₁_open.mem_nhds h1) hγg_on1
      exact ((hγ₁_cont.continuousAt (hJ₁_open.mem_nhds h1)).congr loc.symm).continuousWithinAt
    · have loc : γ_glue =ᶠ[𝓝 t] γ₂' := eventuallyEq_of_mem (hJ₂'_open.mem_nhds h2) hγg_on2
      exact ((hγ₂'_cont.continuousAt (hJ₂'_open.mem_nhds h2)).congr loc.symm).continuousWithinAt
  have hγg_loc0 : γ_glue =ᶠ[𝓝 (0:ℝ)] fun s => expMap g y (s • u) := by
    filter_upwards [hJ₁_open.mem_nhds h0J₁] with s hs
    exact (hγg_on1 s hs).trans (hγ₁_eq hs)
  have hγg_lift0 : velocityLift (I := 𝓘(ℝ,ℂ)) γ_glue 0 = (⟨y, u⟩ : TangentBundle 𝓘(ℝ,ℂ) M) := by
    have h0y : (0:ℝ) • u ∈ expDomain g y := by rw [zero_smul]; exact zero_mem_expDomain g y
    have hdiff := disk_cut_free_local_expMap_smul_mdiffAt g y u h0y
    have hmf := (hdiff.hasMFDerivAt.congr_of_eventuallyEq hγg_loc0).mfderiv
    have hval := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf
    apply TotalSpace.ext
    · rw [DifferentialGeometry.velocityLift_proj, hγg_loc0.eq_of_nhds, zero_smul, expMap_zero]
    · refine heq_of_eq ?_
      change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ_glue 0 (1:ℝ) : ℂ) = (u : ℂ)
      exact hval.trans (disk_cut_free_local_expMap_smul_vel0 g y u)
  have hγg_init : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) g γ_glue J_glue y u :=
    ⟨velocityLift (I := 𝓘(ℝ,ℂ)) γ_glue, DifferentialGeometry.velocityLift_proj (I := 𝓘(ℝ,ℂ)) γ_glue,
      hγg_lift0, isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g hJg_open hγg_geo hγg_cont⟩
  have h0Jg : (0:ℝ) ∈ J_glue := Or.inl h0J₁
  have hsumJg : t₀ + ℓ₂ ∈ J_glue := Or.inr hsumJ₂'
  refine ⟨smul_mem_expDomain_iff.mpr ⟨γ_glue, J_glue, hJg_open, hJg_conn, h0Jg, hsumJg, hγg_init⟩, ?_⟩
  intro s hs
  have hsJ₂ : s ∈ J₂ := hJ₂_sub (by rw [uIcc_of_le hℓ₂.le]; exact hs)
  have htsJ₂' : t₀ + s ∈ J₂' := by show t₀ + s - t₀ ∈ J₂; rwa [add_sub_cancel_left]
  have heq := maximalGeodesic_eqOn g hJg_open hJg_conn h0Jg hγg_init (Or.inr htsJ₂')
  rw [expMap_smul, heq, hγg_on2 (t₀ + s) htsJ₂']
  simp only [hγ₂'_def, add_sub_cancel_left]
  exact hγ₂_eq hsJ₂

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Reversing a unit-speed geodesic segment.** If `t ↦ expMap g y (t • u)` is a unit-speed
geodesic defined up to `d > 0` ending at `p`, then there is a framed parameter `v : ℂ` at `p`
with `normalFrame g p v ∈ expDomain g p`, `‖v‖ = d`, and `framedExpMap g p (s • v) =
expMap g y (((1 - s) * d) • u)` for every `s ∈ [0, 1]`. -/
theorem disk_cut_free_local_reverse_geodesic
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {y p : M} {u : TangentSpace 𝓘(ℝ,ℂ) y}
    (hu_unit : g.inner y u u = 1) {d : ℝ} (hd : 0 < d)
    (hd_dom : d • u ∈ expDomain g y) (hend : expMap g y (d • u) = p) :
    ∃ v : ℂ, normalFrame g p v ∈ expDomain g p ∧ ‖v‖ = d ∧
      ∀ s ∈ Icc (0:ℝ) 1, framedExpMap g p (s • v) = expMap g y (((1 - s) * d) • u) := by
  obtain ⟨γ, J, hJ_open, hJ_conn, hJ_sub, hγ_init, hγ_eq⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap hd_dom
  have h0J : (0:ℝ) ∈ J := hJ_sub left_mem_uIcc
  have hdJ : d ∈ J := hJ_sub right_mem_uIcc
  have hγ_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g γ J := fun t ht =>
    (hγ_init.isGeodesicAt (hJ_open.mem_nhds ht)).hasGeodesicEquationAt g
  have hγ_cont : ContinuousOn γ J := by
    obtain ⟨f, hproj, -, hfon⟩ := hγ_init
    have : γ = (fun q : TangentBundle 𝓘(ℝ,ℂ) M => q.proj) ∘ f := funext fun t => (hproj t).symm
    rw [this]
    exact (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ))).comp_continuousOn hfon.continuousOn
  set J_rev : Set ℝ := (fun s : ℝ => d - s) ⁻¹' J with hJr_def
  set η : ℝ → M := fun s => γ (d - s) with hη_def
  have hJr_open : IsOpen J_rev := hJ_open.preimage (continuous_const.sub continuous_id)
  have hJr_eq_img : J_rev = (fun t : ℝ => d - t) '' J := by
    ext s
    constructor
    · intro hs; exact ⟨d - s, hs, sub_sub_cancel d s⟩
    · rintro ⟨t, ht, rfl⟩; show d - (d - t) ∈ J; rwa [sub_sub_cancel]
  have hJr_conn : IsPreconnected J_rev := by
    rw [hJr_eq_img]; exact hJ_conn.image _ (continuous_const.sub continuous_id).continuousOn
  have h0Jr : (0:ℝ) ∈ J_rev := by show d - 0 ∈ J; rwa [sub_zero]
  have hdJr : d ∈ J_rev := by show d - d ∈ J; rwa [sub_self]
  have hη_geo : IsGeodesicOn (I := 𝓘(ℝ,ℂ)) g η J_rev := by
    intro s hs
    have haff := hasGeodesicEquationAt_comp_affine (I := 𝓘(ℝ,ℂ)) (g := g) (γ := γ)
      (c := -1) (d := d) (t := s) (by simpa [sub_eq_add_neg, add_comm] using hγ_geo (d - s) hs)
    have hfun : (fun r : ℝ => γ ((-1) * r + d)) = η := by
      funext r; simp only [hη_def]; ring_nf
    rwa [hfun] at haff
  have hη_cont : ContinuousOn η J_rev :=
    hγ_cont.comp (continuous_const.sub continuous_id).continuousOn (fun _ hs => hs)
  have hη0 : η 0 = p := by
    simp only [hη_def, sub_zero]; exact (hγ_eq hdJ).trans hend
  set w_p : TangentSpace 𝓘(ℝ,ℂ) p := hη0 ▸ mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 (1:ℝ) with hwp_def
  have hwp_eq : (w_p : ℂ) = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 (1:ℝ) := by
    subst hη0; rfl
  have hη_vel0 : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 (1:ℝ) : ℂ) =
      -(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) d (1:ℝ) : ℂ) := by
    have hexp_diff := disk_cut_free_local_expMap_smul_mdiffAt g y u hd_dom
    have hrev : HasFDerivAt (fun s : ℝ => d - s) (0 - ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_const d (0:ℝ)).sub (hasFDerivAt_id (0:ℝ))
    have hcomp := (show HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) (d - 0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) (d - 0)) by
        rw [sub_zero]; exact hexp_diff.hasMFDerivAt).comp (f := fun s : ℝ => d - s) (0:ℝ)
      (hasMFDerivAt_iff_hasFDerivAt.mpr hrev)
    have loc : η =ᶠ[𝓝 (0:ℝ)] fun s => expMap g y ((d - s) • u) := by
      filter_upwards [hJr_open.mem_nhds h0Jr] with s hs
      exact hγ_eq hs
    have hmf := (hcomp.congr_of_eventuallyEq loc).mfderiv
    have hval := congrArg (fun D : ℝ →L[ℝ] ℂ => D (1:ℝ)) hmf
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) η 0 (1:ℝ) : ℂ) =
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) (d - 0) : ℝ →L[ℝ] ℂ)
        ((0 - ContinuousLinearMap.id ℝ ℝ) (1:ℝ)) at hval
    rw [sub_zero, sub_apply, zero_apply, ContinuousLinearMap.id_apply, zero_sub] at hval
    exact hval.trans (map_neg (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) d : ℝ →L[ℝ] ℂ)
      (1:ℝ))
  have hwp_unit : g.inner p w_p w_p = 1 := by
    set V : TangentSpace 𝓘(ℝ,ℂ) p :=
      show ℂ from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun t : ℝ => expMap g y (t • u)) d (1:ℝ)
    have hwp_neg : w_p = -V := hwp_eq.trans hη_vel0
    rw [hwp_neg, map_neg, map_neg, neg_apply, neg_neg]
    exact (disk_cut_free_local_inner_eq_of_eq g hend.symm rfl).trans
      ((disk_cut_free_local_expMap_smul_speedSq g y u hd_dom).trans hu_unit)
  have hη_lift0 : velocityLift (I := 𝓘(ℝ,ℂ)) η 0 = (⟨p, w_p⟩ : TangentBundle 𝓘(ℝ,ℂ) M) := by
    apply TotalSpace.ext hη0
    exact heq_of_eq hwp_eq.symm
  have hη_init : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) g η J_rev p w_p :=
    ⟨velocityLift (I := 𝓘(ℝ,ℂ)) η, DifferentialGeometry.velocityLift_proj (I := 𝓘(ℝ,ℂ)) η,
      hη_lift0, isMIntegralCurveOn_velocityLift (I := 𝓘(ℝ,ℂ)) g hJr_open hη_geo hη_cont⟩
  have hdw_dom : d • w_p ∈ expDomain g p :=
    smul_mem_expDomain_iff.mpr ⟨η, J_rev, hJr_open, hJr_conn, h0Jr, hdJr, hη_init⟩
  set v : ℂ := (normalFrame g p).symm (d • w_p) with hv_def
  have hv_eq : normalFrame g p v = d • w_p := ContinuousLinearEquiv.apply_symm_apply _ _
  have hv_norm : ‖v‖ = d := by
    have h := normalFrame_sqrt g p v
    rw [hv_eq, sqrt_gInner_smul_self (I := 𝓘(ℝ,ℂ)) g p hd.le w_p, hwp_unit, Real.sqrt_one,
      mul_one] at h
    exact h.symm
  refine ⟨v, hv_eq.symm ▸ hdw_dom, hv_norm, ?_⟩
  intro s hs
  have hsd_Jr : s * d ∈ J_rev :=
    hJr_conn.ordConnected.out h0Jr hdJr ⟨mul_nonneg hs.1 hd.le, by nlinarith [hs.2]⟩
  have heq := maximalGeodesic_eqOn g hJr_open hJr_conn h0Jr hη_init hsd_Jr
  rw [framedExpMap_apply, map_smul, hv_eq, smul_smul, expMap_smul, heq]
  simp only [hη_def]
  have h1s_J : (1 - s) * d ∈ J := by
    have : d - s * d = (1 - s) * d := by ring
    rw [← this]; exact hsd_Jr
  have : d - s * d = (1 - s) * d := by ring
  rw [this]
  exact hγ_eq h1s_J

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_local_exists_radial_intermediate
#print axioms TwoAxisHelicoid.disk_cut_free_local_geodesic_extend_match
#print axioms TwoAxisHelicoid.disk_cut_free_local_reverse_geodesic
