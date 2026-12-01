import TwoAxisHelicoid.PStarSurfaceWedgePrep

/-!
# Surface Bridge Module 3B-3B1: Two Radial Minimizing Geodesics & Polar Wedge Selection

Given a `ThinSlabVerticalDisk` `(M, Y, V, r, β₀)`, a `ThinSlabPairGraph` `g`, and a
`ThinSlabOtherHalfData` `oh`, works inside the conformal minimal disk `(V₀, g_m, YV)` from
`thin_slab_conformal_disk_structure d` to construct:

1. Both radial minimizing geodesics `γ₁` (on `g.Ψ`) and `γ₂` (on `oh.Ψ₂`) via
   `pstar_surface_multigraph_radial_ray`, with `u₁ ≠ u₂` (from `oh.disjoint_graphs` at
   `τ = (R_in * s + 2 * t) / 2`).
2. Polar wedge selection `(θ₁, θ₂)` (`θ₁ < θ₂ < θ₁ + 2π`) containing any connected nonempty
   `G_SC ⊆ (oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d < 2 * t}` (`pstar_surface_two_radial_rays`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeRays

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Helper: Polar-Wedge Side Selection for a Connected Set `G_SC` -/

private theorem pstar_wedge_select_side
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [SigmaCompactSpace V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc t r_in : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {oh : ThinSlabOtherHalfData d g}
    (V₀_homeo : V₀ ≃ₜ ℂ) (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hcomp9 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (9 * t)})
    (ht_pos : 0 < t) (hRin_pos : 0 < r_in)
    {u₁ u₂ : ℂ} {L₁ L₂ a₄_1 a₄_2 : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu_ne : u₁ ≠ u₂)
    (hL₁_ge : 2 * t ≤ L₁) (hL₂_ge : 2 * t ≤ L₂)
    (ha₄_1_lt : a₄_1 < r_in) (ha₄_2_lt : a₄_2 < r_in)
    (hray₁_E : ∀ τ ∈ Icc a₄_1 L₁, ιV (framedExpMap g_m yV (τ • u₁)) ∈ oh.E)
    (hray₂_E : ∀ τ ∈ Icc a₄_2 L₂, ιV (framedExpMap g_m yV (τ • u₂)) ∈ oh.E)
    {G_SC : Set V₀} (hG_conn : IsPreconnected G_SC)
    (hG_sub : ∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
      (∀ τ : ℝ, 0 < τ →
        τ • u₁ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∧
        τ • u₂ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t)) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * t), z ≠ 0 →
        z ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t) →
        z ∉ pstarPolarWedgePlane θ₂ (θ₁ + 2 * Real.pi) (2 * t) →
        (∃ τ : ℝ, 0 < τ ∧ z = τ • u₁) ∨ (∃ τ : ℝ, 0 < τ ∧ z = τ • u₂)) ∧
      G_SC ⊆ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) := by
  obtain ⟨θ_a, θ_b, hθ_lt, hθ_2pi, hnot_rays, hdisj_ab, hcover_ab⟩ :=
    pstar_two_directions_wedge_split (R := 2 * t) hu₁ hu₂ hu_ne
  have hcomp3 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t)} :=
    hcomp9.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht_pos]))
  have hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g_m hSmV hIsoV hRegV hMinV yV le_rfl
      hcomp3 isOpen_univ ((Homeomorph.Set.univ V₀).trans V₀_homeo) (subset_univ _)
  have hG_in_union : G_SC ⊆ pstarPolarWedge g_m yV θ_a θ_b (2 * t) ∪
      pstarPolarWedge g_m yV θ_b (θ_a + 2 * Real.pi) (2 * t) := by
    intro q hq
    obtain ⟨hqS, -, hq_gt, hq_lt⟩ := hG_sub q hq
    obtain ⟨z, hz_ball, hz_eq⟩ := hnorm3.surjective q
      (hq_lt.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos])))
    have hz_dist : riemannianEDistOf g_m yV q = ENNReal.ofReal ‖z‖ := by
      rw [← hz_eq]; exact hnorm3.distance z hz_ball
    have hz_gt : r_in < ‖z‖ := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) (hz_dist ▸ hq_gt)
    have hz_lt : ‖z‖ < 2 * t := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hz_dist ▸ hq_lt)
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans hRin_pos hz_gt)
    have hne1 : ∀ τ : ℝ, 0 < τ → z ≠ τ • u₁ := by
      intro τ hτ hz_tau
      have hτ_eq : τ = ‖z‖ := by
        have := congrArg (fun x : ℂ => ‖x‖) hz_tau
        rw [norm_smul, hu₁, mul_one, Real.norm_of_nonneg hτ.le] at this; exact this.symm
      have hτ_mem : τ ∈ Icc a₄_1 L₁ := ⟨by linarith only [hτ_eq, hz_gt, ha₄_1_lt],
        by linarith only [hτ_eq, hz_lt, hL₁_ge]⟩
      exact Set.disjoint_left.mp oh.disjoint_E_SigmaMinus (by rw [← hz_eq, hz_tau]; exact hray₁_E τ hτ_mem) hqS
    have hne2 : ∀ τ : ℝ, 0 < τ → z ≠ τ • u₂ := by
      intro τ hτ hz_tau
      have hτ_eq : τ = ‖z‖ := by
        have := congrArg (fun x : ℂ => ‖x‖) hz_tau
        rw [norm_smul, hu₂, mul_one, Real.norm_of_nonneg hτ.le] at this; exact this.symm
      have hτ_mem : τ ∈ Icc a₄_2 L₂ := ⟨by linarith only [hτ_eq, hz_gt, ha₄_2_lt],
        by linarith only [hτ_eq, hz_lt, hL₂_ge]⟩
      exact Set.disjoint_left.mp oh.disjoint_E_SigmaMinus (by rw [← hz_eq, hz_tau]; exact hray₂_E τ hτ_mem) hqS
    rcases hcover_ab z (mem_ball_zero_iff.mpr hz_lt) hz0 hne1 hne2 with ha | hb
    · exact Or.inl ⟨z, ha, hz_eq⟩
    · exact Or.inr ⟨z, hb, hz_eq⟩
  have hdom3 : ∀ z ∈ ball (0 : ℂ) (3 * t), normalFrame g_m yV z ∈ expDomain g_m yV := fun z hz =>
    framed_exp_domain_of_compact_distance_ball g_m yV hcomp9
      (ball_subset_ball (by linarith only [ht_pos]) hz)
  have nonpos := minimal_nonpos_curv_sectional g_m hSmV hIsoV hRegV hMinV
  let Uexp3 : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * t), isOpen_ball⟩
  have hloc3 : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g_m yV) Uexp3 :=
    (finite_exponential_metric_data g_m yV isOpen_ball hdom3 nonpos).2.2.2.2
  let Φ3 := injectiveLocalPartialChart Uexp3 hloc3 hnorm3.injective
  have hΦ3coe : (Φ3 : ℂ → V₀) = framedExpMap g_m yV :=
    injectiveLocalPartialChart_coe Uexp3 hloc3 hnorm3.injective
  have hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t) :=
    injectiveLocalPartialChart_source Uexp3 hloc3 hnorm3.injective
  have hWa_open : IsOpen (pstarPolarWedge g_m yV θ_a θ_b (2 * t)) := by
    unfold pstarPolarWedge; rw [← hΦ3coe]
    exact image_opens_isOpen Φ3 (U := ⟨pstarPolarWedgePlane θ_a θ_b (2 * t),
      pstarPolarWedgePlane_isOpen hθ_lt hθ_2pi⟩) (by
        rw [hΦ3src]; intro z hz; exact mem_ball_zero_iff.mpr
          (((pstarPolarWedgePlane_iff_arg hθ_lt hθ_2pi z).mp hz).2.1.trans (by linarith only [ht_pos])))
  have hWb_open : IsOpen (pstarPolarWedge g_m yV θ_b (θ_a + 2 * Real.pi) (2 * t)) := by
    unfold pstarPolarWedge; rw [← hΦ3coe]
    exact image_opens_isOpen Φ3 (U := ⟨pstarPolarWedgePlane θ_b (θ_a + 2 * Real.pi) (2 * t),
      pstarPolarWedgePlane_isOpen hθ_2pi (by linarith only [hθ_lt])⟩) (by
        rw [hΦ3src]; intro z hz; exact mem_ball_zero_iff.mpr
          (((pstarPolarWedgePlane_iff_arg hθ_2pi (by linarith only [hθ_lt]) z).mp hz).2.1.trans
            (by linarith only [ht_pos])))
  have hW_disj : Disjoint (pstarPolarWedge g_m yV θ_a θ_b (2 * t))
      (pstarPolarWedge g_m yV θ_b (θ_a + 2 * Real.pi) (2 * t)) := by
    rw [Set.disjoint_left]
    rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz1_b : z₁ ∈ ball (0 : ℂ) (3 * t) := mem_ball_zero_iff.mpr
      (((pstarPolarWedgePlane_iff_arg hθ_lt hθ_2pi z₁).mp hz₁).2.1.trans (by linarith only [ht_pos]))
    have hz2_b : z₂ ∈ ball (0 : ℂ) (3 * t) := mem_ball_zero_iff.mpr
      (((pstarPolarWedgePlane_iff_arg hθ_2pi (by linarith only [hθ_lt]) z₂).mp hz₂).2.1.trans (by linarith only [ht_pos]))
    have hzeq : z₂ = z₁ := hnorm3.injective hz2_b hz1_b heq
    rw [hzeq] at hz₂
    exact Set.disjoint_left.mp hdisj_ab hz₁ hz₂
  have hG_side : G_SC ⊆ pstarPolarWedge g_m yV θ_a θ_b (2 * t) ∨
      G_SC ⊆ pstarPolarWedge g_m yV θ_b (θ_a + 2 * Real.pi) (2 * t) := by
    by_contra hboth; push Not at hboth
    have hne_a : (G_SC ∩ pstarPolarWedge g_m yV θ_a θ_b (2 * t)).Nonempty := by
      obtain ⟨q, hqG, hqnb⟩ := not_subset.mp hboth.2
      rcases hG_in_union hqG with ha | hb
      · exact ⟨q, hqG, ha⟩
      · exact absurd hb hqnb
    have hne_b : (G_SC ∩ pstarPolarWedge g_m yV θ_b (θ_a + 2 * Real.pi) (2 * t)).Nonempty := by
      obtain ⟨q, hqG, hqna⟩ := not_subset.mp hboth.1
      rcases hG_in_union hqG with ha | hb
      · exact absurd ha hqna
      · exact ⟨q, hqG, hb⟩
    obtain ⟨q, -, ha, hb⟩ := hG_conn _ _ hWa_open hWb_open hG_in_union hne_a hne_b
    exact Set.disjoint_left.mp hW_disj ha hb
  rcases hG_side with hG_a | hG_b
  · refine ⟨θ_a, θ_b, hθ_lt, hθ_2pi, fun τ hτ => ⟨(hnot_rays τ hτ).1, (hnot_rays τ hτ).2.2.1⟩,
      fun z hz hz0 hna hnb => by
        by_contra hneither; push Not at hneither
        rcases hcover_ab z hz hz0 (fun τ hτ => hneither.1 τ hτ) (fun τ hτ => hneither.2 τ hτ) with ha | hb
        · exact hna ha
        · exact hnb hb, hG_a⟩
  · have hshift_eq : pstarPolarWedgePlane (θ_a + 2 * Real.pi) (θ_b + 2 * Real.pi) (2 * t) =
        pstarPolarWedgePlane θ_a θ_b (2 * t) := by
      ext z; constructor
      · rintro ⟨ρ, hρ, φ, hφ, rfl⟩
        refine ⟨ρ, hρ, φ - 2 * Real.pi, ⟨by linarith only [hφ.1], by linarith only [hφ.2]⟩, ?_⟩
        simp only [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
        congr 1; rw [show ((φ - 2 * Real.pi : ℝ) : ℂ) * I = (φ : ℂ) * I - (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · rintro ⟨ρ, hρ, φ, hφ, rfl⟩
        refine ⟨ρ, hρ, φ + 2 * Real.pi, ⟨by linarith only [hφ.1], by linarith only [hφ.2]⟩, ?_⟩
        simp only [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
        congr 1; rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * I = (φ : ℂ) * I + (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    refine ⟨θ_b, θ_a + 2 * Real.pi, hθ_2pi, by linarith only [hθ_lt],
      fun τ hτ => ⟨(hnot_rays τ hτ).2.1, (hnot_rays τ hτ).2.2.2⟩,
      fun z hz hz0 hnb hna => by
        rw [hshift_eq] at hna
        by_contra hneither; push Not at hneither
        rcases hcover_ab z hz hz0 (fun τ hτ => hneither.1 τ hτ) (fun τ hτ => hneither.2 τ hτ) with ha | hb
        · exact hna ha
        · exact hnb hb, hG_b⟩

/-! ## Main Two-Ray Theorem & Polar Wedge Selection (`pstar_surface_two_radial_rays`) -/

/-- **Two Radial Minimizing Geodesics + Polar Wedge Selection**:
Inside `(V₀, g_m, YV)` (from `thin_slab_conformal_disk_structure d`), constructs BOTH radial
minimizing geodesics `γ₁` (on `g.Ψ`) and `γ₂` (on `oh.Ψ₂`) from `yV`, proves `u₁ ≠ u₂`, picks the
open wedge `(θ₁, θ₂)` (`θ₁ < θ₂ < θ₁ + 2π`) containing any given connected nonempty
`G_SC ⊆ (oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d < 2 * t}`, and proves the clopen containment
`W_{2 t} ∩ {R_in * s < d < 2 * t} ⊆ U_good`! -/
theorem pstar_surface_two_radial_rays
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hp : ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    -- Conformal minimal disk manifold `(V₀, g_m)` with smooth bijection `ιV : V₀ → V ⊂ M`
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (V₀_homeo : V₀ ≃ₜ ℂ)
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hιV_surjV : ∀ q ∈ V, ∃ v : V₀, ιV v = q)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    -- Connected nonempty `G_SC` inside `(oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d < 2 * t}`
    {G_SC : Set V₀}
    (hG_conn : IsPreconnected G_SC)
    (hG_sub : ∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)) :
    let lam := pstarWedgeLam N ε
    let R₀ := pstarWedgeR0Fac * s
    let r_in := pstarWedgeRin N ε C₁ * s
    ∃ (θ₁ θ₂ : ℝ) (u₁ u₂ : ℂ) (L₁ L₂ a₄_1 a₄_2 : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      θ₁ < θ₂ ∧ θ₂ < θ₁ + 2 * Real.pi ∧
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₁ ≠ u₂ ∧
      2 * t ≤ L₁ ∧ L₁ < 5 * t / 2 ∧ 2 * t ≤ L₂ ∧ L₂ < 5 * t / 2 ∧
      0 < a₄_1 ∧ a₄_1 < r_in ∧ 0 < a₄_2 ∧ a₄_2 < r_in ∧
      (∀ τ : ℝ, 0 < τ →
        τ • u₁ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∧
        τ • u₂ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t)) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * t), z ≠ 0 →
        z ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t) →
        z ∉ pstarPolarWedgePlane θ₂ (θ₁ + 2 * Real.pi) (2 * t) →
        (∃ τ : ℝ, 0 < τ ∧ z = τ • u₁) ∨ (∃ τ : ℝ, 0 < τ ∧ z = τ • u₂)) ∧
      -- Both rays on `[a₄_i, L_i]` lie inside `g.Ψ` / `oh.Ψ₂`'s middle `±(π + 1/10)` turns as radial graphs `φ₁, φ₂`!
      ContinuousOn φ₁ (Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t))) ∧
      ContinuousOn φ₂ (Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t))) ∧
      (∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
        |φ₁ x - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
        ∃ τ ∈ Icc a₄_1 L₁, ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ ((x : ℂ) + (φ₁ x : ℂ) * I)) ∧
      (∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
        |φ₂ x - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
        ∃ τ ∈ Icc a₄_2 L₂, ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ ((x : ℂ) + (φ₂ x : ℂ) * I)) ∧
      (∀ τ ∈ Icc a₄_1 L₁, ∃ w : ℂ, Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
        w.im = φ₁ w.re ∧ |w.im - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
        ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ w) ∧
      (∀ τ ∈ Icc a₄_2 L₂, ∃ w : ℂ, Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
        w.im = φ₂ w.re ∧ |w.im - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
        ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ w) ∧
      -- `G_SC ⊆ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t)`!
      G_SC ⊆ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) := by
  let YV : V₀ → Fin 3 → ℝ := Y ∘ ιV
  set lam : ℝ := pstarWedgeLam N ε
  set R₀ : ℝ := pstarWedgeR0Fac * s
  set r_in : ℝ := pstarWedgeRin N ε C₁ * s
  have hs : 0 < s := hp.s_pos
  have hpi := Real.pi_pos
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ lam := pstarWedgeLam_ge_32 N ε
  have hlam_pos : 0 < lam := by linarith only [hlam32]
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hRin_ge : 2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 200 ≤ pstarWedgeRin N ε C₁ :=
    pstarWedgeRin_ge_core N ε C₁
  have hChs_ge : 288048 ≤ cm4HalfStableFactor := cm4HalfStableFactor_gt_288048
  have hRca_ge8 : 8 ≤ pstarSurfaceCoreRadius C₁ := pstarSurfaceCoreRadius_ge_8 C₁
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have ht_pos : 0 < t := by
    have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by
      simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
    linarith only [h1, hRin_pos]
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hC_curv_pos : 0 < pstarInterleavedCurvConst N ε := pstarInterleavedCurvConst_pos hN1 hε0
  have hRloc_pos : 0 < R_loc := by
    have : 0 < pstarWedgeRlocFac N ε * C₂ * t := by unfold pstarWedgeRlocFac; positivity
    linarith only [this, hRloc_hi]
  have hRlocFac_gt : 512 < pstarWedgeRlocFac N ε := by
    unfold pstarWedgeRlocFac
    have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
    have h2 : 32 ≤ pstarWedgeLam N ε := hlam32
    nlinarith only [h1, h2]
  have h9t_lt_Rloc : 9 * t < R_loc := by
    have h1 : 512 * C₂ < pstarWedgeRlocFac N ε * C₂ := mul_lt_mul_of_pos_right hRlocFac_gt hC₂_pos
    have h2 : 512 * C₂ * t < pstarWedgeRlocFac N ε * C₂ * t := mul_lt_mul_of_pos_right h1 ht_pos
    nlinarith only [h2, hC₂, ht_pos, hRloc_hi]
  -- Step 1: Choose dyadic `k : ℕ` so `R₂ := 2 ^ (k + 1) * R₀` satisfies all UTS & interleaved hypotheses!
  set L_req : ℝ := lam * t
  have hLreq_pos : 0 < L_req := mul_pos hlam_pos ht_pos
  have h4lam_t : 4 * lam * R₀ < t := by
    have h1 : 16 * lam * pstarWedgeR0Fac ≤ pstarWedgeRin N ε C₁ := by
      unfold pstarWedgeRin
      have hca := pstarSurfaceCoreRadius_pos C₁
      have h16pi : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
      linarith only [hca, hChs_ge, h16pi]
    have h2 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by
      simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
    have h1s : 16 * lam * R₀ ≤ pstarWedgeRin N ε C₁ * s := by
      have hm := mul_le_mul_of_nonneg_right h1 hs.le
      dsimp only [R₀]; linarith only [hm]
    nlinarith only [h1s, h2, hlam_pos, hR₀_pos]
  have hratio_gt1 : 1 < 32 * L_req / R₀ := by
    rw [one_lt_div hR₀_pos]
    have h1 : R₀ < t := by nlinarith only [h4lam_t, hlam32, hR₀_pos]
    have h2 : R₀ < L_req := by dsimp only [L_req]; nlinarith only [h1, hlam32, ht_pos]
    linarith only [h2, hR₀_pos]
  set k : ℕ := Nat.ceil (Real.logb 2 (32 * L_req / R₀))
  set R₂ : ℝ := 2 ^ (k + 1) * R₀
  have h2k_lo : 32 * L_req ≤ 2 ^ k * R₀ := by
    have hlog_le : Real.logb 2 (32 * L_req / R₀) ≤ (k : ℝ) := Nat.le_ceil _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
    exact (div_le_iff₀ hR₀_pos).mp hpow
  have h2k_hi : 2 ^ k * R₀ < 64 * L_req := by
    have hlog_pos : 0 < Real.logb 2 (32 * L_req / R₀) := Real.logb_pos (by norm_num) hratio_gt1
    have hlt : (k : ℝ) < Real.logb 2 (32 * L_req / R₀) + 1 := Nat.ceil_lt_add_one hlog_pos.le
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      Real.rpow_one, Real.rpow_natCast] at hpow
    have hmul : (2 : ℝ) ^ k * R₀ < (32 * L_req / R₀) * 2 * R₀ := mul_lt_mul_of_pos_right hpow hR₀_pos
    rw [show (32 * L_req / R₀) * 2 * R₀ = 64 * L_req by field_simp [hR₀_pos.ne']; ring] at hmul
    exact hmul
  have hR₂_ge : pstarFourthRootRatio (pstarInterleavedCurvConst N ε) * t ≤ R₂ := by
    have hR2_eq : R₂ = 2 * (2 ^ k * R₀) := by dsimp only [R₂]; ring
    have hrat : pstarFourthRootRatio (pstarInterleavedCurvConst N ε) ≤ lam := pstarWedgeLam_ge_ratio N ε
    have h1 : pstarFourthRootRatio (pstarInterleavedCurvConst N ε) * t ≤ L_req :=
      mul_le_mul_of_nonneg_right hrat ht_pos.le
    linarith only [hR2_eq, h2k_lo, h1, hLreq_pos]
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; positivity
  have hexp1_lt : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlong : Real.log R₀ + 4 ≤ Real.log R₂ := by
    have hexp4 : Real.exp 4 < 64 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      exact (pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    have hle : R₀ * Real.exp 4 ≤ R₂ := by
      have hR2_eq : R₂ = 2 * (2 ^ k * R₀) := by dsimp only [R₂]; ring
      have h1 : R₀ < L_req := by
        have ht1 : R₀ < t := by nlinarith only [h4lam_t, hlam32, hR₀_pos]
        dsimp only [L_req]; nlinarith only [ht1, hlam32, ht_pos]
      nlinarith only [hR2_eq, h2k_lo, h1, hexp4, hR₀_pos]
    rw [← Real.log_exp 4, ← Real.log_mul hR₀_pos.ne' (Real.exp_pos 4).ne']
    exact Real.log_le_log (by positivity) hle
  have hR₀_lo : Real.log R₀ + 3 ≤ Real.log (lam * R₀) := by
    have hexp3 : Real.exp 3 < 32 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact (pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    rw [← Real.log_exp 3, ← Real.log_mul hR₀_pos.ne' (Real.exp_pos 3).ne']
    exact Real.log_le_log (by positivity) (by nlinarith only [hexp3, hlam32, hR₀_pos])
  have hR₂_hi : Real.log (4 * t) ≤ Real.log R₂ - 3 := by
    have hexp3 : Real.exp 3 < 32 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact (pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    have hle : (4 * t) * Real.exp 3 ≤ R₂ := by
      have hR2_eq : R₂ = 2 * (2 ^ k * R₀) := by dsimp only [R₂]; ring
      dsimp only [L_req] at h2k_lo
      nlinarith only [hR2_eq, h2k_lo, hlam32, hexp3, ht_pos]
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp] at h1
    linarith only [h1]
  have hlow₂ : 3 * s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ := by
    dsimp only [R₀, pstarWedgeR0Fac]
    rw [← mul_assoc, ← Real.exp_add, show -(utsGrowthSheets + 1) + (utsGrowthSheets + 2) = 1 by ring]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith only [he1, hs]
  have hhigh₂ : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (4 * C₂) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * C₂)]
    have he_le : Real.exp (utsGrowthSheets + 1) ≤ Real.exp (utsGrowthSheets + 2) :=
      Real.exp_le_exp.mpr (by linarith only)
    have h1 : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) * (4 * C₂) ≤
        Real.exp (utsGrowthSheets + 2) * (64 * L_req) * (4 * C₂) :=
      mul_le_mul_of_nonneg_right (mul_le_mul he_le h2k_hi.le (by positivity) (Real.exp_pos _).le)
        (by positivity)
    have h2 : Real.exp (utsGrowthSheets + 2) * (64 * L_req) * (4 * C₂) =
        256 * Real.exp (utsGrowthSheets + 2) * lam * C₂ * t := by dsimp only [L_req]; ring
    have h3 : 256 * Real.exp (utsGrowthSheets + 2) * lam * C₂ * t ≤
        pstarWedgeRlocFac N ε * C₂ * t := by
      unfold pstarWedgeRlocFac
      have hnn : 0 ≤ Real.exp (utsGrowthSheets + 2) * lam * C₂ * t := by positivity
      nlinarith only [hnn]
    linarith only [h1, h2, h3, hRloc_hi]
  -- Step 2: Lift `g.Ψ` and `oh.Ψ₂` into `V₀` (using `g.mapsTo_comp` and `oh.mapsTo_comp₂`),
  -- and check all hypotheses of `pstar_surface_multigraph_radial_ray` for BOTH!
  classical
  let Ψ₁V : ℂ → V₀ := fun w =>
    if hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N then
      (hιV_surjV (g.Ψ w) (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1).choose
    else yV
  let Ψ₂V : ℂ → V₀ := fun w =>
    if hw : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) then
      (hιV_surjV (oh.Ψ₂ w) (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w hw)).1).choose
    else yV
  have hΨ₁V_val : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ιV (Ψ₁V w) = g.Ψ w :=
    fun w hw => by
      dsimp only [Ψ₁V]; simp only [hw, ↓reduceDIte]
      exact (hιV_surjV (g.Ψ w) (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1).choose_spec
  have hΨ₂V_val : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), ιV (Ψ₂V w) = oh.Ψ₂ w :=
    fun w hw => by
      dsimp only [Ψ₂V]; simp only [hw, ↓reduceDIte]
      exact (hιV_surjV (oh.Ψ₂ w) (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w hw)).1).choose_spec
  have hΨ₁V_cont : ContinuousOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) := by
    rw [hEmbV.isInducing.continuousOn_iff]
    exact (d.closedEmbedding.continuous.comp_continuousOn g.mg.continuous).congr
      (fun w hw => by change Y (ιV (Ψ₁V w)) = Y (g.Ψ w); rw [hΨ₁V_val w hw])
  have hΨ₂V_cont : ContinuousOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)) := by
    rw [hEmbV.isInducing.continuousOn_iff]
    exact (d.closedEmbedding.continuous.comp_continuousOn oh.mg₂.continuous).congr
      (fun w hw => by change Y (ιV (Ψ₂V w)) = Y (oh.Ψ₂ w); rw [hΨ₂V_val w hw])
  have hmg₁V : AlmostFlatMultigraph (fun q : V₀ => YV q - YV yV) (surfaceCurvatureScale YV)
      g.T Ψ₁V g.u (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := g.mg.orthogonal
      continuous := hΨ₁V_cont
      smooth := g.mg.smooth
      minimal := g.mg.minimal
      graph := fun w hw => by dsimp only [YV]; rw [Function.comp_apply, Function.comp_apply, hΨ₁V_val w hw, hιV_y]; exact g.mg.graph w hw
      gradient := g.mg.gradient
      curvature := fun w hw => by rw [hCurvV, hΨ₁V_val w hw]; exact g.mg.curvature w hw }
  have hmg₂V : AlmostFlatMultigraph (fun q : V₀ => YV q - YV yV) (surfaceCurvatureScale YV)
      g.T Ψ₂V oh.u₂ (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) (1 / 1000) :=
    { orthogonal := oh.mg₂.orthogonal
      continuous := hΨ₂V_cont
      smooth := oh.mg₂.smooth
      minimal := oh.mg₂.minimal
      graph := fun w hw => by dsimp only [YV]; rw [Function.comp_apply, Function.comp_apply, hΨ₂V_val w hw, hιV_y]; exact oh.mg₂.graph w hw
      gradient := oh.mg₂.gradient
      curvature := fun w hw => by rw [hCurvV, hΨ₂V_val w hw]; exact oh.mg₂.curvature w hw }
  have hinj₁V : InjOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
    fun w₁ hw₁ w₂ hw₂ h => g.injOn hw₁ hw₂ (by
      have := congrArg ιV h; rwa [hΨ₁V_val w₁ hw₁, hΨ₁V_val w₂ hw₂] at this)
  have hinj₂V : InjOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)) :=
    fun w₁ hw₁ w₂ hw₂ h => oh.injOn₂ hw₁ hw₂ (by
      have := congrArg ιV h; rwa [hΨ₂V_val w₁ hw₁, hΨ₂V_val w₂ hw₂] at this)
  -- Core chord-arc bound (`pstar_surface_chord_arc_core`): every `q ∈ Σ_{y, 8 s}` has `d_g(yV, q) < R_ca * s`.
  have hcore_ca : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
    intro q hq
    have hR1_le : pstarSurfaceCoreRadius C₁ ≤ pstarWedgeR1 N ε C₁ := by
      unfold pstarWedgeR1; linarith only [hRin_ge, hRca_ge8, hChs_ge]
    have hp_ca : ThinSlabPairIII11 d C₁ (pstarSurfaceCoreRadius C₁) y s := hp.mono hR1_le
    have hca_lt : (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) * s < R_loc := by
      have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by
        simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
      have h2 : pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1 ≤ pstarWedgeRin N ε C₁ := by
        linarith only [hRin_ge, hRca_ge8, hChs_ge]
      have h3 : (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) * s ≤ pstarWedgeRin N ε C₁ * s :=
        mul_le_mul_of_nonneg_right h2 hs.le
      linarith only [h1, h3, h9t_lt_Rloc, hRin_pos, ht_pos]
    have hca_ed := (pstar_surface_chord_arc_core d hC₁_pos hp_ca
      (by linarith only [hRloc_ball, hca_lt])).1 (ιV q) hq
    have hca_r : dist (coordinateToEuclidean (Y (ιV yV))) 0 + (pstarSurfaceCoreRadius C₁ - 1) * s < 2 * r := by
      rw [hιV_y]; nlinarith only [hRloc_ball, hca_lt, hChs_ge, hs]
    have h1 := (hEdistV yV (by nlinarith only [hRca_ge8, hs]) hca_r q).mpr (by rw [hιV_y]; exact hca_ed)
    exact h1.trans ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hRca_ge8, hs])).mpr (by linarith only [hs]))
  -- Height bounds on `[log(lam R₀) - 1, log(4 t) + 1]`: `|u w| ≤ (1 / 10) * e^{w.re}`!
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]
    have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by
      simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
    have hs_lt_t : s < t := by nlinarith only [h1, hRin_ge, hRca_ge8, hChs_ge, hs]
    have h2 : 8 * s * C₂ < 8 * C₂ * t := by nlinarith only [hs_lt_t, hC₂_pos]
    have h3 : 8 * C₂ * t < R_loc := by
      have ha : 512 * C₂ < pstarWedgeRlocFac N ε * C₂ := mul_lt_mul_of_pos_right hRlocFac_gt hC₂_pos
      have hb : 512 * C₂ * t < pstarWedgeRlocFac N ε * C₂ * t := mul_lt_mul_of_pos_right ha ht_pos
      nlinarith only [hb, hC₂, ht_pos, hRloc_hi]
    linarith only [h2, h3]
  have hhts := pstar_wedge_graphs_height_le d g oh hs hε0 hNε h4s_lt
  have h4t_lt_R4 : 4 * t < R_loc / (4 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]
    have h1 : 16 < pstarWedgeRlocFac N ε := by linarith only [hRlocFac_gt]
    have h2 : 16 * C₂ < pstarWedgeRlocFac N ε * C₂ := mul_lt_mul_of_pos_right h1 hC₂_pos
    have h3 : 16 * C₂ * t < pstarWedgeRlocFac N ε * C₂ * t := mul_lt_mul_of_pos_right h2 ht_pos
    linarith only [h3, hRloc_hi]
  have h4t_lt_R2 : 4 * t < R_loc / (2 * C₂) :=
    h4t_lt_R4.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))
  have h3s4_lt : 3 * s / 4 < lam * R₀ / 2 := by
    have hR0_gt : s < R₀ := by dsimp only [R₀]; nlinarith only [hR₀Fac_gt, hs]
    nlinarith only [hlam32, hR0_gt, hs]
  have hs4_lt : s / 4 < lam * R₀ / 2 := by linarith only [h3s4_lt, hs]
  have hcomp9 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (9 * t)} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [hRloc_ball, h9t_lt_Rloc])
  -- Anchor distance at `w₀` for `g.Ψ` and `oh.Ψ₂`:
  have hanchor₁_0 : ∃ θ₀, g.α < θ₀ ∧ θ₀ < g.α + 2 * Real.pi * (N : ℝ) ∧
      riemannianEDistOf g_m yV (Ψ₁V ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) <
        ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
    obtain ⟨θ₀, hlo, hhi, hnear⟩ := g.near_center
    have hw₀ : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by linarith only [h4s_lt, hs]),
       by simp; exact hlo, by simp; exact hhi⟩
    have hnear_d := dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hnear
    refine ⟨θ₀, hlo, hhi, hcore_ca _ ?_⟩
    rw [hΨ₁V_val _ hw₀]
    exact oh.Ehat_inner_sub_comp _ (oh.graph_sub_Ehat _ hw₀)
      (by rw [dist_comm]; linarith only [hnear_d, hs])
  have hanchor₂_0 : ∃ θ₂, oh.α₂ < θ₂ ∧ θ₂ < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) ∧
      riemannianEDistOf g_m yV (Ψ₂V ((Real.log s : ℂ) + (θ₂ : ℂ) * I)) <
        ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
    obtain ⟨θ₂, hlo, hhi, hcomp4⟩ := oh.near_center₂
    have hw₂ : (Real.log s : ℂ) + (θ₂ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by
         have h1 : 4 * s < 4 * t := by
           have : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
           nlinarith only [this, hRin_ge, hRca_ge8, hChs_ge, hs]
         linarith only [h1, h4t_lt_R4, hs]),
       by simp; exact hlo, by simp; exact hhi⟩
    refine ⟨θ₂, hlo, hhi, hcore_ca _ ?_⟩
    rw [hΨ₂V_val _ hw₂]
    exact oh.Ehat_inner_sub_comp _ (oh.graph₂_sub_Ehat _ hw₂)
      (lt_trans (mem_ball.mp (connectedComponentIn_subset _ _ hcomp4).2) (by linarith only [hs]))
  obtain ⟨θ₀_1, hθ₀_1_lo, hθ₀_1_hi, hanc1⟩ := hanchor₁_0
  obtain ⟨θ₀_2, hθ₀_2_lo, hθ₀_2_hi, hanc2⟩ := hanchor₂_0
  -- Curvature decay on `g.Ψ` and `oh.Ψ₂` with the SAME constant `pstarInterleavedCurvConst N ε`!
  have hcurv₁ := pstar_surface_uts_fourth_root_curvature d g hN hs hR₀_pos hε0 hε1000 htiny hlong
    (by linarith only [hlow₂, hs])
    (hhigh₂.trans (div_le_div_of_nonneg_left hRloc_pos.le (by positivity) (by linarith only [hC₂])))
  have hcurv₂ := pstar_surface_interleaved_curvature_decay d g oh hN hs hR₀_pos hC₂_pos hRloc_pos
    hε0 hε1000 htiny hlong (by linarith only [hlow₂, hs])
    (hhigh₂.trans (div_le_div_of_nonneg_left hRloc_pos.le (by positivity) (by linarith only [hC₂])))
  have hmid₁ : g.α + 8 * Real.pi ≤ pstarMidAngle g.α N ∧
      pstarMidAngle g.α N + 8 * Real.pi ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hm := pstar_midAngle_margins (α := g.α) (N := N) hN
    exact ⟨by nlinarith only [hm.2.2.1, utsGrowthSheets_gt_ten, hpi],
           by nlinarith only [hm.2.2.2, utsGrowthSheets_gt_ten, hpi]⟩
  have hmid₂ : oh.α₂ + 8 * Real.pi ≤ pstarMidAngle oh.α₂ (N - 2) ∧
      pstarMidAngle oh.α₂ (N - 2) + 8 * Real.pi ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set m : ℤ := Int.floor ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi))
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) :=
      (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hm_gt : oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) < ((m : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have heq : pstarMidAngle oh.α₂ (N - 2) = (m : ℝ) * (2 * Real.pi) := by
      unfold pstarMidAngle pstarMidTurnIndex; push_cast; ring
    have hN2 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
      have h2le : 2 ≤ N := by
        have : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
        exact_mod_cast this
      rw [Nat.cast_sub h2le]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
    rw [heq]
    exact ⟨by nlinarith only [hm_gt, hN2, hpi], by nlinarith only [hm_le, hN2, hpi]⟩
  have hlamR₀_pos : 0 < lam * R₀ := mul_pos hlam_pos hR₀_pos
  have h32_lt_lamR0f : 32 < lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
  have hs_le_lamR₀ : s ≤ lam * R₀ := by dsimp only [R₀]; nlinarith only [h32_lt_lamR0f, hs]
  -- Helper: `e^{w.re} ≥ lam * R₀ / e` implies `3 * s + ε * e^{w.re} ≤ (1 / 10) * e^{w.re}`.
  have hht_tenth : ∀ x : ℝ, Real.log (lam * R₀) - 1 ≤ x → 3 * s + ε * Real.exp x ≤ (1 / 10 : ℝ) * Real.exp x := by
    intro x hx
    have hexp_ge : 32 * s ≤ Real.exp x := by
      have h1 : lam * R₀ / Real.exp 1 ≤ Real.exp x := by
        rw [← Real.exp_log hlamR₀_pos, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr hx
      have h2 : 32 * s * Real.exp 1 ≤ lam * R₀ := by
        dsimp only [R₀, pstarWedgeR0Fac]
        have h3 : Real.exp 1 ≤ Real.exp (utsGrowthSheets + 2) :=
          Real.exp_le_exp.mpr (by linarith only [utsGrowthSheets_gt_ten])
        have h4 : 32 * Real.exp 1 ≤ lam * Real.exp (utsGrowthSheets + 2) :=
          mul_le_mul hlam32 h3 (Real.exp_pos 1).le hlam_pos.le
        have h5 := mul_le_mul_of_nonneg_right h4 hs.le
        linarith only [h5]
      have h3 : 32 * s ≤ lam * R₀ / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr h2
      linarith only [h1, h3]
    nlinarith only [hexp_ge, hε1000, hs]
  -- Step 3: Invoke `pstar_surface_multigraph_radial_ray` on `g.Ψ` and `oh.Ψ₂`!
  have hray₁ := pstar_surface_multigraph_radial_ray (θ_mid := pstarMidAngle g.α N) (lam := lam)
    g_m hEmbV hSmV hIsoV hRegV hMinV V₀_homeo yV
    hmg₁V hinj₁V hε0.le hε1000 hC_curv_pos hR₀_pos ht_pos hRin_pos
    (pstarWedgeLam_ge_ratio N ε) hR₂_ge h4lam_t (by positivity) hs4_lt h4t_lt_R2 hR₀_lo hR₂_hi
    (by linarith only [hmid₁.1, hpi]) (by linarith only [hmid₁.2, hpi])
    (fun w hw_lo hw_hi hw_im => (hhts.1 w ⟨(by
        have h2 : s / 4 * Real.exp 1 < lam * R₀ := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          dsimp only [R₀]; nlinarith only [he, h32_lt_lamR0f, hs]
        have h3 := Real.log_lt_log (by positivity) h2
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h3
        linarith only [h3, hw_lo]),
      (by
        have h2 : 4 * t * Real.exp 1 < R_loc / (2 * C₂) := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h3 : 12 * t < R_loc / (2 * C₂) := by
            rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]
            have hf : 24 < pstarWedgeRlocFac N ε := by linarith only [hRlocFac_gt]
            have ha : 24 * C₂ < pstarWedgeRlocFac N ε * C₂ := mul_lt_mul_of_pos_right hf hC₂_pos
            have hb : 24 * C₂ * t < pstarWedgeRlocFac N ε * C₂ * t := mul_lt_mul_of_pos_right ha ht_pos
            linarith only [hb, hRloc_hi]
          nlinarith only [he, h3, ht_pos]
        have h3 := Real.log_lt_log (by positivity) h2
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h3
        linarith only [h3, hw_hi]),
      (by have := abs_le.mp hw_im; linarith only [this.1, hmid₁.1, hpi]),
      (by have := abs_le.mp hw_im; linarith only [this.2, hmid₁.2, hpi])⟩).trans (hht_tenth w.re hw_lo))
    (fun w hw_lo hw_hi hw_im => by
      have hw_in : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by have h1 : Real.log (s / 4) < Real.log R₀ := Real.log_lt_log (by positivity) (by dsimp only [R₀]; nlinarith only [hR₀Fac_gt, hs])
            linarith only [h1, hw_lo],
         by have h1 : Real.log R₂ - 3 < Real.log (R_loc / (2 * C₂)) := by
              have h2 : R₂ ≤ R_loc / (2 * C₂) := by
                have hR2_eq : R₂ = 2 * (2 ^ k * R₀) := by dsimp only [R₂]; ring
                have he1 : 1 ≤ Real.exp (utsGrowthSheets + 1) := Real.one_le_exp (by linarith only [utsGrowthSheets_gt_ten])
                have h3 : 2 ^ k * R₀ ≤ R_loc / (4 * C₂) :=
                  le_trans (by nlinarith only [he1, h2k_lo, hLreq_pos]) hhigh₂
                linarith only [hR2_eq, h3, show 2 * (R_loc / (4 * C₂)) = R_loc / (2 * C₂) by ring]
              linarith only [Real.log_le_log hR₂_pos h2]
            linarith only [h1, hw_hi],
         by have := abs_le.mp hw_im; linarith only [this.1, hmid₁.1, hpi],
         by have := abs_le.mp hw_im; linarith only [this.2, hmid₁.2, hpi]⟩
      rw [hCurvV, hΨ₁V_val w hw_in]
      exact hcurv₁ w (by linarith only [hw_lo]) (by linarith only [hw_hi]) hw_im)
    (fun w hw_lo hw_hi hw_im => by
      have hw_in : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨(Real.log_lt_log (by positivity) (by linarith only [hs4_lt, hlamR₀_pos])).trans_le hw_lo,
         hw_hi.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4lam_t, h4t_lt_R2, ht_pos])),
         by have := abs_le.mp hw_im; linarith only [this.1, hmid₁.1, hpi],
         by have := abs_le.mp hw_im; linarith only [this.2, hmid₁.2, hpi]⟩
      have hd := pstar_wedge_graph_dist_bound g_m hEmbV hSmV hIsoV hRegV yV hmg₁V hs (by linarith only [hRca_ge8]) hε0.le hε1000
        (by positivity) (by linarith only [hs]) (by linarith only [h4s_lt, hs]) hθ₀_1_lo hθ₀_1_hi
        hanc1 hw_in ((Real.log_le_log hs hs_le_lamR₀).trans hw_lo)
      refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
      have hexp_le : Real.exp w.re ≤ 4 * lam * R₀ := by
        rw [← Real.exp_log (by positivity : 0 < 4 * lam * R₀)]; exact Real.exp_le_exp.mpr hw_hi
      have h1 : (1 + ε) * Real.exp w.re ≤ 8 * lam * pstarWedgeR0Fac * s := by
        have h1a : 1 + ε ≤ 2 := by linarith only [hε1000]
        have h1b : Real.exp w.re ≤ 4 * lam * pstarWedgeR0Fac * s := by
          dsimp only [R₀] at hexp_le; linarith only [hexp_le]
        have h1c := mul_le_mul h1a h1b (Real.exp_pos _).le (by norm_num)
        linarith only [h1c]
      have h2 : 0 ≤ (pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 12 * Real.pi * (N : ℝ) +
          8 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s := by
        have hRca0 : 0 ≤ pstarSurfaceCoreRadius C₁ := by linarith only [hRca_ge8]
        have hChs0 : 0 ≤ cm4HalfStableFactor := by linarith only [hChs_ge]
        have hR0f0 : 0 ≤ pstarWedgeR0Fac := by linarith only [hR₀Fac_gt]
        have hlam0 : 0 ≤ pstarWedgeLam N ε := by linarith only [pstarWedgeLam_ge_32 N ε]
        positivity
      have h1' : (1 + ε) * Real.exp w.re ≤ 8 * pstarWedgeLam N ε * pstarWedgeR0Fac * s := h1
      dsimp only [r_in, pstarWedgeRin]
      have hexp_eq : (2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
          16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s =
          pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s +
            8 * pstarWedgeLam N ε * pstarWedgeR0Fac * s +
            (pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 12 * Real.pi * (N : ℝ) +
              8 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s := by ring
      linarith only [h1', h2, hexp_eq])
    (by
      set w_end := (Real.log (2 * t) : ℂ) + (pstarMidAngle g.α N : ℂ) * I
      have hw_in : w_end ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp [w_end]; exact Real.log_lt_log (by positivity) (by linarith only [h4lam_t, hlamR₀_pos, hs4_lt]),
         by simp [w_end]; exact Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R2, ht_pos]),
         by simp [w_end]; linarith only [hmid₁.1, hpi], by simp [w_end]; linarith only [hmid₁.2, hpi]⟩
      have hd := pstar_wedge_graph_dist_bound g_m hEmbV hSmV hIsoV hRegV yV hmg₁V hs (by linarith only [hRca_ge8]) hε0.le hε1000
        (by positivity) (by linarith only [hs]) (by linarith only [h4s_lt, hs]) hθ₀_1_lo hθ₀_1_hi
        hanc1 hw_in (by simp [w_end]; exact Real.log_le_log hs (by
          have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
          have h2 : s ≤ pstarWedgeRin N ε C₁ * s := le_mul_of_one_le_left hs.le (by linarith only [hRin_ge, hRca_ge8, hChs_ge])
          linarith only [h1, h2, hs]))
      refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
      have hre : Real.exp w_end.re = 2 * t := by simp [w_end, Real.exp_log (by positivity : 0 < 2 * t)]
      rw [hre]
      have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
      have h2 : pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s ≤ pstarWedgeRin N ε C₁ * s := by
        have h3 : pstarSurfaceCoreRadius C₁ + 4 * Real.pi * (N : ℝ) ≤ pstarWedgeRin N ε C₁ := by
          unfold pstarWedgeRin
          have hlam0 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by
            have := pstarWedgeLam_ge_32 N ε; have := pstarWedgeR0Fac_gt_one; positivity
          have hpiN : 0 ≤ 12 * Real.pi * (N : ℝ) := by positivity
          linarith only [hRca_ge8, hChs_ge, hlam0, hpiN]
        have := mul_le_mul_of_nonneg_right h3 hs.le
        linarith only [this]
      have hεt : (1 + ε) * (2 * t) ≤ (1 + 1 / 1000) * (2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε1000]) (by linarith only [ht_pos])
      linarith only [h1, h2, hεt, ht_pos])
    hcomp9
  have hray₂ := pstar_surface_multigraph_radial_ray (θ_mid := pstarMidAngle oh.α₂ (N - 2)) (lam := lam)
    g_m hEmbV hSmV hIsoV hRegV hMinV V₀_homeo yV
    hmg₂V hinj₂V (by norm_num) le_rfl hC_curv_pos hR₀_pos ht_pos hRin_pos
    (pstarWedgeLam_ge_ratio N ε) hR₂_ge h4lam_t (by positivity) h3s4_lt h4t_lt_R4 hR₀_lo hR₂_hi
    (by linarith only [hmid₂.1, hpi]) (by linarith only [hmid₂.2, hpi])
    (fun w hw_lo hw_hi hw_im => (hhts.2 w ⟨(by
        have h2 : 3 * s / 4 * Real.exp 1 < lam * R₀ := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          dsimp only [R₀]; nlinarith only [he, h32_lt_lamR0f, hs]
        have h3 := Real.log_lt_log (by positivity) h2
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h3
        linarith only [h3, hw_lo]),
      (by
        have h2 : 4 * t * Real.exp 1 < R_loc / (4 * C₂) := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h3 : 12 * t < R_loc / (4 * C₂) := by
            rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]
            have hf : 48 < pstarWedgeRlocFac N ε := by linarith only [hRlocFac_gt]
            have ha : 48 * C₂ < pstarWedgeRlocFac N ε * C₂ := mul_lt_mul_of_pos_right hf hC₂_pos
            have hb : 48 * C₂ * t < pstarWedgeRlocFac N ε * C₂ * t := mul_lt_mul_of_pos_right ha ht_pos
            linarith only [hb, hRloc_hi]
          nlinarith only [he, h3, ht_pos]
        have h3 := Real.log_lt_log (by positivity) h2
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h3
        linarith only [h3, hw_hi]),
      (by have := abs_le.mp hw_im; linarith only [this.1, hmid₂.1, hpi]),
      (by have := abs_le.mp hw_im; linarith only [this.2, hmid₂.2, hpi])⟩).trans (hht_tenth w.re hw_lo))
    (fun w hw_lo hw_hi hw_im => by
      have hw_in : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
        ⟨by have h1 : Real.log (3 * s / 4) < Real.log R₀ := Real.log_lt_log (by positivity) (by dsimp only [R₀]; nlinarith only [hR₀Fac_gt, hs])
            linarith only [h1, hw_lo],
         by have h1 : Real.log R₂ - 3 < Real.log (R_loc / (4 * C₂)) := by
              have h2 : R₂ / Real.exp 3 < R_loc / (4 * C₂) := by
                have hR2_eq : R₂ = 2 * (2 ^ k * R₀) := by dsimp only [R₂]; ring
                have he3 : 2 < Real.exp 3 := by linarith only [Real.add_one_le_exp (3 : ℝ)]
                have he1 : 1 ≤ Real.exp (utsGrowthSheets + 1) := Real.one_le_exp (by linarith only [utsGrowthSheets_gt_ten])
                have h3 : 2 ^ k * R₀ ≤ R_loc / (4 * C₂) :=
                  le_trans (by nlinarith only [he1, h2k_lo, hLreq_pos]) hhigh₂
                rw [div_lt_iff₀ (Real.exp_pos 3)]; nlinarith only [hR2_eq, he3, h3, h2k_lo, hLreq_pos]
              have h3 := Real.log_lt_log (by positivity) h2
              rw [Real.log_div hR₂_pos.ne' (Real.exp_pos 3).ne', Real.log_exp] at h3; exact h3
            linarith only [h1, hw_hi],
         by have := abs_le.mp hw_im; linarith only [this.1, hmid₂.1, hpi],
         by have := abs_le.mp hw_im; linarith only [this.2, hmid₂.2, hpi]⟩
      rw [hCurvV, hΨ₂V_val w hw_in]
      exact hcurv₂ w hw_lo hw_hi hw_im)
    (fun w hw_lo hw_hi hw_im => by
      have hw_in : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
        ⟨(Real.log_lt_log (by positivity) (by linarith only [h3s4_lt, hlamR₀_pos])).trans_le hw_lo,
         hw_hi.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4lam_t, h4t_lt_R4, ht_pos])),
         by have := abs_le.mp hw_im; linarith only [this.1, hmid₂.1, hpi],
         by have := abs_le.mp hw_im; linarith only [this.2, hmid₂.2, hpi]⟩
      have hs_le_t : s ≤ t := by
        have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
        have h2 : s ≤ pstarWedgeRin N ε C₁ * s := le_mul_of_one_le_left hs.le (by linarith only [hRin_ge, hRca_ge8, hChs_ge])
        linarith only [h1, h2, hs]
      have hd := pstar_wedge_graph_dist_bound g_m hEmbV hSmV hIsoV hRegV yV hmg₂V hs (by linarith only [hRca_ge8]) (by norm_num) le_rfl
        (by positivity) (by linarith only [hs]) (by linarith only [hs_le_t, h4t_lt_R4, hs]) hθ₀_2_lo hθ₀_2_hi hanc2 hw_in
        ((Real.log_le_log hs hs_le_lamR₀).trans hw_lo)
      refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
      have hexp_le : Real.exp w.re ≤ 4 * lam * R₀ := by
        rw [← Real.exp_log (by positivity : 0 < 4 * lam * R₀)]; exact Real.exp_le_exp.mpr hw_hi
      have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
      have hN2_s : 4 * Real.pi * ((N - 2 : ℕ) : ℝ) * s ≤ 4 * Real.pi * (N : ℝ) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2_le (by positivity)) hs.le
      have h1 : (1 + (1 / 1000 : ℝ)) * Real.exp w.re ≤ 8 * lam * pstarWedgeR0Fac * s := by
        have h1b : Real.exp w.re ≤ 4 * lam * pstarWedgeR0Fac * s := by
          dsimp only [R₀] at hexp_le; linarith only [hexp_le]
        have h1c := mul_le_mul (by norm_num : (1 + (1 / 1000 : ℝ)) ≤ 2) h1b (Real.exp_pos _).le (by norm_num)
        linarith only [h1c]
      have h2 : 0 ≤ (pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 12 * Real.pi * (N : ℝ) +
          8 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s := by
        have hRca0 : 0 ≤ pstarSurfaceCoreRadius C₁ := by linarith only [hRca_ge8]
        have hChs0 : 0 ≤ cm4HalfStableFactor := by linarith only [hChs_ge]
        have hR0f0 : 0 ≤ pstarWedgeR0Fac := by linarith only [hR₀Fac_gt]
        have hlam0 : 0 ≤ pstarWedgeLam N ε := by linarith only [pstarWedgeLam_ge_32 N ε]
        positivity
      have h1' : (1 + (1 / 1000 : ℝ)) * Real.exp w.re ≤ 8 * pstarWedgeLam N ε * pstarWedgeR0Fac * s := h1
      dsimp only [r_in, pstarWedgeRin]
      have hexp_eq : (2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
          16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s =
          pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s +
            8 * pstarWedgeLam N ε * pstarWedgeR0Fac * s +
            (pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 12 * Real.pi * (N : ℝ) +
              8 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200) * s := by ring
      linarith only [hN2_s, h1', h2, hexp_eq])
    (by
      set w_end := (Real.log (2 * t) : ℂ) + (pstarMidAngle oh.α₂ (N - 2) : ℂ) * I
      have hs_le_t : s ≤ t := by
        have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
        have h2 : s ≤ pstarWedgeRin N ε C₁ * s := le_mul_of_one_le_left hs.le (by linarith only [hRin_ge, hRca_ge8, hChs_ge])
        linarith only [h1, h2, hs]
      have hw_in : w_end ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
        ⟨by simp [w_end]; exact Real.log_lt_log (by positivity) (by linarith only [h4lam_t, hlamR₀_pos, h3s4_lt]),
         by simp [w_end]; exact Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R4, ht_pos]),
         by simp [w_end]; linarith only [hmid₂.1, hpi], by simp [w_end]; linarith only [hmid₂.2, hpi]⟩
      have hd := pstar_wedge_graph_dist_bound g_m hEmbV hSmV hIsoV hRegV yV hmg₂V hs (by linarith only [hRca_ge8]) (by norm_num) le_rfl
        (by positivity) (by linarith only [hs]) (by linarith only [hs_le_t, h4t_lt_R4, hs]) hθ₀_2_lo hθ₀_2_hi hanc2 hw_in
        (by simp [w_end]; exact Real.log_le_log hs (by linarith only [hs_le_t, hs]))
      refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
      have hre : Real.exp w_end.re = 2 * t := by simp [w_end, Real.exp_log (by positivity : 0 < 2 * t)]
      rw [hre]
      have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
      have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
      have h2 : pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * ((N - 2 : ℕ) : ℝ) * s ≤ pstarWedgeRin N ε C₁ * s := by
        have h3 : pstarSurfaceCoreRadius C₁ + 4 * Real.pi * ((N - 2 : ℕ) : ℝ) ≤ pstarWedgeRin N ε C₁ := by
          unfold pstarWedgeRin
          have hlam0 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by
            have := pstarWedgeLam_ge_32 N ε; have := pstarWedgeR0Fac_gt_one; positivity
          have hN2_pi : 4 * Real.pi * ((N - 2 : ℕ) : ℝ) ≤ 4 * Real.pi * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hN2_le (by positivity)
          have hpiN : 0 ≤ 12 * Real.pi * (N : ℝ) := by positivity
          linarith only [hRca_ge8, hChs_ge, hlam0, hN2_pi, hpiN]
        have := mul_le_mul_of_nonneg_right h3 hs.le
        linarith only [this]
      linarith only [h1, h2, ht_pos])
    hcomp9
  obtain ⟨u₁, L₁, a₁_1, a₄_1, w₁, φ₁, hu₁, hL₁_ge, hL₁_lt, ha₁_1_pos, ha₄_1_ge, ha₄_1_lt,
    -, -, hw₁_prop, hw₁_L, -, -, ha₄_1_above, hstr₁, hφ₁_cont, hφ₁_prop, hφ₁_im⟩ := hray₁
  obtain ⟨u₂, L₂, a₁_2, a₄_2, w₂, φ₂, hu₂, hL₂_ge, hL₂_lt, ha₁_2_pos, ha₄_2_ge, ha₄_2_lt,
    -, -, hw₂_prop, hw₂_L, -, -, ha₄_2_above, hstr₂, hφ₂_cont, hφ₂_prop, hφ₂_im⟩ := hray₂
  have hRin_lt_2t : r_in < 2 * t := by
    have h1 : 8 * (pstarWedgeRin N ε C₁ * s) ≤ t := by simpa only [pstarWedgeTMin, mul_assoc] using ht_lo
    dsimp only [r_in]; linarith only [h1, hRin_pos]
  -- Helper: `(wᵢ τ)` lies in `Sᵢ_inner` (hence `framedExpMap g_m yV (τ • uᵢ) ∈ oh.E`) for `τ ∈ [a₄_i, L_i]`!
  have hw₁_inner : ∀ τ ∈ Icc a₄_1 L₁,
      w₁ τ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∧
      ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ (w₁ τ) ∧
      (w₁ τ).re ≤ Real.log (2 * t) := by
    intro τ hτ
    have hp1 := hw₁_prop τ ⟨ha₄_1_ge.trans hτ.1, hτ.2⟩
    have hre_le : (w₁ τ).re ≤ Real.log (2 * t) := by
      have h1 := hstr₁.monotoneOn hτ (right_mem_Icc.mpr (hτ.1.trans hτ.2)) hτ.2
      rw [hw₁_L] at h1; simpa using h1
    have hNcast : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by
      have : 2 ≤ N := by
        have : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
        exact_mod_cast this
      exact_mod_cast Nat.sub_add_cancel this
    have him := abs_lt.mp hp1.2.2.2
    have hreg : w₁ τ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs4_lt, hlamR₀_pos])).trans_le hp1.2.1,
       hre_le.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R2, ht_pos])),
       by linarith only [him.1, hmid₁.1, hpi, Real.pi_gt_three],
       by nlinarith only [him.2, hmid₁.2, hNcast, hpi, Real.pi_gt_three]⟩
    have hreg_all : w₁ τ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨hreg.1, hreg.2.1, by linarith only [hreg.2.2.1, hpi], by nlinarith only [hreg.2.2.2, hNcast, hpi]⟩
    refine ⟨hreg, ?_, hre_le⟩
    rw [← hp1.1]; exact hΨ₁V_val _ hreg_all
  have hw₂_inner : ∀ τ ∈ Icc a₄_2 L₂,
      w₂ τ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4) ∧
      ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ (w₂ τ) ∧
      (w₂ τ).re ≤ Real.log (2 * t) := by
    intro τ hτ
    have hp2 := hw₂_prop τ ⟨ha₄_2_ge.trans hτ.1, hτ.2⟩
    have hre_le : (w₂ τ).re ≤ Real.log (2 * t) := by
      have h1 := hstr₂.monotoneOn hτ (right_mem_Icc.mpr (hτ.1.trans hτ.2)) hτ.2
      rw [hw₂_L] at h1; simpa using h1
    have hN4 : 4 ≤ N := by
      have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
      exact_mod_cast this
    have hNcast : ((N - 4 : ℕ) : ℝ) + 2 = ((N - 2 : ℕ) : ℝ) := by
      have : N - 4 + 2 = N - 2 := by omega
      exact_mod_cast this
    have him := abs_lt.mp hp2.2.2.2
    have hreg : w₂ τ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4) :=
      ⟨(Real.log_lt_log (by positivity) (by linarith only [h3s4_lt, hlamR₀_pos])).trans_le hp2.2.1,
       hre_le.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R4, ht_pos])),
       by linarith only [him.1, hmid₂.1, hpi, Real.pi_gt_three],
       by nlinarith only [him.2, hmid₂.2, hNcast, hpi, Real.pi_gt_three]⟩
    have hreg_all : w₂ τ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      ⟨hreg.1, hreg.2.1, by linarith only [hreg.2.2.1, hpi], by nlinarith only [hreg.2.2.2, hNcast, hpi]⟩
    refine ⟨hreg, ?_, hre_le⟩
    rw [← hp2.1]; exact hΨ₂V_val _ hreg_all
  -- Step 4: Prove `u₁ ≠ u₂` in 4 lines by evaluating at `τ_m = (r_in + 2 * t) / 2`!
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    set τ_m : ℝ := (r_in + 2 * t) / 2
    have hτ₁ : τ_m ∈ Icc a₄_1 L₁ := ⟨by dsimp only [τ_m]; linarith only [ha₄_1_lt, hRin_lt_2t],
      by dsimp only [τ_m]; linarith only [hL₁_ge, hRin_lt_2t]⟩
    have hτ₂ : τ_m ∈ Icc a₄_2 L₂ := ⟨by dsimp only [τ_m]; linarith only [ha₄_2_lt, hRin_lt_2t],
      by dsimp only [τ_m]; linarith only [hL₂_ge, hRin_lt_2t]⟩
    have h1 := hw₁_inner τ_m hτ₁
    have h2 := hw₂_inner τ_m hτ₂
    have hNcast1 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by
      have : 2 ≤ N := by
        have : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
        exact_mod_cast this
      exact_mod_cast Nat.sub_add_cancel this
    have hNcast2 : ((N - 4 : ℕ) : ℝ) + 2 = ((N - 2 : ℕ) : ℝ) := by
      have : 4 ≤ N := by
        have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
        exact_mod_cast this
      have : N - 4 + 2 = N - 2 := by omega
      exact_mod_cast this
    have hm1 : ιV (framedExpMap g_m yV (τ_m • u₁)) ∈ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨w₁ τ_m, ⟨h1.1.1, h1.1.2.1, by linarith only [h1.1.2.2.1, hpi],
        by nlinarith only [h1.1.2.2.2, hNcast1, hpi]⟩, h1.2.1.symm⟩
    have hm2 : ιV (framedExpMap g_m yV (τ_m • u₂)) ∈ oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      ⟨w₂ τ_m, ⟨h2.1.1, h2.1.2.1, by linarith only [h2.1.2.2.1, hpi],
        by nlinarith only [h2.1.2.2.2, hNcast2, hpi]⟩, h2.2.1.symm⟩
    rw [heq] at hm1
    exact Set.disjoint_left.mp oh.disjoint_graphs hm1 hm2
  -- Step 5: Split `(ball 0 (2 t) \ {0}) \ (ray₁ ∪ ray₂)` and pick the wedge containing `G_SC`!
  obtain ⟨θ₁, θ₂, hθ_lt, hθ_2pi, hnot_rays, hcover_rays, hG_side⟩ :=
    pstar_wedge_select_side V₀_homeo g_m ιV yV hSmV hIsoV hRegV hMinV hcomp9 ht_pos hRin_pos
      hu₁ hu₂ hu_ne hL₁_ge hL₂_ge ha₄_1_lt ha₄_2_lt
      (fun τ hτ => by rw [(hw₁_inner τ hτ).2.1]; exact oh.graph_sub_E _ (hw₁_inner τ hτ).1)
      (fun τ hτ => by rw [(hw₂_inner τ hτ).2.1]; exact oh.graph₂_sub_E _ (hw₂_inner τ hτ).1)
      hG_conn hG_sub
  have hφ₁_out : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₁ x - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
      ∃ τ ∈ Icc a₄_1 L₁, ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ ((x : ℂ) + (φ₁ x : ℂ) * I) := by
    intro x hx
    obtain ⟨hang, τ, hτ, heq⟩ := hφ₁_prop x hx
    have him := abs_lt.mp hang
    have hw_in : (x : ℂ) + (φ₁ x : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact (Real.log_lt_log (by positivity) (by linarith only [hs4_lt, hlamR₀_pos])).trans_le hx.1,
       by simp; exact hx.2.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R2, ht_pos])),
       by simp; linarith only [him.1, hmid₁.1, hpi, Real.pi_gt_three],
       by simp; linarith only [him.2, hmid₁.2, hpi, Real.pi_gt_three]⟩
    exact ⟨hang, τ, hτ, by rw [heq, hΨ₁V_val _ hw_in]⟩
  have hφ₂_out : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₂ x - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
      ∃ τ ∈ Icc a₄_2 L₂, ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ ((x : ℂ) + (φ₂ x : ℂ) * I) := by
    intro x hx
    obtain ⟨hang, τ, hτ, heq⟩ := hφ₂_prop x hx
    have him := abs_lt.mp hang
    have hw_in : (x : ℂ) + (φ₂ x : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      ⟨by simp; exact (Real.log_lt_log (by positivity) (by linarith only [h3s4_lt, hlamR₀_pos])).trans_le hx.1,
       by simp; exact hx.2.trans_lt (Real.log_lt_log (by positivity) (by linarith only [h4t_lt_R4, ht_pos])),
       by simp; linarith only [him.1, hmid₂.1, hpi, Real.pi_gt_three],
       by simp; linarith only [him.2, hmid₂.2, hpi, Real.pi_gt_three]⟩
    exact ⟨hang, τ, hτ, by rw [heq, hΨ₂V_val _ hw_in]⟩
  have hw₁_out : ∀ τ ∈ Icc a₄_1 L₁, ∃ w : ℂ, Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₁ w.re ∧ |w.im - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ w := fun τ hτ =>
    ⟨w₁ τ, ha₄_1_above τ hτ, (hw₁_inner τ hτ).2.2, hφ₁_im τ hτ,
      (hw₁_prop τ ⟨ha₄_1_ge.trans hτ.1, hτ.2⟩).2.2.2, (hw₁_inner τ hτ).2.1⟩
  have hw₂_out : ∀ τ ∈ Icc a₄_2 L₂, ∃ w : ℂ, Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₂ w.re ∧ |w.im - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ w := fun τ hτ =>
    ⟨w₂ τ, ha₄_2_above τ hτ, (hw₂_inner τ hτ).2.2, hφ₂_im τ hτ,
      (hw₂_prop τ ⟨ha₄_2_ge.trans hτ.1, hτ.2⟩).2.2.2, (hw₂_inner τ hτ).2.1⟩
  exact ⟨θ₁, θ₂, u₁, u₂, L₁, L₂, a₄_1, a₄_2, φ₁, φ₂, hθ_lt, hθ_2pi, hu₁, hu₂, hu_ne,
    hL₁_ge, hL₁_lt, hL₂_ge, hL₂_lt, lt_of_lt_of_le ha₁_1_pos ha₄_1_ge, ha₄_1_lt,
    lt_of_lt_of_le ha₁_2_pos ha₄_2_ge, ha₄_2_lt, hnot_rays, hcover_rays,
    hφ₁_cont, hφ₂_cont, hφ₁_out, hφ₂_out, hw₁_out, hw₂_out, hG_side⟩

end PStarSurfaceWedgeRays
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_two_radial_rays
