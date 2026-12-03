import TwoAxisHelicoid.OtherHalfThm14Setup

/-!
# Half-Space CM IV Theorem 1.4 Push-Off Contradiction (Region-Localized Slab)

Generalizes `otherHalf_thm14_pushoff_lemmaB_contra` so that the thin tilted slab bound
`|⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| ≤ H_slab` is only required on the four loop regions
`W₁ ∪ W₂ ∪ U_in ∪ U_out`, never globally on `V`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 5. Steps 4–7: 4-region smooth loop + F6 push-off Morrey disk + Lemma B contradiction -/

/-- Steps 4–7 of Theorem 1.4: given the 4 open regions `W₁, W₂, U_in, U_out` in `ball 0 1`
associated with a Green conformal disk chart `(W, F, Ψ, N)` inside `V ∩ X⁻¹(ball 0 R_D)` and
uniform push-offs into distinct sub-bands `k₁ ≠ k₂`, derives `False` from `otherHalf_lemmaB`! -/
theorem otherHalf_thm14_pushoff_lemmaB_contra_reg
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    {R_Ω : ℝ} (hRΩ_pos : 0 < R_Ω)
    (hRΩ_trans : ∀ q : M, dist (coordinateToEuclidean (Y q)) 0 = R_Ω → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          (0:𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hW_ballRΩ : ∀ q ∈ (W : Set M), coordinateToEuclidean (Y q) ∈ ball (0:𝔼) R_Ω)
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1))
    (hNsm : ContDiffOn ℝ ∞ N (ball (0:ℂ) 1))
    (hΨinj : InjOn Ψ (ball (0:ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hG_in_V : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x))
    {k₁ k₂ : Fin (m + 1)} (hk_ne : k₁ ≠ k₂)
    {ρstar φ₁ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi)
    {W₁ W₂ U_in U_out : Set ℂ}
    (hW₁_open : IsOpen W₁) (hW₂_open : IsOpen W₂)
    (hUin_open : IsOpen U_in) (hUout_open : IsOpen U_out)
    (hW₁_conn : IsPreconnected W₁) (hW₂_conn : IsPreconnected W₂)
    (hW_disj : Disjoint (closure W₁) (closure W₂))
    (hU_disj : Disjoint (closure U_in) (closure U_out))
    (hW₁_ball : closure W₁ ⊆ ball (0:ℂ) 1) (hW₂_ball : closure W₂ ⊆ ball (0:ℂ) 1)
    (hUin_spec : ∀ w ∈ U_in, w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16)
    (hUout_spec : ∀ w ∈ U_out, w ∈ ball (0:ℂ) 1 ∧ 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖)
    {s₁ s₂ : ℝ} (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂)
    (hpush₁ : ∀ w ∈ closure W₁, ∀ s ∈ Ioo (0:ℝ) s₁,
      coordinateToEuclidean (Ψ w) + s • (sign • N w) ∈
        otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁)
    (hpush₂ : ∀ w ∈ closure W₂, ∀ s ∈ Ioo (0:ℝ) s₂,
      coordinateToEuclidean (Ψ w) + s • (sign • N w) ∈
        otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁)
    {b₁ b₂ a₁ a₂ : ℂ}
    (hb₁_mem : b₁ ∈ W₁ ∩ U_in) (hb₂_mem : b₂ ∈ W₂ ∩ U_in)
    (hconn_in : b₂ ∈ connectedComponentIn U_in b₁)
    (ha₁_mem : a₁ ∈ W₁ ∩ U_out) (ha₂_mem : a₂ ∈ W₂ ∩ U_out)
    (hconn_out : a₁ ∈ connectedComponentIn U_out a₂)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hReg_slab : ∀ w ∈ W₁ ∪ W₂ ∪ U_in ∪ U_out, |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| ≤ H_slab) :
    False := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXclosed : IsClosed (range X) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp embedded).isClosed_range
  -- Step 4: Smooth `C^∞` embedded 4-region loop `γ` and push-off data `(φ, n)`!
  obtain ⟨γ, t₁, t₂, t₃, ht₁0, ht₁₂, ht₂₃, ht₃1, hγ_sm, hγ_per, hγ_inj, hγ_imm,
      hγ_W1, hγ_Uin, hγ_W2, hγ_Uout, hγ_all⟩ :=
    otherHalf_four_region_smooth_loop hW₁_open hW₂_open hUin_open hUout_open
      hW₁_conn hW₂_conn hW_disj hU_disj hb₁_mem hb₂_mem hconn_in ha₁_mem ha₂_mem hconn_out
  have hγ_ball : ∀ t : ℝ, γ t ∈ ball (0:ℂ) 1 := fun t => by
    rcases hγ_all t with ((h | h) | h) | h
    · exact hW₁_ball (subset_closure h)
    · exact (hUin_spec _ h).1
    · exact hW₂_ball (subset_closure h)
    · exact (hUout_spec _ h).1
  obtain ⟨φ, n, hφsm, hnsm, hsurfW, hφ_exp, hn_exp, hφ_inj, hφ_imm⟩ :=
    otherHalf_smooth_disk_from_embedded_loop F hΨsm hNsm hΨinj hΨprop
      hγ_sm hγ_per hγ_ball hγ_inj hγ_imm sign hsign
  -- Choose the open ambient component `Ω ⊆ ball 0 R_Ω \ range X` on the `n 0` side of `φ 0`!
  obtain ⟨m₀, hm₀W, hφ0_eq, hn0_unit⟩ := hsurfW 0 (mem_closedBall_self zero_le_one)
  have hm₀_ballRΩ : X m₀ ∈ ball (0:𝔼) R_Ω := hW_ballRΩ m₀ hm₀W
  obtain ⟨W_loc, hWloc_nhd, -, δ_loc, hδloc_pos, hpush_loc⟩ :=
    tube_pushoff_local embedded (regular m₀) (mem_chart_source ℂ m₀)
  have hpm_m0 := tubeUnitNormalAt_eq (regular m₀) (mem_chart_source ℂ m₀) hn0_unit
  let s_side : ℝ := min δ_loc (R_Ω - ‖X m₀‖)
  have hs_side_pos : 0 < s_side := lt_min hδloc_pos (sub_pos.mpr (mem_ball_zero_iff.mp hm₀_ballRΩ))
  have hseg_avoid : ∀ s ∈ Ioo (0:ℝ) s_side, φ 0 + s • n 0 ∈ ball (0:𝔼) R_Ω \ range X := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hφ0_eq]
      change ‖X m₀ + s • n 0‖ < R_Ω
      have hn1 : ‖n 0‖ = 1 := hn0_unit.1
      have htri := norm_add_le (X m₀) (s • n 0)
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, hn1, mul_one] at htri
      linarith [hs.2.trans_le (min_le_right _ _)]
    · rintro ⟨m', hm'⟩
      have hs_lt : |s| < δ_loc := by rw [abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _)
      rcases hpm_m0 with h | h
      · have hinf := (hpush_loc m₀ (mem_of_mem_nhds hWloc_nhd) s hs_lt).1
        rw [← h, ← hφ0_eq, ← hm'] at hinf
        have h0 : infDist (X m') (range X) = 0 := Metric.infDist_zero_of_mem ⟨m', rfl⟩
        change infDist (X m') (range X) = |s| at hinf
        rw [h0, abs_of_pos hs.1] at hinf; linarith [hs.1]
      · have hinf := (hpush_loc m₀ (mem_of_mem_nhds hWloc_nhd) (-s) (by rwa [abs_neg])).1
        have hrew : coordinateToEuclidean (Y m₀) + (-s) • euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) ((chartAt ℂ m₀) m₀) =
            φ 0 + s • n 0 := by rw [hφ0_eq, h, smul_neg, neg_smul]
        rw [hrew, ← hm'] at hinf
        have h0 : infDist (X m') (range X) = 0 := Metric.infDist_zero_of_mem ⟨m', rfl⟩
        change infDist (X m') (range X) = |(-s)| at hinf
        rw [h0, abs_neg, abs_of_pos hs.1] at hinf; linarith [hs.1]
  let Ω : Set 𝔼 := connectedComponentIn (ball (0:𝔼) R_Ω \ range X) (φ 0 + (s_side / 2) • n 0)
  have hΩ_open : IsOpen Ω := (isOpen_ball.sdiff hXclosed).connectedComponentIn
  have hΩ_sub : Ω ⊆ ball (0:𝔼) R_Ω \ range X := connectedComponentIn_subset _ _
  have hΩ_clopen : IsOpen ((ball (0:𝔼) R_Ω \ range X) \ Ω) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxnot⟩
    have hcx_open : IsOpen (connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x) :=
      (isOpen_ball.sdiff hXclosed).connectedComponentIn
    refine Filter.mem_of_superset (hcx_open.mem_nhds (mem_connectedComponentIn hxU)) fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun hzΩ => ?_⟩
    have h1 : connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x =
        connectedComponentIn (ball (0:𝔼) R_Ω \ range X) z := connectedComponentIn_eq hz
    have h2 : Ω = connectedComponentIn (ball (0:𝔼) R_Ω \ range X) z := connectedComponentIn_eq hzΩ
    exact hxnot ((h1.trans h2.symm) ▸ mem_connectedComponentIn hxU)
  have hside : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hs_side_pos) fun s hs => ?_
    have hseg_conn : IsPreconnected ((fun t : ℝ => φ 0 + t • n 0) '' Ioo 0 s_side) :=
      isPreconnected_Ioo.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact hseg_conn.subset_connectedComponentIn
      ⟨s_side / 2, ⟨half_pos hs_side_pos, half_lt_self hs_side_pos⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hseg_avoid t ht) ⟨s, hs, rfl⟩
  -- Step 5: Unconditional `T_I` F6 push-off Morrey disk (`tube_pushoff_stable_disk_immersed`)!
  obtain ⟨ℓ₀, hℓ₀_pos, hDisk⟩ := tube_pushoff_stable_disk_immersed embedded regular minimal
    hRΩ_pos hRΩ_trans hΩ_open hΩ_sub hΩ_clopen hφsm hnsm
    (fun z hz => let ⟨m, _, h1, h2⟩ := hsurfW z hz; ⟨m, h1, h2⟩)
    (fun z hz => let ⟨m, hmW, h1, _⟩ := hsurfW z hz; h1 ▸ hW_ballRΩ m hmW)
    hφ_inj hφ_imm hside
  let ℓ : ℝ := min (ℓ₀ / 2) (min (H_slab / 3) (min (ρstar / 96) (min (s₁ / 6) (s₂ / 6))))
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hℓ_lt : ℓ < ℓ₀ := (min_le_left _ _).trans_lt (half_lt_self hℓ₀_pos)
  have h3ℓ_H : 3 * ℓ ≤ H_slab := by
    have h : ℓ ≤ H_slab / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h3ℓ_rho : 3 * ℓ ≤ ρstar / 32 := by
    have h : ℓ ≤ ρstar / 96 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h3ℓ_s1 : 3 * ℓ < s₁ := by
    have h : ℓ ≤ s₁ / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h3ℓ_s2 : 3 * ℓ < s₂ := by
    have h : ℓ ≤ s₂ / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  obtain ⟨hBar, γU, hγU, hformula, -, -, -, -, -, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, -, -, hReg⟩ :=
    hDisk ℓ hℓ_pos hℓ_lt
  have hγU_eq : ∀ t : ℝ, (γU (t : loopCircle) : 𝔼) =
      coordinateToEuclidean (Ψ (γ t)) + (3 * ℓ) • (sign • N (γ t)) := fun t => by
    rw [hformula t]
    have hcm : circleMap (0:ℂ) 1 (2 * Real.pi * t) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      simp [circleMap]
    rw [hcm, hφ_exp, hn_exp]
    have hdiv : 2 * Real.pi * t / (2 * Real.pi) = t := by
      field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [hdiv]
  obtain ⟨σ, ⟨ψ, hψc, hψσ, hψsign⟩, htrace⟩ := hq.trace
  have hQ_trav : ∀ s : ℝ, (Q (complexCircleTraversal s) : 𝔼) =
      coordinateToEuclidean (Ψ (γ (ψ s))) + (3 * ℓ) • (sign • N (γ (ψ s))) := fun s => by
    have htr_eq : (complexCircleTraversal s : ℂ) = (diskBoundary (s : loopCircle) : ℂ) := by
      change circleMap (0:ℂ) 1 (2 * Real.pi * s) = _
      rw [diskBoundary_coe, circleMap, zero_add, Complex.ofReal_one, one_mul]
    have hQ_eq : (Q (complexCircleTraversal s) : 𝔼) = (q (diskBoundary (s : loopCircle)) : 𝔼) := by
      rw [htr_eq]
      exact congrArg Subtype.val (hQ.1 (diskBoundary (s : loopCircle)))
    have hq_eq : q (diskBoundary (s : loopCircle)) = γU (σ (s : loopCircle)) :=
      congrArg (fun F : freeLoop _ => F (s : loopCircle)) htrace
    rw [hQ_eq, hq_eq, ← hψσ s, hγU_eq (ψ s)]
  have hproj_pert : ∀ w ∈ ball (0:ℂ) 1,
      |‖otherHalfStep2Proj (coordinateToEuclidean (Ψ w) + (3 * ℓ) • (sign • N w))‖ -
        ‖spatialGraphProjection 0 1 (Ψ w)‖| ≤ 3 * ℓ := fun w hw => by
    have hN1 : ‖sign • N w‖ = 1 := by
      have hs1 : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, hs1, one_mul, (hΨprop w hw).2.2.1]
    have h1 : otherHalfStep2Proj (coordinateToEuclidean (Ψ w)) = spatialGraphProjection 0 1 (Ψ w) := by
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Ψ w))) = _
      rw [surfaceCartesian_toEuclidean]
    rw [map_add, h1]
    have hdiff := abs_norm_sub_norm_le (spatialGraphProjection 0 1 (Ψ w) + otherHalfStep2Proj ((3 * ℓ) • (sign • N w)))
      (spatialGraphProjection 0 1 (Ψ w))
    rw [add_sub_cancel_left] at hdiff
    exact hdiff.trans ((otherHalfStep2Proj_norm_le _).trans
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity), hN1, mul_one]))
  -- Step 6: Boundary cover & X23 tilted-slab bound (`harmonic_closed_disk_slab_bound`)!
  have hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁ := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hγU_eq t]
    have hpert := abs_le.mp (hproj_pert (γ t) (hγ_ball t))
    rcases hγ_all t with ((h | h) | h) | h
    · right; right; left
      exact hpush₁ (γ t) (subset_closure h) (3 * ℓ) ⟨by positivity, h3ℓ_s1⟩
    · left; linarith [(hUin_spec _ h).2, hpert.2, h3ℓ_rho]
    · right; right; right
      exact hpush₂ (γ t) (subset_closure h) (3 * ℓ) ⟨by positivity, h3ℓ_s2⟩
    · right; left; linarith [(hUout_spec _ h).2, hpert.1, h3ℓ_rho]
  have hSlabQ : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H_slab + 3 * ℓ := by
    have hQ_cont : ContinuousOn (fun z : ℂ => (Q z : 𝔼)) (closedBall (0:ℂ) 1) := by
      obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
      exact ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    have hbd : ∀ z ∈ sphere (0:ℂ) 1, |innerSL ℝ V_s (Q z : 𝔼) - ⟪V_s, c_s⟫| ≤ H_slab + 3 * ℓ := by
      intro z hz
      obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hz
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hQeq : (Q z : 𝔼) = (γU (t : loopCircle) : 𝔼) := congrArg Subtype.val hθ.symm
      have h1 : innerSL ℝ V_s (Q z : 𝔼) - ⟪V_s, c_s⟫ = ⟪V_s, (Q z : 𝔼) - c_s⟫ := by
        change ⟪V_s, (Q z : 𝔼)⟫_ℝ - ⟪V_s, c_s⟫_ℝ = ⟪V_s, (Q z : 𝔼) - c_s⟫_ℝ
        rw [inner_sub_right]
      rw [h1, hQeq, hγU_eq t]
      have hrew : coordinateToEuclidean (Ψ (γ t)) + (3 * ℓ) • (sign • N (γ t)) - c_s =
          (coordinateToEuclidean (Ψ (γ t)) - c_s) + (3 * ℓ) • (sign • N (γ t)) := by abel
      rw [hrew, inner_add_right, real_inner_smul_right]
      have hA : |⟪V_s, coordinateToEuclidean (Ψ (γ t)) - c_s⟫| ≤ H_slab := by
        apply hReg_slab (γ t)
        rcases hγ_all t with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      have hN1 : ‖sign • N (γ t)‖ = 1 := by
        have hs1 : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
        rw [norm_smul, Real.norm_eq_abs, hs1, one_mul, (hΨprop (γ t) (hγ_ball t)).2.2.1]
      have hB : |3 * ℓ * ⟪V_s, sign • N (γ t)⟫| ≤ 3 * ℓ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * ℓ)]
        have hcs : |⟪V_s, sign • N (γ t)⟫| ≤ 1 := by
          have := abs_real_inner_le_norm V_s (sign • N (γ t)); rwa [hV_unit, hN1, mul_one] at this
        nlinarith only [hcs, hℓ_pos]
      exact (abs_add_le _ _).trans (add_le_add hA hB)
    have hall := harmonic_closed_disk_slab_bound zero_lt_one hQ_cont harmonicQ (innerSL ℝ V_s) hbd
    intro z hz
    have h1 := hall z (ball_subset_closedBall hz)
    change |⟪V_s, (Q z : 𝔼)⟫_ℝ - ⟪V_s, c_s⟫_ℝ| ≤ H_slab + 3 * ℓ at h1
    rwa [← inner_sub_right] at h1
  -- Step 7: Pull back the 4 arcs along the weak-monotone lift `ψ` and apply `otherHalf_lemmaB`!
  rcases otherHalf_thm14_pullback_arcs hψc hψsign ht₁0 ht₁₂ ht₂₃ ht₃1 with
      ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄, hA1, hIn, hA2, hOut⟩ |
      ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄, hA2, hIn, hA1, hOut⟩
  · exact otherHalf_lemmaB embedded.continuous
      (fun K hK => embedded.isProperMap.isCompact_preimage hK) regular minimal
      hBar.flat hγU hq hQ coreQ harmonicQ hReg hS
      (fun x hx => let ⟨q, _, hYq⟩ := hU_in_V x hx; ⟨q, hYq⟩)
      (fun l' x hx => let ⟨q, _, hYq⟩ := hG_in_V l' x hx; ⟨q, hYq⟩)
      (fun z hz q_m hEq => (hΩ_sub (inΩB z (ball_subset_closedBall hz)).1).2 ⟨q_m, hEq.symm⟩)
      hk_ne hρ_pos hr_in hr_out hφ₁_in hφ₁_in
      hγ_cover hs₀₁ hs₁₂ hs₂₃ hs₃₄
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hin := hUin_spec _ (hγ_Uin (ψ s) ⟨(hIn s hs).1.le, (hIn s hs).2.le⟩)
        linarith only [hin.2, hpert.2, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hout := hUout_spec _ (hγ_Uout (ψ s) ⟨(hOut s hs).1.le, (hOut s hs).2.le⟩)
        linarith only [hout.2, hpert.1, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₁ (γ (ψ s)) (subset_closure (hγ_W1 (ψ s) (hA1 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s1⟩)
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₂ (γ (ψ s)) (subset_closure (hγ_W2 (ψ s) (hA2 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s2⟩)
      (by positivity : 0 < H_slab + 3 * ℓ) (by linarith only [hH_le, h3ℓ_H]) hV_unit hV_tilt hSlabQ
  · have hγ_cover_swap : ∀ θ : loopCircle,
        ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
        9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
        (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁ ∨
        (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ := fun θ => by
      rcases hγ_cover θ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    exact otherHalf_lemmaB embedded.continuous
      (fun K hK => embedded.isProperMap.isCompact_preimage hK) regular minimal
      hBar.flat hγU hq hQ coreQ harmonicQ hReg hS
      (fun x hx => let ⟨q, _, hYq⟩ := hU_in_V x hx; ⟨q, hYq⟩)
      (fun l' x hx => let ⟨q, _, hYq⟩ := hG_in_V l' x hx; ⟨q, hYq⟩)
      (fun z hz q_m hEq => (hΩ_sub (inΩB z (ball_subset_closedBall hz)).1).2 ⟨q_m, hEq.symm⟩)
      hk_ne.symm hρ_pos hr_in hr_out hφ₁_in hφ₁_in
      hγ_cover_swap hs₀₁ hs₁₂ hs₂₃ hs₃₄
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hin := hUin_spec _ (hγ_Uin (ψ s) ⟨(hIn s hs).1.le, (hIn s hs).2.le⟩)
        linarith only [hin.2, hpert.2, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s, ← hγ_per (ψ s)]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s + 1)) (hγ_ball (ψ s + 1)))
        have hout := hUout_spec _ (hγ_Uout (ψ s + 1) ⟨(hOut s hs).1.le, (hOut s hs).2.le⟩)
        linarith only [hout.2, hpert.1, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₂ (γ (ψ s)) (subset_closure (hγ_W2 (ψ s) (hA2 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s2⟩)
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₁ (γ (ψ s)) (subset_closure (hγ_W1 (ψ s) (hA1 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s1⟩)
      (by positivity : 0 < H_slab + 3 * ℓ) (by linarith only [hH_le, h3ℓ_H]) hV_unit hV_tilt hSlabQ


end TwoAxisHelicoid
