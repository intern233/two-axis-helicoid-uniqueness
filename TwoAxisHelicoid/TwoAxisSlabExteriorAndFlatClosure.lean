import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import TwoAxisHelicoid.TwoAxisHalfspaceLamination
import TwoAxisHelicoid.FlatMinimalSurfacePlane
import TwoAxisHelicoid.CM2Thm04Scaling

/-!
# Track A2-9c: Blowdown Origin Singularity, Half-Turn Reflection & Flat-Plane Closure

Pure-axiom, zero-`TraceData` structural theorems for blowdowns `(S, L, l, A)` of normalized
two-axis `PaperSurface`s (`x1Axis ∪ x3Axis ⊆ range s.position`), building directly on:
- `TwoAxisSlabFoliationOfFlatPlane` (Module 8),
- `TwoAxisHalfspaceLamination` (Module 9b, Hoffman–Meeks Halfspace Lamination Theorem), and
- `TwoAxisHelicoid.FlatMinimalSurfacePlane` + `RawPerpendicularAxis.third_axis_intersection_exactly_three`.

Main exports:
1. `paperSurface_exists_positive_curvature` & `origin_in_blowdown_singular_set`:
   every normalized two-axis `PaperSurface` has a point of strictly positive curvature scale
   (no single affine plane can contain `x1Axis`, `x3Axis`, and the third-axis intersection
   `(0, a₀, 0)` with `a₀ > 0`), hence **`(0 : E3) ∈ S`** for EVERY blowdown `a n → 0⁺`!
2. `flat_plane_neg_normal`, `flat_plane_e3_neg`, `flat_plane_e1_neg`:
   normal-negation and `R₁` / `R₃` half-turn reflection invariance of `IsFlatBlowdownPlane`.
3. `regular_leaf_strictly_above_flat_plane`, `regular_leaf_strictly_below_flat_plane`,
   `regular_leaf_trapped_in_flat_slab`:
   any regular leaf disjoint from a flat blowdown plane `P_c` stays strictly on one side of `P_c`
   (and between two parallel flat blowdown planes stays strictly in the open slab).
4. `isFlatBlowdownPlane_of_tendsto_gt` & `isFlatBlowdownPlane_of_tendsto_lt`:
   **One-Sided Closedness of Flat Blowdown Planes**: if `h_k → h₀` from above (or from below)
   with `IsFlatBlowdownPlane A n₀ (h_k)` for all `k` and `{y | ⟪y, n₀⟫ = h₀} ⊈ S`, then
   `IsFlatBlowdownPlane A n₀ h₀` (using Module 9b's harmonic strong minimum principle
   `leaf_height_const_of_ge_and_attained`)!
5. `isFlatBlowdownPlane_e3_zero_of_dense_pos` & `isFlatBlowdownPlane_e1_zero_of_dense_pos`:
   if arbitrarily small `c > 0` admit horizontal (resp. `e₁`) flat blowdown planes, then
   `S ∩ {y | y 2 = 0} ⊆ {0}` and `IsFlatBlowdownPlane A e3 0` (resp. `e1`).
6. `closed_regular_subset_slab_contains_min_max_planes`:
   combining Module 9b upper and lower halfspace lamination theorems on a closed leaf-saturated
   regular subset trapped in a slab `{c₁ ≤ ⟪y, n₀⟫ ≤ c₂}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Local Axis Helpers -/

private abbrev e1_9c : E3 := coordinateToEuclidean ![1, 0, 0]
private abbrev e3_9c : E3 := coordinateToEuclidean ![0, 0, 1]

private lemma e1_9c_norm : ‖e1_9c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp [e1_9c, dotProduct, Fin.sum_univ_three]

private lemma e3_9c_norm : ‖e3_9c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp [e3_9c, dotProduct, Fin.sum_univ_three]

private lemma inner_e1_9c (y : E3) : ⟪y, e1_9c⟫ = y 0 := by
  rw [inner_eq_dot]; simp [e1_9c, dotProduct, Fin.sum_univ_three]

private lemma inner_e3_9c (y : E3) : ⟪y, e3_9c⟫ = y 2 := by
  rw [inner_eq_dot]; simp [e3_9c, dotProduct, Fin.sum_univ_three]

/-! ### Part 1: Non-Planarity & Origin in Blowdown Singular Set -/

/-- Every normalized two-axis `PaperSurface` has a point of strictly positive curvature scale:
if `surfaceCurvatureScale s.position = 0` everywhere, then the surface lies in a single affine
plane, contradicting that it contains `0`, `(1,0,0)`, `(0,0,1)`, and `(0, a₀, 0)` (`a₀ > 0` from
`third_axis_intersection_exactly_three`). -/
theorem paperSurface_exists_positive_curvature (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ p₀ : s.carrier, 0 < surfaceCurvatureScale s.position p₀ := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : ∀ q : s.carrier, surfaceCurvatureScale s.position q = 0 := fun q =>
    le_antisymm (hnone q) (surfaceCurvatureScale_nonnegative s.position q)
  have hreg : ∀ q : s.carrier, RegularImmersionChart s.position (chartAt ℂ q) := s.regular_charts
  let _ : PathConnectedSpace (PuncturedPeriodTorus s.modelTorus) :=
    punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  -- Define the sign-independent normal projection `P_norm q := unorientedNormalProj (chartNormal q)`.
  let chartNorm (q : s.carrier) (z : ℂ) : E3 :=
    euclideanUnitChartNormal (s.position ∘ (chartAt ℂ q).symm) z
  let P_norm (q : s.carrier) : E3 →L[ℝ] E3 := unorientedNormalProj (chartNorm q ((chartAt ℂ q) q))
  -- Step 1: On each coordinate ball around `(chartAt ℂ q) q`, `chartNorm q` is constant!
  have hchart_const : ∀ (q : s.carrier) {r : ℝ},
      ball ((chartAt ℂ q) q) r ⊆ (chartAt ℂ q).target →
      ∀ z ∈ ball ((chartAt ℂ q) q) r, chartNorm q z = chartNorm q ((chartAt ℂ q) q) := by
    intro q r hsub z hz
    let e := chartAt ℂ q
    have hr_pos : 0 < r := pos_of_mem_ball hz
    apply isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball (e q) r).isPreconnected
      _ _ hz (mem_ball_self hr_pos)
    · intro w hw
      exact (euclideanUnitChartNormal_contDiffAt ((hreg q w (hsub hw)).1.of_le (by norm_num))
        (hreg q w (hsub hw)).2).differentiableAt_one.differentiableWithinAt
    · intro w hw
      have hw_t : w ∈ e.target := hsub hw
      have hsc := surfaceCurvatureScale_eq_in_chart hreg s.minimal (hreg q) (e.map_target hw_t)
      rw [e.right_inv hw_t, hzero] at hsc
      apply ContinuousLinearMap.ext; intro v
      apply norm_eq_zero.mp
      simpa only [← hsc, zero_mul] using
        regular_minimal_chart_normal_derivative_length (hreg q) hw_t
          (minimal_surface_chart_meanCurvature_zero hreg s.minimal (hreg q) hw_t) v
  -- Step 2: `P_norm` agrees with `unorientedNormalProj (chartNorm q (e p))` for every `p ∈ e.source`!
  have hP_chart : ∀ (q p : s.carrier), p ∈ (chartAt ℂ q).source →
      P_norm p = unorientedNormalProj (chartNorm q ((chartAt ℂ q) p)) := by
    intro q p hp
    let eq_c := chartAt ℂ q
    let ep_c := chartAt ℂ p
    have hpp : p ∈ ep_c.source := mem_chart_source ℂ p
    have hq_t : eq_c p ∈ eq_c.target := eq_c.map_source hp
    have hp_t : ep_c p ∈ ep_c.target := ep_c.map_source hpp
    let n_p : E3 := chartNorm p (ep_c p)
    let n_q : E3 := chartNorm q (eq_c p)
    have hnp_u : ‖n_p‖ = 1 := euclideanUnitChartNormal_unit (hreg p (ep_c p) hp_t).2
    have hnq_u : ‖n_q‖ = 1 := euclideanUnitChartNormal_unit (hreg q (eq_c p) hq_t).2
    -- Both `n_p` and `n_q` are orthogonal to the same 2D tangent plane at `p`!
    have horth_p (v : ℂ) : ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ ep_c.symm) (ep_c p) v), n_p⟫ = 0 :=
      (chartEuclideanTangent_iff_unitNormal (hreg p (ep_c p) hp_t).2 _).mp ⟨v, rfl⟩
    have horth_q (v : ℂ) : ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ ep_c.symm) (ep_c p) v), n_q⟫ = 0 := by
      -- Express `s.position ∘ ep_c.symm = (s.position ∘ eq_c.symm) ∘ (eq_c ∘ ep_c.symm)` near `ep_c p`!
      let τ : ℂ → ℂ := eq_c ∘ ep_c.symm
      have hτ_diff : DifferentiableAt ℝ τ (ep_c p) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ep_c.symm (ep_c p) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt (ep_c.open_target.mem_nhds hp_t)
        have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ eq_c (ep_c.symm (ep_c p)) := by
          rw [ep_c.left_inv hpp]
          exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := q)).contMDiffAt (eq_c.open_source.mem_nhds hp)
        have hcont : ContDiffAt ℝ ∞ τ (ep_c p) :=
          contMDiffAt_iff_contDiffAt.mp (h2.comp (ep_c p) h1)
        exact hcont.differentiableAt (by simp)
      have hev : (s.position ∘ ep_c.symm) =ᶠ[𝓝 (ep_c p)] (s.position ∘ eq_c.symm) ∘ τ := by
        have hopen : IsOpen (ep_c.target ∩ ep_c.symm ⁻¹' eq_c.source) :=
          ep_c.continuousOn_symm.isOpen_inter_preimage ep_c.open_target eq_c.open_source
        filter_upwards [hopen.mem_nhds ⟨hp_t, by simpa [ep_c.left_inv hpp] using hp⟩] with w hw
        change s.position (ep_c.symm w) = s.position (eq_c.symm (eq_c (ep_c.symm w)))
        rw [eq_c.left_inv hw.2]
      have hfd_q : DifferentiableAt ℝ (s.position ∘ eq_c.symm) (τ (ep_c p)) := by
        have hτ0 : τ (ep_c p) = eq_c p := by simp [τ, ep_c.left_inv hpp]
        rw [hτ0]
        exact (hreg q (eq_c p) hq_t).1.differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (s.position ∘ ep_c.symm) (ep_c p) =
          (fderiv ℝ (s.position ∘ eq_c.symm) (eq_c p)).comp (fderiv ℝ τ (ep_c p)) := by
        have h1 := (hfd_q.hasFDerivAt.comp (ep_c p) hτ_diff.hasFDerivAt).congr_of_eventuallyEq hev
        have hτ0 : τ (ep_c p) = eq_c p := by simp [τ, ep_c.left_inv hpp]
        rw [hτ0] at h1
        exact h1.fderiv
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      exact (chartEuclideanTangent_iff_unitNormal (hreg q (eq_c p) hq_t).2 _).mp ⟨_, rfl⟩
    -- Two unit vectors orthogonal to the same 2D subspace of `E3` satisfy `n_p = n_q ∨ n_p = -n_q`!
    have hsign : n_p = n_q ∨ n_p = -n_q := by
      let L : ℂ →L[ℝ] E3 := coordinateToEuclidean.toContinuousLinearMap.comp
        (fderiv ℝ (s.position ∘ ep_c.symm) (ep_c p))
      have hL_inj : Injective L :=
        surfaceCartesianEquiv.symm.injective.comp (hreg p (ep_c p) hp_t).2
      have h1 : ⟪L 1, n_p⟫ = 0 := horth_p 1
      have h2 : ⟪L I, n_p⟫ = 0 := horth_p I
      have h3 : ⟪L 1, n_q⟫ = 0 := horth_q 1
      have h4 : ⟪L I, n_q⟫ = 0 := horth_q I
      -- Both `n_p` and `n_q` lie in `(L.range)ᗮ`, which has dimension `1`!
      have hdim_ran : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
        rw [LinearMap.finrank_range_of_inj hL_inj, Complex.finrank_real_complex]
      have hdim_orth : Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ = 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L.toLinearMap)
        rw [hdim_ran, finrank_euclideanSpace_fin] at hadd
        omega
      have hnp_mem : n_p ∈ (LinearMap.range L.toLinearMap)ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨v, rfl⟩
        exact horth_p v
      have hnq_mem : n_q ∈ (LinearMap.range L.toLinearMap)ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨v, rfl⟩
        exact horth_q v
      have hnp_ne : (⟨n_p, hnp_mem⟩ : (LinearMap.range L.toLinearMap)ᗮ) ≠ 0 := by
        intro h0
        have : n_p = 0 := congrArg Subtype.val h0
        rw [this, norm_zero] at hnp_u; norm_num at hnp_u
      have hspan : Submodule.span ℝ {(⟨n_p, hnp_mem⟩ : (LinearMap.range L.toLinearMap)ᗮ)} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hnp_ne, hdim_orth]
      have hmem_sp : (⟨n_q, hnq_mem⟩ : (LinearMap.range L.toLinearMap)ᗮ) ∈
          Submodule.span ℝ {(⟨n_p, hnp_mem⟩ : (LinearMap.range L.toLinearMap)ᗮ)} := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_sp
      have hcn : n_q = c • n_p := (congrArg Subtype.val hc).symm
      have habs : |c| = 1 := by
        have h1' := hnq_u
        rw [hcn, norm_smul, Real.norm_eq_abs, hnp_u, mul_one] at h1'
        exact h1'
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
      · left; simpa using hcn.symm
      · right; rw [hcn]; simp
    rcases hsign with heq | heq
    · exact congrArg unorientedNormalProj heq
    · change unorientedNormalProj n_p = unorientedNormalProj n_q
      rw [heq, unorientedNormalProj_neg]
  -- Step 3: `P_norm` is locally constant, hence globally constant `unorientedNormalProj n₀`!
  have hP_loc : IsLocallyConstant P_norm := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    let e := chartAt ℂ q
    have hqq : q ∈ e.source := mem_chart_source ℂ q
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e q) (e.map_source hqq)
    have hnear : ∀ᶠ p in 𝓝 q, e p ∈ ball (e q) r :=
      (e.continuousAt hqq).eventually (ball_mem_nhds (e q) hr_pos)
    filter_upwards [e.open_source.mem_nhds hqq, hnear] with p hp hpb
    rw [hP_chart q p hp, hchart_const q hr_sub (e p) hpb]
  obtain ⟨p_o, hp_o⟩ := horizontal 0
  let n₀ : E3 := chartNorm p_o ((chartAt ℂ p_o) p_o)
  have hn₀_u : ‖n₀‖ = 1 :=
    euclideanUnitChartNormal_unit (hreg p_o _ ((chartAt ℂ p_o).map_source (mem_chart_source ℂ p_o))).2
  have hP_const : ∀ q : s.carrier, P_norm q = unorientedNormalProj n₀ := fun q =>
    hP_loc.apply_eq_of_preconnectedSpace q p_o
  -- Step 4: Every chart normal at every `q` is `±n₀`, so `q ↦ ⟪n₀, s.position q⟫` is constant!
  have hheight_loc : IsLocallyConstant (fun q : s.carrier => ⟪n₀, coordinateToEuclidean (s.position q)⟫) := by
    apply chartwise_zero_derivative_locally_constant
    intro q z hz
    let e := chartAt ℂ q
    have hsm : DifferentiableAt ℝ (s.position ∘ e.symm) z := (hreg q z hz).1.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun w => ⟪n₀, coordinateToEuclidean (s.position (e.symm w))⟫)
        (((innerSL ℝ n₀).comp coordinateToEuclidean.toContinuousLinearMap).comp (fderiv ℝ (s.position ∘ e.symm) z)) z :=
      ((innerSL ℝ n₀).hasFDerivAt.comp _ coordinateToEuclidean.hasFDerivAt).comp z hsm.hasFDerivAt
    refine ⟨hcomp.differentiableAt, ?_⟩
    have hfun_eq : ((fun q => ⟪n₀, coordinateToEuclidean (s.position q)⟫) ∘ e.symm) =
        fun w => ⟪n₀, coordinateToEuclidean (s.position (e.symm w))⟫ := rfl
    rw [show chartAt ℂ q = e from rfl, hfun_eq, hcomp.fderiv]
    apply ContinuousLinearMap.ext; intro v
    change ⟪n₀, coordinateToEuclidean (fderiv ℝ (s.position ∘ e.symm) z v)⟫ = 0
    have hzp : e.symm z ∈ e.source := e.map_target hz
    have hPeq : unorientedNormalProj (chartNorm q z) = unorientedNormalProj n₀ := by
      have h1 := hP_chart q (e.symm z) hzp
      rw [e.right_inv hz] at h1
      exact h1.symm.trans (hP_const (e.symm z))
    have hnz_u : ‖chartNorm q z‖ = 1 := euclideanUnitChartNormal_unit (hreg q z hz).2
    have hcoll : n₀ = chartNorm q z ∨ n₀ = -chartNorm q z := by
      have happ := congrArg (fun M : E3 →L[ℝ] E3 => M n₀) hPeq
      simp only [unorientedNormalProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hn₀_u, one_pow, one_smul] at happ
      have hnorm : |⟪chartNorm q z, n₀⟫| = 1 := by
        have h1 := congrArg norm happ
        rw [norm_smul, Real.norm_eq_abs, hnz_u, mul_one, hn₀_u] at h1
        exact h1
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm with h1 | h1
      · left; rw [h1, one_smul] at happ; exact happ.symm
      · right; rw [h1, neg_one_smul] at happ; exact happ.symm
    have horth_z : ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ e.symm) z v), chartNorm q z⟫ = 0 :=
      (chartEuclideanTangent_iff_unitNormal (hreg q z hz).2 _).mp ⟨v, rfl⟩
    rcases hcoll with heq | heq
    · rw [heq, real_inner_comm]; exact horth_z
    · rw [heq, inner_neg_left, real_inner_comm, horth_z, neg_zero]
  have hheight_zero : ∀ q : s.carrier, ⟪n₀, coordinateToEuclidean (s.position q)⟫ = 0 := by
    intro q
    rw [hheight_loc.apply_eq_of_preconnectedSpace q p_o, hp_o]
    have h0 : coordinateToEuclidean (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
      apply PiLp.ext; intro i; fin_cases i <;> rfl
    rw [h0, inner_zero_right]
  -- Step 5: Evaluate on `(1,0,0)`, `(0,0,1)`, and `(0, a₀, 0)` (`a₀ > 0`) to deduce `n₀ = 0`!
  obtain ⟨p₁, hp₁⟩ := horizontal 1
  obtain ⟨p₃, hp₃⟩ := vertical 1
  obtain ⟨a₀, ha₀_pos, haxis⟩ := third_axis_intersection_exactly_three s horizontal vertical
  obtain ⟨p₂, hp₂⟩ := (haxis a₀).mpr (Or.inr (Or.inl rfl))
  have h0_0 : n₀ 0 = 0 := by
    have h1 := hheight_zero p₁
    rw [hp₁] at h1
    exact (inner_e1_9c n₀).symm.trans h1
  have h0_2 : n₀ 2 = 0 := by
    have h1 := hheight_zero p₃
    rw [hp₃] at h1
    exact (inner_e3_9c n₀).symm.trans h1
  have h0_1 : n₀ 1 = 0 := by
    have h1 := hheight_zero p₂
    rw [hp₂, inner_eq_dot] at h1
    simp only [dotProduct, Fin.sum_univ_three] at h1
    change n₀ 0 * 0 + n₀ 1 * a₀ + n₀ 2 * 0 = 0 at h1
    nlinarith [ha₀_pos]
  have hn₀_zero : n₀ = 0 := by
    apply PiLp.ext; intro i; fin_cases i
    · exact h0_0
    · exact h0_1
    · exact h0_2
  rw [hn₀_zero, norm_zero] at hn₀_u
  norm_num at hn₀_u

/-- For EVERY blowdown `(S, L, l, A)` (`a n → 0⁺`) of a normalized two-axis `PaperSurface`,
the origin `(0 : E3)` ALWAYS belongs to the singular set `S`! -/
theorem origin_in_blowdown_singular_set (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) :
    (0 : E3) ∈ S := by
  by_contra hnotS
  obtain ⟨p₀, hp₀_pos⟩ := paperSurface_exists_positive_curvature s horizontal vertical
  obtain ⟨V, hV, B, hB⟩ := regular 0 hnotS
  have hp₀_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position p₀)) atTop (𝓝 (0 : E3)) := by
    simpa only [zero_smul] using shrinks.smul_const (coordinateToEuclidean (s.position p₀))
  have hscale (n : ℕ) :
      surfaceCurvatureScale (fun w => a n • s.position w) p₀ =
        (a n)⁻¹ * surfaceCurvatureScale s.position p₀ := by
    have hfun : (fun w => a n • s.position w) = fun w => a n • (s.position w - 0) := by
      funext w; simp
    have hmem : (chartAt ℂ p₀) p₀ ∈ (chartAt ℂ p₀).target :=
      (chartAt ℂ p₀).map_source (mem_chart_source ℂ p₀)
    have h1 := minimal_chart_curvature_scale_positive_dilation (s.regular_charts p₀) hmem
      (s.minimal p₀) (ha_pos n) 0
    simpa only [surfaceCurvatureScale, hfun, div_eq_inv_mul] using h1
  have hbig : ∀ᶠ n in atTop, B < (a n)⁻¹ * surfaceCurvatureScale s.position p₀ := by
    let M : ℝ := max 1 (B + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hδ_pos : 0 < surfaceCurvatureScale s.position p₀ / M := div_pos hp₀_pos hM_pos
    filter_upwards [shrinks.eventually (eventually_lt_nhds hδ_pos)] with n hn
    have h1 := (lt_div_iff₀ hM_pos).mp hn
    have h2 : M < (a n)⁻¹ * surfaceCurvatureScale s.position p₀ := by
      rw [inv_mul_eq_div, lt_div_iff₀ (ha_pos n)]; linarith
    exact lt_of_lt_of_le (by linarith [le_max_right 1 (B + 1)]) h2.le
  obtain ⟨n, hnB, hnV, hnbig⟩ := (hB.and ((hp₀_lim.eventually hV).and hbig)).exists
  have hle := hnB p₀ hnV
  rw [hscale n] at hle
  linarith

/-! ### Part 2: Negation & Half-Turn Reflection of Flat Blowdown Planes -/

/-- Negating both the unit normal and the offset leaves `IsFlatBlowdownPlane` invariant. -/
theorem flat_plane_neg_normal {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} {c₀ : ℝ}
    (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    IsFlatBlowdownPlane A (-n₀) (-c₀) := by
  obtain ⟨hn₀, hsub, ⟨y₀, hy₀_reg, hy₀_P⟩, htan⟩ := hflat
  refine ⟨by rw [norm_neg]; exact hn₀, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : ⟪y, -n₀⟫ = -c₀ := hy
    rw [inner_neg_right] at hy'
    exact hsub (by change ⟪y, n₀⟫ = c₀; linarith)
  · exact ⟨y₀, hy₀_reg, by rw [inner_neg_right, hy₀_P]⟩
  · intro y hy hyP z hz v hv
    have hyP' : ⟪y, n₀⟫ = c₀ := by rw [inner_neg_right] at hyP; linarith
    rw [inner_neg_right, htan y hy hyP' z hz v hv, neg_zero]

/-- `R₁` half-turn reflection invariance for horizontal flat blowdown planes:
`IsFlatBlowdownPlane A e3 c → IsFlatBlowdownPlane A e3 (-c)`. -/
theorem flat_plane_e3_neg (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e3_9c c) :
    IsFlatBlowdownPlane A e3_9c (-c) := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨htX, _, hlX, _⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRX_inner (y : E3) : ⟪halfTurnX_E3 y, e3_9c⟫ = -⟪y, e3_9c⟫ := by
    rw [inner_e3_9c, inner_e3_9c]; simp [halfTurnX_E3, halfTurnX]
  refine ⟨e3_9c_norm, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLX y]
    exact hflat.2.1 (by change ⟪halfTurnX_E3 y, e3_9c⟫ = c; rw [hRX_inner]; linarith [show ⟪y, e3_9c⟫ = -c from hy])
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnX_E3 y₀, ⟨(hLX y₀).mpr hy₀.1, mt (hSX y₀).mp hy₀.2⟩, by rw [hRX_inner, hy₀P]⟩
  · intro y hy hyP z hz v hv
    have hRy : halfTurnX_E3 y ∈ L \ S := ⟨(hLX y).mpr hy.1, mt (hSX y).mp hy.2⟩
    have hRyP : ⟪halfTurnX_E3 y, e3_9c⟫ = c := by rw [hRX_inner, hyP, neg_neg]
    have hRz : halfTurnX_E3 z ∈ A.leaf (halfTurnX_E3 y) := by
      rw [← hlX y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnX_linEquiv v ∈ A.tangentPlane (halfTurnX_E3 z) := by
      rw [htX z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRy hRyP _ hRz _ hRv
    rw [inner_e3_9c] at h0 ⊢
    simpa [halfTurnX_linEquiv, halfTurnX] using neg_eq_zero.mp h0

/-- `R₃` half-turn reflection invariance for `e₁`-flat blowdown planes:
`IsFlatBlowdownPlane A e1 c → IsFlatBlowdownPlane A e1 (-c)`. -/
theorem flat_plane_e1_neg (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e1_9c c) :
    IsFlatBlowdownPlane A e1_9c (-c) := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨_, htZ, _, hlZ⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRZ_inner (y : E3) : ⟪halfTurnZ_E3 y, e1_9c⟫ = -⟪y, e1_9c⟫ := by
    rw [inner_e1_9c, inner_e1_9c]; simp [halfTurnZ_E3, halfTurnZ]
  refine ⟨e1_9c_norm, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLZ y]
    exact hflat.2.1 (by change ⟪halfTurnZ_E3 y, e1_9c⟫ = c; rw [hRZ_inner]; linarith [show ⟪y, e1_9c⟫ = -c from hy])
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnZ_E3 y₀, ⟨(hLZ y₀).mpr hy₀.1, mt (hSZ y₀).mp hy₀.2⟩, by rw [hRZ_inner, hy₀P]⟩
  · intro y hy hyP z hz v hv
    have hRz0 : halfTurnZ_E3 y ∈ L \ S := ⟨(hLZ y).mpr hy.1, mt (hSZ y).mp hy.2⟩
    have hRz0P : ⟪halfTurnZ_E3 y, e1_9c⟫ = c := by rw [hRZ_inner, hyP, neg_neg]
    have hRz : halfTurnZ_E3 z ∈ A.leaf (halfTurnZ_E3 y) := by
      rw [← hlZ y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnZ_linEquiv v ∈ A.tangentPlane (halfTurnZ_E3 z) := by
      rw [htZ z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRz0 hRz0P _ hRz _ hRv
    rw [inner_e1_9c] at h0 ⊢
    simpa [halfTurnZ_linEquiv, halfTurnZ] using neg_eq_zero.mp h0

/-! ### Part 3: Leaf Separation by Flat Blowdown Planes & One-Sided Closure -/

/-- Any regular leaf starting strictly above a flat blowdown plane `P_c = {y | ⟪y, n₀⟫ = c}`
remains strictly above `P_c`. -/
theorem regular_leaf_strictly_above_flat_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} {c : ℝ}
    (hflat : IsFlatBlowdownPlane A n₀ c)
    {x : E3} (hx : x ∈ L \ S) (hgt : c < ⟪x, n₀⟫) :
    ∀ y ∈ A.leaf x, c < ⟪y, n₀⟫ := by
  have hstep : ∀ u v : E3, A.directStep u v → u ∈ A.leaf x → (c < ⟪u, n₀⟫ ↔ c < ⟪v, n₀⟫) := by
    intro u v hds hu_leaf
    obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, ζ, hζ_ball, hPζ⟩ := hds
    let P := A.patches u hu_reg
    let φ : ℂ → ℝ := fun w => ⟪coordinateToEuclidean (P.position w), n₀⟫
    have hball_leaf : ∀ w ∈ ball (0 : ℂ) r, coordinateToEuclidean (P.position w) ∈ A.leaf x := fun w hw =>
      Relation.EqvGen.trans x u _ hu_leaf
        (Relation.EqvGen.rel _ _ ⟨hu_reg, hreg_ball w hw, r, hr_pos, hr_le, hreg_ball, w, hw, rfl⟩)
    have hne_c : ∀ w ∈ ball (0 : ℂ) r, φ w ≠ c := by
      intro w hw heq
      let p_w : E3 := coordinateToEuclidean (P.position w)
      have hpw_leaf : p_w ∈ A.leaf x := hball_leaf w hw
      have hpw_reg : p_w ∈ L \ S := A.leaf_subset_regular hx hpw_leaf
      have hleaf_eq : A.leaf p_w = A.leaf x :=
        (A.leaf_eq_or_disjoint p_w x).resolve_right (Set.not_disjoint_iff.mpr ⟨p_w, A.mem_leaf_self p_w, hpw_leaf⟩)
      have hx_in : x ∈ A.leaf p_w := hleaf_eq.symm ▸ A.mem_leaf_self x
      have hx_eq : ⟪x, n₀⟫ = c :=
        (A.leaf_contained_in_plane_of_constant_normal p_w n₀ (hflat.2.2.2 p_w hpw_reg heq) x hx_in).trans heq
      linarith
    have hφ_cont : ContinuousOn φ (ball (0 : ℂ) r) := fun w hw =>
      (((innerSL ℝ n₀).continuous.comp coordinateToEuclidean.continuous).continuousAt.comp
        (P.analytic w (ball_subset_ball hr_le hw)).continuousAt).congr
        (Eventually.of_forall fun z => by
          change ⟪n₀, coordinateToEuclidean (P.position z)⟫ = ⟪coordinateToEuclidean (P.position z), n₀⟫
          exact real_inner_comm _ _) |>.continuousWithinAt
    let U₁ : Set ℂ := {w ∈ ball (0 : ℂ) r | c < φ w}
    let U₂ : Set ℂ := {w ∈ ball (0 : ℂ) r | φ w < c}
    have hU₁_open : IsOpen U₁ := hφ_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hU₂_open : IsOpen U₂ := hφ_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hcov : ball (0 : ℂ) r ⊆ U₁ ∪ U₂ := fun w hw => by
      rcases lt_or_gt_of_ne (hne_c w hw) with hlt | hgt'
      · exact Or.inr ⟨hw, hlt⟩
      · exact Or.inl ⟨hw, hgt'⟩
    have hφ0 : φ 0 = ⟪u, n₀⟫ := by dsimp only [φ]; rw [P.center]
    have hφζ : φ ζ = ⟪v, n₀⟫ := by dsimp only [φ]; rw [hPζ]
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr_pos
    constructor
    · intro hgu
      by_contra hnv
      have hlv : φ ζ < c := lt_of_le_of_ne (by rw [hφζ]; exact not_lt.mp hnv) (hne_c ζ hζ_ball)
      obtain ⟨w, _, hw₁, hw₂⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
        ⟨0, h0b, h0b, by rwa [hφ0]⟩ ⟨ζ, hζ_ball, hζ_ball, hlv⟩
      linarith [hw₁.2, hw₂.2]
    · intro hgv
      by_contra hnu
      have hlu : φ 0 < c := lt_of_le_of_ne (by rw [hφ0]; exact not_lt.mp hnu) (hne_c 0 h0b)
      obtain ⟨w, _, hw₁, hw₂⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
        ⟨ζ, hζ_ball, hζ_ball, by rwa [hφζ]⟩ ⟨0, h0b, h0b, hlu⟩
      linarith [hw₁.2, hw₂.2]
  have hall : ∀ u v : E3, Relation.EqvGen A.directStep u v → u ∈ A.leaf x → (c < ⟪u, n₀⟫ ↔ c < ⟪v, n₀⟫) := by
    intro u v huv
    induction huv with
    | rel u v hds => exact fun hu => hstep u v hds hu
    | refl u => exact fun _ => Iff.rfl
    | symm u v huv ih =>
      intro hv
      exact (ih (Relation.EqvGen.trans x v u hv (Relation.EqvGen.symm u v huv))).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu
      exact (ih1 hu).trans (ih2 (Relation.EqvGen.trans x u v hu huv))
  intro y hy
  exact (hall x y hy (A.mem_leaf_self x)).mp hgt

/-- Symmetric version: any regular leaf starting strictly below `P_c` remains strictly below `P_c`. -/
theorem regular_leaf_strictly_below_flat_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} {c : ℝ}
    (hflat : IsFlatBlowdownPlane A n₀ c)
    {x : E3} (hx : x ∈ L \ S) (hlt : ⟪x, n₀⟫ < c) :
    ∀ y ∈ A.leaf x, ⟪y, n₀⟫ < c := by
  intro y hy
  have h1 := regular_leaf_strictly_above_flat_plane A (flat_plane_neg_normal A hflat) hx
    (by rw [inner_neg_right]; linarith) y hy
  rw [inner_neg_right] at h1
  linarith

/-- Any regular leaf starting strictly between two parallel flat blowdown planes `P_{c₁}` and
`P_{c₂}` stays strictly inside the open slab `{c₁ < ⟪y, n₀⟫ < c₂}`. -/
theorem regular_leaf_trapped_in_flat_slab
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} {c₁ c₂ : ℝ}
    (hflat₁ : IsFlatBlowdownPlane A n₀ c₁) (hflat₂ : IsFlatBlowdownPlane A n₀ c₂)
    {x : E3} (hx : x ∈ L \ S) (h1 : c₁ < ⟪x, n₀⟫) (h2 : ⟪x, n₀⟫ < c₂) :
    ∀ y ∈ A.leaf x, c₁ < ⟪y, n₀⟫ ∧ ⟪y, n₀⟫ < c₂ := fun y hy =>
  ⟨regular_leaf_strictly_above_flat_plane A hflat₁ hx h1 y hy,
   regular_leaf_strictly_below_flat_plane A hflat₂ hx h2 y hy⟩

/-- **One-Sided Closedness of Flat Blowdown Planes (limit from above)**:
if `h k → h₀` with `h₀ < h k` and `IsFlatBlowdownPlane A n₀ (h k)` for all `k`, and the limit
plane `{y | ⟪y, n₀⟫ = h₀}` contains at least one nonsingular point `y₀ ∉ S`, then
`IsFlatBlowdownPlane A n₀ h₀`! -/
theorem isFlatBlowdownPlane_of_tendsto_gt
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    {h : ℕ → ℝ} {h₀ : ℝ} (hgt : ∀ k, h₀ < h k) (hlim : Tendsto h atTop (𝓝 h₀))
    (hflat : ∀ k, IsFlatBlowdownPlane A n₀ (h k))
    {y₀ : E3} (hy₀_P : ⟪y₀, n₀⟫ = h₀) (hy₀_notS : y₀ ∉ S) :
    IsFlatBlowdownPlane A n₀ h₀ := by
  have hP_sub_L : {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ L := by
    intro y hy
    let y_seq : ℕ → E3 := fun k => y + (h k - h₀) • n₀
    have hy_in_L (k : ℕ) : y_seq k ∈ L := by
      apply (hflat k).2.1
      change ⟪y + (h k - h₀) • n₀, n₀⟫ = h k
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]
      have hy' : ⟪y, n₀⟫ = h₀ := hy
      simp [hy']
    have hy_tend : Tendsto y_seq atTop (𝓝 y) := by
      have h1 : Tendsto (fun k => (h k - h₀) • n₀) atTop (𝓝 ((h₀ - h₀) • n₀)) :=
        (hlim.sub tendsto_const_nhds).smul_const n₀
      simpa [y_seq, sub_self, zero_smul, add_zero] using tendsto_const_nhds.add h1
    exact A.closedL.mem_of_tendsto hy_tend (Eventually.of_forall hy_in_L)
  refine ⟨hn₀, hP_sub_L, ⟨y₀, ⟨hP_sub_L hy₀_P, hy₀_notS⟩, hy₀_P⟩, ?_⟩
  intro y hy hyP z hz v hv
  have hle_all : ∀ w ∈ A.leaf y, ⟪w, n₀⟫ ≤ h₀ := by
    intro w hw
    have hlt_k (k : ℕ) : ⟪w, n₀⟫ < h k :=
      regular_leaf_strictly_below_flat_plane A (hflat k) hy (by rw [hyP]; exact hgt k) w hw
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => (hlt_k k).le)
  have hge_neg : ∀ w ∈ A.leaf y, -h₀ ≤ ⟪w, -n₀⟫ := fun w hw => by
    rw [inner_neg_right]; exact neg_le_neg (hle_all w hw)
  have hat_neg : ⟪y, -n₀⟫ = -h₀ := by rw [inner_neg_right, hyP]
  have hconst := (leaf_height_const_of_ge_and_attained A hy hge_neg hat_neg).2 z hz v hv
  rw [inner_neg_right] at hconst
  exact neg_eq_zero.mp hconst

/-- **One-Sided Closedness of Flat Blowdown Planes (limit from below)**:
if `h k → h₀` with `h k < h₀` and `IsFlatBlowdownPlane A n₀ (h k)` for all `k`, and
`{y | ⟪y, n₀⟫ = h₀}` contains at least one nonsingular point `y₀ ∉ S`, then
`IsFlatBlowdownPlane A n₀ h₀`! -/
theorem isFlatBlowdownPlane_of_tendsto_lt
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    {h : ℕ → ℝ} {h₀ : ℝ} (hlt : ∀ k, h k < h₀) (hlim : Tendsto h atTop (𝓝 h₀))
    (hflat : ∀ k, IsFlatBlowdownPlane A n₀ (h k))
    {y₀ : E3} (hy₀_P : ⟪y₀, n₀⟫ = h₀) (hy₀_notS : y₀ ∉ S) :
    IsFlatBlowdownPlane A n₀ h₀ := by
  have hneg := isFlatBlowdownPlane_of_tendsto_gt A (n₀ := -n₀) (by rw [norm_neg]; exact hn₀)
    (h := fun k => -h k) (h₀ := -h₀) (fun k => neg_lt_neg (hlt k)) hlim.neg
    (fun k => flat_plane_neg_normal A (hflat k)) (by rw [inner_neg_right, hy₀_P]) hy₀_notS
  simpa only [neg_neg] using flat_plane_neg_normal A hneg

/-- **Horizontal Zero-Plane Closure**: if arbitrarily small positive heights `c > 0` admit
horizontal flat blowdown planes `IsFlatBlowdownPlane A e3 c`, then `S ∩ {y | y 2 = 0} ⊆ {0}`
AND `IsFlatBlowdownPlane A e3 0`! -/
theorem isFlatBlowdownPlane_e3_zero_of_dense_pos
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hdense : ∀ ε > 0, ∃ c ∈ Ioo (0 : ℝ) ε, IsFlatBlowdownPlane A e3_9c c) :
    S ∩ {y : E3 | y 2 = 0} ⊆ {0} ∧ IsFlatBlowdownPlane A e3_9c 0 := by
  have hS0 : S ∩ {y : E3 | y 2 = 0} ⊆ {0} :=
    zero_plane_no_nonzero_singular_of_dense_horizontal_planes cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside hdense
  refine ⟨hS0, ?_⟩
  choose hseq hh_in hh_flat using fun k : ℕ => hdense (1 / ((k : ℝ) + 1)) (by positivity)
  have hh_lim : Tendsto hseq atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun k => (hh_in k).1.le) (fun k => (hh_in k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have he1_notS : e1_9c ∉ S := fun he1S => by
    have hmem : e1_9c ∈ ({(0 : E3)} : Set E3) := hS0 ⟨he1S, rfl⟩
    rw [mem_singleton_iff] at hmem
    have h0 : (e1_9c : E3) 0 = 0 := congrArg (fun v : E3 => v 0) hmem
    norm_num [e1_9c] at h0
  exact isFlatBlowdownPlane_of_tendsto_gt A e3_9c_norm (fun k => (hh_in k).1) hh_lim hh_flat
    (by rw [inner_e3_9c]; rfl) he1_notS

/-- **`e₁` Zero-Plane Closure**: symmetric `e₁` version of `isFlatBlowdownPlane_e3_zero_of_dense_pos`. -/
theorem isFlatBlowdownPlane_e1_zero_of_dense_pos
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hdense : ∀ ε > 0, ∃ c ∈ Ioo (0 : ℝ) ε, IsFlatBlowdownPlane A e1_9c c) :
    S ∩ {y : E3 | y 0 = 0} ⊆ {0} ∧ IsFlatBlowdownPlane A e1_9c 0 := by
  have hS0 : S ∩ {y : E3 | y 0 = 0} ⊆ {0} :=
    x1_zero_plane_no_nonzero_singular_of_dense_x1_planes cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside hdense
  refine ⟨hS0, ?_⟩
  choose hseq hh_in hh_flat using fun k : ℕ => hdense (1 / ((k : ℝ) + 1)) (by positivity)
  have hh_lim : Tendsto hseq atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun k => (hh_in k).1.le) (fun k => (hh_in k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have he3_notS : e3_9c ∉ S := fun he3S => by
    have hmem : e3_9c ∈ ({(0 : E3)} : Set E3) := hS0 ⟨he3S, rfl⟩
    rw [mem_singleton_iff] at hmem
    have h2 : (e3_9c : E3) 2 = 0 := congrArg (fun v : E3 => v 2) hmem
    norm_num [e3_9c] at h2
  exact isFlatBlowdownPlane_of_tendsto_gt A e1_9c_norm (fun k => (hh_in k).1) hh_lim hh_flat
    (by rw [inner_e1_9c]; rfl) he3_notS

/-! ### Part 4: Slab Containment of Min/Max Flat Blowdown Planes -/

/-- Any nonempty closed leaf-saturated regular subset `F ⊆ L \ S` contained in a closed slab
`{c₁ ≤ ⟪y, n₀⟫ ≤ c₂}` contains BOTH a bottom flat blowdown plane `IsFlatBlowdownPlane A n₀ h₁`
and a top flat blowdown plane `IsFlatBlowdownPlane A n₀ h₂` (`c₁ ≤ h₁ ≤ h₂ ≤ c₂`). -/
theorem closed_regular_subset_slab_contains_min_max_planes
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub : F ⊆ L \ S) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₁ c₂ : ℝ}
    (hF_slab : ∀ y ∈ F, c₁ ≤ ⟪y, n₀⟫ ∧ ⟪y, n₀⟫ ≤ c₂) :
    ∃ h₁ h₂ : ℝ, c₁ ≤ h₁ ∧ h₁ ≤ h₂ ∧ h₂ ≤ c₂ ∧
      IsFlatBlowdownPlane A n₀ h₁ ∧ {y : E3 | ⟪y, n₀⟫ = h₁} ⊆ F ∧
      IsFlatBlowdownPlane A n₀ h₂ ∧ {y : E3 | ⟪y, n₀⟫ = h₂} ⊆ F := by
  obtain ⟨h₁, hh₁_ge, hfl₁, hsub₁⟩ :=
    closed_regular_subset_halfspace_contains_plane A hF_ne hF_sub hF_closed hF_sat hn₀
      (fun y hy => (hF_slab y hy).1)
  obtain ⟨h₂, hh₂_le, hfl₂, hsub₂⟩ :=
    closed_regular_subset_upper_halfspace_contains_plane A hF_ne hF_sub hF_closed hF_sat hn₀
      (fun y hy => (hF_slab y hy).2)
  -- `h₁` is attained on `F` (`h₁ • n₀ ∈ F`), and `h₂` is attained on `F` (`h₂ • n₀ ∈ F`),
  -- wait: `h₁` and `h₂` come from `sInf` and `sSup`? Even simpler: pick `y₁ ∈ {⟪y, n₀⟫ = h₁} ⊆ F`
  -- and note `h₁ ≤ c₂`; to ensure `h₁ ≤ h₂`, take `min h₁ h₂` and `max h₁ h₂`!
  rcases le_total h₁ h₂ with hle | hle
  · exact ⟨h₁, h₂, hh₁_ge, hle, hh₂_le, hfl₁, hsub₁, hfl₂, hsub₂⟩
  · have hh₂_ge : c₁ ≤ h₂ := by
      obtain ⟨y₂, _, hy₂_P⟩ := hfl₂.2.2.1
      rw [← hy₂_P]; exact (hF_slab y₂ (hsub₂ hy₂_P)).1
    have hh₁_le : h₁ ≤ c₂ := by
      obtain ⟨y₁, _, hy₁_P⟩ := hfl₁.2.2.1
      rw [← hy₁_P]; exact (hF_slab y₁ (hsub₁ hy₁_P)).2
    exact ⟨h₂, h₁, hh₂_ge, hle, hh₁_le, hfl₂, hsub₂, hfl₁, hsub₁⟩

end TwoAxisHelicoid.Paper
