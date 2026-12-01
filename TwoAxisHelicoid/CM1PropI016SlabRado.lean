import TwoAxisHelicoid.MinimalGraphComparison
import TwoAxisHelicoid.TubeBarrierRado
import TwoAxisHelicoid.TubeSphereTransversal
import TwoAxisHelicoid.TubeStableDisk
import TwoAxisHelicoid.TubeLoopTrace
import TwoAxisHelicoid.MinimalSurfaceGenericRadii
import TwoAxisHelicoid.ConformalDomainStableImmersion
import TwoAxisHelicoid.TubeSheetUpgrade
import TwoAxisHelicoid.CurvatureScaleDilation

/-!
# Radó Separating Minimal Graph Between Two Minimal Graphs (`CM1PropI016SlabRado`)

Proves `cm1_prop_I016_rado_separating_graph`: given a closed embedded regular minimal surface
`(M, Y)`, a disk `closedBall w_c R_d ⊂ ball w_c R_open`, and two smooth minimal graphs `S₂ < S₁`
on `ball w_c R_open` where the graph of `S₂` lies on `range Y`, there exists a continuous function
`v_Q : ℂ → ℝ` on `closedBall w_c R_d` (smooth minimal graph on `ball w_c R_d`) satisfying:
* `∀ w ∈ ball w_c R_d, S₂ w < v_Q w ∧ v_Q w < S₁ w`,
* `∀ w ∈ ball w_c R_d, ∀ m : M, Y m ≠ euclideanGraph v_Q w`.

Proof:
1. By `tube_local_normal_distance` and Rolle's theorem on compact `closedBall w_c R_d`, a small
   vertical pushoff `{(w, S₂ w + δ) | w ∈ closedBall w_c R_d}` is disjoint from `range Y` and lies
   strictly below `S₁`.
2. Choose a generic transverse radius `R_Ω` (`minimal_surface_exists_regular_radius`) enclosing the
   pushoff graph, set `Ω := ball 0 R_Ω \ range (coordinateToEuclidean ∘ Y)`, and solve the F6
   conformal-domain Plateau problem (`tube_transverse_region_barrier` + `tube_disk_trace_loop` +
   `IsTubeRegionBarrier.stable_disk`) spanning the pushed-off boundary circle `{(w, S₂ w + δ) |
   w ∈ sphere w_c R_d}`.
3. By Radó's theorem (`tube_morrey_circle_graph` + `harmonic_monotone_circle_full_rank`) and
   `canonical_domain_regular_stable_immersion` + `section_height_minimal_graph`, the interior of
   the Morrey disk is a smooth minimal graph `v_Q` over `ball w_c R_d` avoiding all of `range Y`,
   extending continuously to `S₂ + δ` on `sphere w_c R_d`.
4. Applying `minimal_graph_strict_comparison_ball` twice (`S₂ < v_Q` and `v_Q < S₁`) yields
   `S₂ w < v_Q w < S₁ w` throughout `ball w_c R_d`, with zero gradient hypothesis on `v_Q`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Vertical pushoff of an embedded graph avoids the whole surface -/

private lemma cm1_rado_vertical_pushoff_disjoint_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {R_d R_open : ℝ} (hRd : 0 < R_d) (hRlt : R_d < R_open)
    {S₂ : ℂ → ℝ} (hS₂ : ContDiffOn ℝ ∞ S₂ (ball (0 : ℂ) R_open))
    (hOn : ∀ w ∈ ball (0 : ℂ) R_open, ∃ m : M, Y m = euclideanGraph S₂ w) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ w ∈ closedBall (0 : ℂ) R_d,
      ∀ m : M, Y m ≠ euclideanGraph (fun z => S₂ z + δ) w := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let e3 : 𝔼 := coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)
  have he3_norm : ‖e3‖ = 1 := by
    have hsq : ‖e3‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [e3, dotProduct, Fin.sum_univ_three]
    nlinarith [norm_nonneg e3]
  -- Local clearance around each `w₀ ∈ closedBall 0 R_d`
  have hlocal : ∀ w₀ ∈ closedBall (0 : ℂ) R_d,
      ∃ r > 0, ∃ δ_loc > 0, ∀ w ∈ ball w₀ r, ∀ δ ∈ Ioo 0 δ_loc,
        ∀ m : M, Y m ≠ euclideanGraph (fun z => S₂ z + δ) w := by
    intro w₀ hw₀
    have hw₀_open : w₀ ∈ ball (0 : ℂ) R_open := by
      rw [mem_closedBall, dist_zero_right] at hw₀
      rw [mem_ball, dist_zero_right]; linarith only [hw₀, hRlt]
    obtain ⟨m₀, hm₀⟩ := hOn w₀ hw₀_open
    obtain ⟨ζ, τ, hζ0, hnear⟩ :=
      tube_local_normal_distance embedded (regular m₀) (mem_chart_source ℂ m₀)
    have hS₂_at : ContDiffAt ℝ ∞ S₂ w₀ := hS₂.contDiffAt (isOpen_ball.mem_nhds hw₀_open)
    have hG_at : ContDiffAt ℝ ∞ (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) w₀ :=
      coordinateToEuclidean.contDiff.contDiffAt.comp w₀ (euclideanGraph_contDiffAt hS₂_at)
    have hG0 : coordinateToEuclidean (euclideanGraph S₂ w₀) = X m₀ := by
      change coordinateToEuclidean (euclideanGraph S₂ w₀) = coordinateToEuclidean (Y m₀)
      rw [hm₀]
    -- `τ ∘ (X ∘ euclideanGraph S₂)` vanishes identically near `w₀`
    have hτG_zero : (fun w => τ (coordinateToEuclidean (euclideanGraph S₂ w))) =ᶠ[𝓝 w₀] 0 := by
      have hG_tend : Tendsto (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) (𝓝 w₀) (𝓝 (X m₀)) := by
        rw [← hG0]; exact hG_at.continuousAt
      filter_upwards [isOpen_ball.mem_nhds hw₀_open, hG_tend.eventually hnear] with w hw hy
      obtain ⟨m, hm⟩ := hOn w hw
      have hmem : coordinateToEuclidean (euclideanGraph S₂ w) ∈ range X := ⟨m, by simp [X, hm]⟩
      have hdist0 : infDist (coordinateToEuclidean (euclideanGraph S₂ w)) (range X) = 0 :=
        infDist_zero_of_mem hmem
      have habs : |τ (coordinateToEuclidean (euclideanGraph S₂ w))| = 0 := by
        rw [← hy.2.2.2.2.2.2.2.2, hdist0]
      exact abs_eq_zero.mp habs
    have hfd_zero : fderiv ℝ (fun w => τ (coordinateToEuclidean (euclideanGraph S₂ w))) w₀ = 0 := by
      rw [hτG_zero.fderiv_eq]; simp
    have hy0 := hnear.self_of_nhds
    have hτ_diff0 : DifferentiableAt ℝ τ (X m₀) := hy0.2.1.differentiableAt (by simp)
    have hG_diff0 : DifferentiableAt ℝ (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) w₀ :=
      hG_at.differentiableAt (by simp)
    have hS₂_diff0 : DifferentiableAt ℝ S₂ w₀ := hS₂_at.differentiableAt (by simp)
    have hchain : fderiv ℝ (fun w => τ (coordinateToEuclidean (euclideanGraph S₂ w))) w₀ =
        (fderiv ℝ τ (X m₀)).comp
          (fderiv ℝ (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) w₀) := by
      have h1 : HasFDerivAt τ (fderiv ℝ τ (X m₀)) (coordinateToEuclidean (euclideanGraph S₂ w₀)) := by
        rw [hG0]; exact hτ_diff0.hasFDerivAt
      exact (h1.comp w₀ hG_diff0.hasFDerivAt).fderiv
    -- Show `fderiv ℝ τ (X m₀) e3 ≠ 0`
    let n₀ : 𝔼 := euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) (ζ (X m₀))
    have hn₀_unit : ‖n₀‖ = 1 := tube_chart_normal_unit (regular m₀) hy0.1
    have hfdτ0 : fderiv ℝ τ (X m₀) = innerSL ℝ n₀ := hy0.2.2.2.2.1
    have hperp : ∀ v : ℂ, ⟪n₀, coordinateToEuclidean (fderiv ℝ (euclideanGraph S₂) w₀ v)⟫ = 0 := by
      intro v
      have h0 : fderiv ℝ (fun w => τ (coordinateToEuclidean (euclideanGraph S₂ w))) w₀ v = 0 := by
        rw [hfd_zero]; rfl
      rw [hchain, ContinuousLinearMap.comp_apply, hfdτ0, innerSL_apply_apply] at h0
      have hcompG : fderiv ℝ (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) w₀ =
          coordinateToEuclidean.comp (fderiv ℝ (euclideanGraph S₂) w₀) :=
        (coordinateToEuclidean.hasFDerivAt.comp w₀
          ((euclideanGraph_contDiffAt hS₂_at).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hcompG, ContinuousLinearMap.comp_apply] at h0
      exact h0
    have hne3 : fderiv ℝ τ (X m₀) e3 ≠ 0 := by
      rw [hfdτ0, innerSL_apply_apply]
      intro heq0
      have h1 := hperp 1
      have hI := hperp I
      rw [euclideanGraph_fderiv hS₂_diff0] at h1 hI
      rw [EuclideanSpace.inner_eq_star_dotProduct] at heq0 h1 hI
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, e3, coordinateToEuclidean_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, add_zero] at heq0 h1 hI
      have hn2 : n₀.ofLp 2 = 0 := by linarith only [heq0]
      have hn0 : n₀.ofLp 0 = 0 := by rw [hn2, mul_zero, add_zero] at h1; exact h1
      have hn1 : n₀.ofLp 1 = 0 := by rw [hn2, mul_zero, add_zero, zero_add] at hI; exact hI
      have hnorm0 : ‖n₀‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
      rw [hn₀_unit] at hnorm0
      norm_num at hnorm0
    -- On a ball `ball (X m₀) ρ`, both `hnear` and `fderiv ℝ τ y e3 ≠ 0` hold
    have hfd_cont : ContinuousAt (fun y => fderiv ℝ τ y e3) (X m₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ e3).continuous.continuousAt).comp
        (hy0.2.1.fderiv_right (m := 1) (by simp)).continuousAt
    have hboth : ∀ᶠ y in 𝓝 (X m₀),
        (ContDiffAt ℝ ∞ τ y ∧ infDist y (range X) = |τ y|) ∧ fderiv ℝ τ y e3 ≠ 0 := by
      filter_upwards [hnear, hfd_cont.eventually_ne hne3] with y hy hne
      exact ⟨⟨hy.2.1, hy.2.2.2.2.2.2.2.2⟩, hne⟩
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff.mp hboth
    have hG_tend : Tendsto (fun w => coordinateToEuclidean (euclideanGraph S₂ w)) (𝓝 w₀) (𝓝 (X m₀)) := by
      rw [← hG0]; exact hG_at.continuousAt
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w₀ hw₀_open
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
      (hG_tend.eventually (Metric.ball_mem_nhds (X m₀) (half_pos hρ_pos)))
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ρ / 2, half_pos hρ_pos, fun w hw δ hδ m hm => ?_⟩
    have hw_open : w ∈ ball (0 : ℂ) R_open :=
      hr₁_sub (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _)))
    have hw_dist : dist (coordinateToEuclidean (euclideanGraph S₂ w)) (X m₀) < ρ / 2 :=
      mem_ball.mp (hr₂_sub (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)))
    -- Consider `φ(t) = τ(X(w, S₂ w) + t • e3)` on `[0, δ]`
    let base : 𝔼 := coordinateToEuclidean (euclideanGraph S₂ w)
    let γ : ℝ → 𝔼 := fun t => base + t • e3
    have hγ_in : ∀ t ∈ Icc 0 δ, dist (γ t) (X m₀) < ρ := fun t ht => by
      have h1 : dist (γ t) base ≤ |t| := by
        rw [dist_eq_norm, show γ t - base = t • e3 by simp [γ], norm_smul, Real.norm_eq_abs,
          he3_norm, mul_one]
      have habs : |t| ≤ δ := by rw [abs_of_nonneg ht.1]; exact ht.2
      have htri := dist_triangle (γ t) base (X m₀)
      linarith only [htri, h1, habs, hδ.2, hw_dist]
    have hφ_deriv : ∀ t ∈ Icc 0 δ, HasDerivAt (τ ∘ γ) (fderiv ℝ τ (γ t) e3) t := fun t ht => by
      let L_γ : ℝ →L[ℝ] 𝔼 := (ContinuousLinearMap.id ℝ ℝ).smulRight e3
      have hγ_fd : HasFDerivAt γ L_γ t := by
        have h1 : HasFDerivAt (fun s : ℝ => base + L_γ s) L_γ t :=
          (L_γ.hasFDerivAt (x := t)).const_add base
        exact h1
      have hτ_d : HasFDerivAt τ (fderiv ℝ τ (γ t)) (γ t) :=
        ((hρ_ball (hγ_in t ht)).1.1.differentiableAt (by simp)).hasFDerivAt
      have hcomp := (hτ_d.comp t hγ_fd).hasDerivAt
      simpa [L_γ] using hcomp
    have hφ_cont : ContinuousOn (τ ∘ γ) (Icc 0 δ) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ0 : (τ ∘ γ) 0 = 0 := by
      obtain ⟨m_w, hm_w⟩ := hOn w hw_open
      have hmem : γ 0 ∈ range X := ⟨m_w, by simp [X, γ, base, hm_w]⟩
      have habs : |τ (γ 0)| = 0 := by
        rw [← (hρ_ball (hγ_in 0 ⟨le_rfl, hδ.1.le⟩)).1.2, infDist_zero_of_mem hmem]
      exact abs_eq_zero.mp habs
    have hγδ_eq : γ δ = X m := by
      change coordinateToEuclidean (euclideanGraph S₂ w) + δ • e3 = coordinateToEuclidean (Y m)
      rw [hm]
      ext i
      fin_cases i <;> simp [e3, euclideanGraph, coordinateToEuclidean_apply]
    have hφδ : (τ ∘ γ) δ = 0 := by
      have hmem : γ δ ∈ range X := ⟨m, hγδ_eq.symm⟩
      have habs : |τ (γ δ)| = 0 := by
        rw [← (hρ_ball (hγ_in δ ⟨hδ.1.le, le_rfl⟩)).1.2, infDist_zero_of_mem hmem]
      exact abs_eq_zero.mp habs
    obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hδ.1 hφ_cont (hφ0.trans hφδ.symm)
    have hc_eq : deriv (τ ∘ γ) c = fderiv ℝ τ (γ c) e3 :=
      (hφ_deriv c (Ioo_subset_Icc_self hc_mem)).deriv
    rw [hc_eq] at hc_deriv
    exact (hρ_ball (hγ_in c (Ioo_subset_Icc_self hc_mem))).2 hc_deriv
  -- Compact subcover of `closedBall 0 R_d`
  choose r hr_pos δ_loc hδ_pos hclear using fun (w : closedBall (0 : ℂ) R_d) => hlocal w.1 w.2
  have hcov : closedBall (0 : ℂ) R_d ⊆ ⋃ w : closedBall (0 : ℂ) R_d, ball w.1 (r w) := fun w hw =>
    mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hr_pos ⟨w, hw⟩)⟩
  obtain ⟨F, hF_cov⟩ := (isCompact_closedBall (0 : ℂ) R_d).elim_finite_subcover
    (fun w : closedBall (0 : ℂ) R_d => ball w.1 (r w)) (fun _ => isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R_d := mem_closedBall_self hRd.le
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov h0)
    exact ⟨w, hwF⟩
  let δ₀ : ℝ := F.inf' hF_ne δ_loc
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun w _ => hδ_pos w
  refine ⟨δ₀, hδ₀_pos, fun δ hδ w hw m => ?_⟩
  obtain ⟨w₀, hw₀F, hw_ball⟩ := mem_iUnion₂.mp (hF_cov hw)
  have hle : δ₀ ≤ δ_loc w₀ := Finset.inf'_le δ_loc hw₀F
  exact hclear w₀ w hw_ball δ ⟨hδ.1, lt_of_lt_of_le hδ.2 hle⟩ m

/-! ## 2. Translation invariance of `MinimalGraphEquation` -/

private lemma cm1_rado_minimalGraphEquation_translate {u : ℂ → ℝ} {w_c z : ℂ}
    (hm : MinimalGraphEquation u (z + w_c)) :
    MinimalGraphEquation (fun w => u (w + w_c)) z := by
  have hgs : ∀ d : ℂ, graphSlope (fun w => u (w + w_c)) d = fun y => graphSlope u d (y + w_c) :=
    fun d => funext fun y => by
      simp only [graphSlope, fderiv_comp_add_right]
  unfold MinimalGraphEquation at hm ⊢
  simp only [hgs, fderiv_comp_add_right]
  exact hm

/-! ## 3. Center-zero Radó separating minimal graph -/

theorem cm1_prop_I016_rado_separating_graph_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_d R_open : ℝ} (hRd : 0 < R_d) (hRlt : R_d < R_open)
    {S₂ S₁ : ℂ → ℝ}
    (hS₂_sm : ContDiffOn ℝ ∞ S₂ (ball (0 : ℂ) R_open))
    (hS₁_sm : ContDiffOn ℝ ∞ S₁ (ball (0 : ℂ) R_open))
    (hS₂_min : ∀ w ∈ ball (0 : ℂ) R_open, MinimalGraphEquation S₂ w)
    (hS₁_min : ∀ w ∈ ball (0 : ℂ) R_open, MinimalGraphEquation S₁ w)
    (hS_lt : ∀ w ∈ closedBall (0 : ℂ) R_d, S₂ w < S₁ w)
    (hS₂_on : ∀ w ∈ ball (0 : ℂ) R_open, ∃ m : M, Y m = euclideanGraph S₂ w) :
    ∃ v_Q : ℂ → ℝ,
      ContinuousOn v_Q (closedBall (0 : ℂ) R_d) ∧
      (∀ w ∈ ball (0 : ℂ) R_d, ContDiffAt ℝ ∞ v_Q w ∧ MinimalGraphEquation v_Q w) ∧
      (∀ w ∈ ball (0 : ℂ) R_d, S₂ w < v_Q w ∧ v_Q w < S₁ w) ∧
      (∀ w ∈ ball (0 : ℂ) R_d, ∀ m : M, Y m ≠ euclideanGraph v_Q w) := by
  classical
  have : SecondCountableTopology M := embedded.isEmbedding.secondCountableTopology
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hsub_open : closedBall (0 : ℂ) R_d ⊆ ball (0 : ℂ) R_open :=
    closedBall_subset_ball hRlt
  -- Step 1: Pick `δ > 0` clearing `range Y` and staying strictly below `S₁` on `closedBall 0 R_d`
  obtain ⟨δ₀, hδ₀_pos, hclear⟩ :=
    cm1_rado_vertical_pushoff_disjoint_zero embedded regular hRd hRlt hS₂_sm hS₂_on
  have hgap_cont : ContinuousOn (fun w => S₁ w - S₂ w) (closedBall (0 : ℂ) R_d) :=
    (hS₁_sm.continuousOn.sub hS₂_sm.continuousOn).mono hsub_open
  obtain ⟨w_min, hw_min_mem, hw_min_is⟩ :=
    (isCompact_closedBall (0 : ℂ) R_d).exists_isMinOn
      ⟨0, mem_closedBall_self hRd.le⟩ hgap_cont
  let gap : ℝ := S₁ w_min - S₂ w_min
  have hgap_pos : 0 < gap := sub_pos.mpr (hS_lt w_min hw_min_mem)
  let δ : ℝ := min (δ₀ / 2) (gap / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hgap_pos)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_lt_gap : ∀ w ∈ closedBall (0 : ℂ) R_d, S₂ w + δ < S₁ w := fun w hw => by
    have hle : gap ≤ S₁ w - S₂ w := isMinOn_iff.mp hw_min_is w hw
    have h1 : δ ≤ gap / 2 := min_le_right _ _
    linarith only [hle, h1, hgap_pos]
  -- Step 2: Smooth global cutoff `g : ℂ → ℝ` matching `S₂ + δ` on `closedBall 0 R_d`
  let R_mid : ℝ := (R_d + R_open) / 2
  have hRd_lt_mid : R_d < R_mid := by dsimp [R_mid]; linarith only [hRlt]
  have hmid_lt_open : R_mid < R_open := by dsimp [R_mid]; linarith only [hRlt]
  let ℓ_b : ℝ := R_mid ^ 2 - R_d ^ 2
  have hℓb_pos : 0 < ℓ_b := by dsimp [ℓ_b]; nlinarith only [hRd, hRd_lt_mid]
  let χ : ℂ → ℝ := fun w => tubeProfile ℓ_b (R_mid ^ 2 - (w.re ^ 2 + w.im ^ 2))
  have hχ_sm : ContDiff ℝ ∞ χ :=
    (tubeProfile_contDiff ℓ_b).comp
      (contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))
  have hχ_one : ∀ w ∈ closedBall (0 : ℂ) R_d, χ w = 1 := fun w hw => by
    have hnorm : w.re ^ 2 + w.im ^ 2 ≤ R_d ^ 2 := by
      have h1 : ‖w‖ ≤ R_d := mem_closedBall_zero_iff.mp hw
      have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith only [h1, hsq, norm_nonneg w, hRd]
    exact tubeProfile_of_ge hℓb_pos (by dsimp [ℓ_b]; linarith only [hnorm])
  have hχ_zero : ∀ w, R_mid ≤ ‖w‖ → χ w = 0 := fun w hw => by
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    exact tubeProfile_of_nonpos hℓb_pos (by nlinarith only [hw, hsq, hRd, hRd_lt_mid])
  let g : ℂ → ℝ := fun w => if w ∈ ball (0 : ℂ) R_open then χ w * S₂ w + δ else δ
  have hg_eq_closed : ∀ w ∈ closedBall (0 : ℂ) R_d, g w = S₂ w + δ := fun w hw => by
    simp only [g, hsub_open hw, ↓reduceIte, hχ_one w hw, one_mul]
  have hg_sm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) R_open
    · have h1 : ContDiffAt ℝ ∞ (fun z => χ z * S₂ z + δ) w :=
        (hχ_sm.contDiffAt.mul (hS₂_sm.contDiffAt (isOpen_ball.mem_nhds hw))).add contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      simp only [g, hz, ↓reduceIte]
    · have hgt : R_mid < ‖w‖ := by
        rw [mem_ball_zero_iff, not_lt] at hw; linarith only [hw, hmid_lt_open]
      refine (contDiffAt_const (c := δ)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hgt)] with z hz
      by_cases hz_in : z ∈ ball (0 : ℂ) R_open
      · simp only [g, hz_in, ↓reduceIte, hχ_zero z hz.le, zero_mul, zero_add]
      · simp only [g, hz_in, ↓reduceIte]
  -- Step 3: Smooth spanning disk `Φ : ℂ → 𝔼` over `closedBall 0 1`
  let Φ : ℂ → 𝔼 := fun z => coordinateToEuclidean (euclideanGraph g (R_d • z))
  have hΦ_sm : ContDiff ℝ ∞ Φ := by
    have hscale : ContDiff ℝ ∞ (fun z : ℂ => R_d • z) := contDiff_id.const_smul R_d
    have hgr : ContDiff ℝ ∞ (fun z : ℂ => euclideanGraph g (R_d • z)) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact Complex.reCLM.contDiff.comp hscale
      · exact Complex.imCLM.contDiff.comp hscale
      · exact hg_sm.comp hscale
    exact coordinateToEuclidean.contDiff.comp hgr
  have hΦ_disj : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∉ range X := by
    intro z hz ⟨m, hm⟩
    have hRz : R_d • z ∈ closedBall (0 : ℂ) R_d := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hRd.le]
      have hz1 := mem_closedBall_zero_iff.mp hz
      nlinarith only [hz1, hRd]
    have hYeq : Y m = euclideanGraph (fun w => S₂ w + δ) (R_d • z) := by
      have h1 : coordinateToEuclidean (Y m) = coordinateToEuclidean (euclideanGraph g (R_d • z)) := hm
      have h2 : Y m = euclideanGraph g (R_d • z) := by
        have := congrArg surfaceCartesianEquiv h1
        rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
      rw [h2]; ext i; fin_cases i
      · rfl
      · rfl
      · exact hg_eq_closed _ hRz
    exact hclear δ ⟨hδ_pos, hδ_lt_δ₀⟩ (R_d • z) hRz m hYeq
  -- Compact clearance distance `d_S > 0` and bounding norm `M_norm`
  have hrangeX_ne : (range X).Nonempty := by
    obtain ⟨m0, _⟩ := hS₂_on 0 (mem_ball_self (by linarith only [hRd, hRlt]))
    exact ⟨X m0, m0, rfl⟩
  have hclosedX : IsClosed (range X) := tube_surface_isClosed embedded
  have hK_ne : (Φ '' closedBall (0 : ℂ) 1).Nonempty := ⟨Φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  have hK_comp : IsCompact (Φ '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image hΦ_sm.continuous
  obtain ⟨x_d, hx_d_mem, hx_d_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_infDist_pt (range X)).continuousOn
  let d_S : ℝ := infDist x_d (range X)
  have hd_S_pos : 0 < d_S := by
    obtain ⟨z_d, hz_d, rfl⟩ := hx_d_mem
    exact (hclosedX.notMem_iff_infDist_pos hrangeX_ne).mp (hΦ_disj z_d hz_d)
  obtain ⟨x_n, hx_n_mem, hx_n_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  let R_min : ℝ := ‖x_n‖ + 2
  have hR_min_nn : 0 ≤ R_min := by dsimp [R_min]; linarith only [norm_nonneg x_n]
  -- Step 4: Generic transverse enclosing radius `R_Ω` and region barrier
  obtain ⟨R_Ω, hR_Ω_mem, hTrans⟩ :=
    minimal_surface_exists_regular_radius regular minimal (0 : 𝔼) hR_min_nn (by linarith : R_min < R_min + 1)
  have hR_Ω_pos : 0 < R_Ω := by linarith only [hR_Ω_mem.1, hR_min_nn]
  let Ω : Set 𝔼 := ball (0 : 𝔼) R_Ω \ range X
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff hclosedX
  have hΩ_clopen : IsOpen ((ball (0 : 𝔼) R_Ω \ range X) \ Ω) := by
    rw [Set.sdiff_self]; exact isOpen_empty
  obtain ⟨ℓ₀, hℓ₀_pos, hBar_all⟩ :=
    tube_transverse_region_barrier embedded regular minimal (0 : 𝔼) hR_Ω_pos hTrans
  let ℓ : ℝ := min (ℓ₀ / 2) (min (d_S / 4) (1 / 2))
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos) (lt_min (by positivity) (by norm_num))
  have hℓ_lt : ℓ < ℓ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hℓ₀_pos)
  have hBar := hBar_all ℓ hℓ_pos hℓ_lt Ω hΩ_open Subset.rfl hΩ_clopen
  have hΦ_core : ∀ z ∈ closedBall (0 : ℂ) 1,
      tubeBarrier Ω (range X) (0 : 𝔼) R_Ω ℓ (Φ z) = 1 := fun z hz => by
    have hnorm_le : ‖Φ z‖ ≤ ‖x_n‖ := isMaxOn_iff.mp hx_n_max (Φ z) ⟨z, hz, rfl⟩
    have hdist_ge : d_S ≤ infDist (Φ z) (range X) := isMinOn_iff.mp hx_d_min (Φ z) ⟨z, hz, rfl⟩
    have hmem_Ω : Φ z ∈ Ω := ⟨by rw [mem_ball_zero_iff]; linarith only [hnorm_le, hR_Ω_mem.1], hΦ_disj z hz⟩
    have h2ℓ_d : 2 * ℓ ≤ infDist (Φ z) (range X) := by
      have h1 : ℓ ≤ d_S / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h1, hdist_ge, hd_S_pos]
    have h2ℓ_b : 2 * ℓ ≤ R_Ω - ‖Φ z - (0 : 𝔼)‖ := by
      rw [sub_zero]
      have h1 : ℓ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [h1, hnorm_le, hR_Ω_mem.1]
    exact hBar.core (Φ z) hmem_Ω h2ℓ_d h2ℓ_b
  have hΦ_pos : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ hBar.positive := fun z hz => by
    rw [hBar.mem_positive, hΦ_core z hz]; exact one_pos
  -- Linear projection `P : 𝔼 →L[ℝ] ℂ` satisfying `P ∘ Φ = id`
  let P : 𝔼 →L[ℝ] ℂ :=
    (R_d⁻¹ : ℝ) • ((spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap)
  have hP_Phi : ∀ z : ℂ, P (Φ z) = z := fun z => by
    have hcart : surfaceCartesianEquiv (Φ z) = euclideanGraph g (R_d • z) :=
      surfaceCartesian_toEuclidean _
    change R_d⁻¹ • spatialGraphProjection 0 1 (surfaceCartesianEquiv (Φ z)) = z
    rw [hcart]
    have hproj : spatialGraphProjection 0 1 (euclideanGraph g (R_d • z)) = R_d • z := by
      apply Complex.ext
      · simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      · simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    rw [hproj, inv_smul_smul₀ hRd.ne']
  have hΦ_inj : InjOn Φ (sphere (0 : ℂ) 1) := fun z₁ _ z₂ _ hEq => by
    have := congrArg P hEq; rwa [hP_Phi, hP_Phi] at this
  have hΦ_imm : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ Φ w (w * I) ≠ 0 := fun w hw hzero => by
    have hP0 : P (fderiv ℝ Φ w (w * I)) = 0 := by rw [hzero, map_zero]
    have hchain : P (fderiv ℝ Φ w (w * I)) = fderiv ℝ (P ∘ Φ) w (w * I) := by
      rw [(P.hasFDerivAt.comp w (hΦ_sm.differentiable (by simp) w).hasFDerivAt).fderiv]; rfl
    have hcomp : P ∘ Φ = id := funext hP_Phi
    rw [hchain, hcomp, fderiv_id, ContinuousLinearMap.id_apply] at hP0
    have hw_ne : w ≠ 0 := by
      intro hw0; rw [mem_sphere_zero_iff_norm, hw0, norm_zero] at hw; norm_num at hw
    exact mul_ne_zero hw_ne I_ne_zero hP0
  -- Step 5: Solve F6 Plateau problem
  obtain ⟨v_disk, V_disk, hV_ext, hV_val, hLoop⟩ :=
    tube_disk_trace_loop hΦ_sm hΦ_pos hΦ_inj hΦ_imm
  have honCore : ∀ θ : loopCircle,
      tubeBarrier Ω (range X) (0 : 𝔼) R_Ω ℓ (diskTrace v_disk θ : 𝔼) = 1 := fun θ => by
    have hmem : (diskBoundary θ : ℂ) ∈ closedBall (0 : ℂ) 1 := (diskBoundary θ).2
    have hval : (diskTrace v_disk θ : 𝔼) = Φ (diskBoundary θ : ℂ) := hV_val (diskBoundary θ)
    rw [hval]; exact hΦ_core _ hmem
  obtain ⟨q, Q, hq, hQ, hCore, hHarm, hInΩ⟩ :=
    hBar.stable_disk (diskTrace v_disk) hLoop honCore hV_ext rfl
  -- Step 6: Radó univalence & full horizontal rank
  have hCircle : ∀ θ : loopCircle,
      P (diskTrace v_disk θ : 𝔼) = (AddCircle.toCircle θ : ℂ) := fun θ => by
    have hval : (diskTrace v_disk θ : 𝔼) = Φ (diskBoundary θ : ℂ) := hV_val (diskBoundary θ)
    rw [hval, hP_Phi]; rfl
  obtain ⟨e, he_val, hRankQ, _⟩ := tube_morrey_circle_graph hq hQ hHarm P hCircle
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_sign, hψ₀_bd⟩ := tube_morrey_trace_real_phase hq hQ
  let VQ : ℂ → 𝔼 := fun z => (Q z : 𝔼)
  let FQ : ℂ → ℂ := P ∘ VQ
  let ψ_lift : ℝ → ℝ := fun θ => 2 * Real.pi * ψ₀ (θ / (2 * Real.pi))
  have hcontVQ : ContinuousOn VQ (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, N_ext, _, hN_sub, hN_sm⟩ := hQ
    exact (continuous_subtype_val.comp_continuousOn hN_sm.continuousOn).mono hN_sub
  have hcontFQ : ContinuousOn FQ (closedBall (0 : ℂ) 1) := P.continuous.comp_continuousOn hcontVQ
  have hharmFQ : HarmonicOnNhd FQ (ball (0 : ℂ) 1) := fun z hz => (hHarm z hz).comp_CLM P
  have hcont_ψlift : Continuous ψ_lift :=
    continuous_const.mul (hψ₀_cont.comp (continuous_id.div_const _))
  have hbd_FQ : ∀ θ, FQ (circleMap 0 1 θ) = circleMap 0 1 (ψ_lift θ) := fun θ => by
    have hscale : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    have hval := hψ₀_bd (θ / (2 * Real.pi))
    rw [hscale] at hval
    change P (Q (circleMap 0 1 θ) : 𝔼) = circleMap 0 1 (2 * Real.pi * ψ₀ (θ / (2 * Real.pi)))
    rw [hval, hCircle]
    exact (circle_map_add_circle_parameter (ψ₀ (θ / (2 * Real.pi)))).symm
  have horient_ψlift :
      (Monotone ψ_lift ∧ ∀ θ, ψ_lift (θ + 2 * Real.pi) = ψ_lift θ + 2 * Real.pi) ∨
      (Antitone ψ_lift ∧ ∀ θ, ψ_lift (θ + 2 * Real.pi) = ψ_lift θ - 2 * Real.pi) := by
    have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hsh (θ : ℝ) : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by field_simp
    rcases hψ₀_sign with ⟨hm, hp⟩ | ⟨ha, hp⟩
    · left
      refine ⟨fun a b hab => mul_le_mul_of_nonneg_left
        (hm (div_le_div_of_nonneg_right hab hpos.le)) hpos.le, fun θ => ?_⟩
      change 2 * Real.pi * ψ₀ ((θ + 2 * Real.pi) / (2 * Real.pi)) =
        2 * Real.pi * ψ₀ (θ / (2 * Real.pi)) + 2 * Real.pi
      rw [hsh, hp]; ring
    · right
      refine ⟨fun a b hab => mul_le_mul_of_nonneg_left
        (ha (div_le_div_of_nonneg_right hab hpos.le)) hpos.le, fun θ => ?_⟩
      change 2 * Real.pi * ψ₀ ((θ + 2 * Real.pi) / (2 * Real.pi)) =
        2 * Real.pi * ψ₀ (θ / (2 * Real.pi)) - 2 * Real.pi
      rw [hsh, hp]; ring
  have hRankFQ : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ FQ z) := fun z hz =>
    harmonic_monotone_circle_full_rank hcontFQ hharmFQ hcont_ψlift horient_ψlift hbd_FQ hz
  -- Step 7: Smooth minimal graph `v_Q` on `ball 0 R_d` via `canonical_domain_regular_stable_immersion` + `section_height_minimal_graph`
  let N_open : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  have hRegQ_cart : ∀ z ∈ N_open,
      Injective (fderiv ℝ (surfaceCartesianEquiv ∘ VQ) z) := fun z hz => by
    have hd : DifferentiableAt ℝ VQ z := (hHarm z hz).1.differentiableAt (by norm_num)
    have hch : fderiv ℝ (surfaceCartesianEquiv ∘ VQ) z =
        surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ VQ z) :=
      (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [hch, ContinuousLinearMap.coe_comp]
    exact surfaceCartesianEquiv.injective.comp (hRankQ z hz)
  have hStab := canonical_domain_regular_stable_immersion hBar.smooth hBar.positive hBar.mem_positive
    hBar.flat hq hQ hCore hHarm N_open Subset.rfl hRegQ_cart
  let Y_Q : N_open → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : 𝔼)
  have hRegYQ : ∀ p : N_open, RegularImmersionChart Y_Q (chartAt ℂ p) := hStab.2.2.1
  have hMinYQ : ∀ p : N_open,
      coordinateMeanCurvature (Y_Q ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0 := hStab.2.2.2.1
  have hscale_ball : ∀ w ∈ ball (0 : ℂ) R_d, R_d⁻¹ • w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRd.le), inv_mul_lt_iff₀ hRd]
    linarith only [hw]
  let ψ_N : ℂ → N_open := fun w =>
    if h : w ∈ ball (0 : ℂ) R_d then e.symm ⟨R_d⁻¹ • w, hscale_ball w h⟩
    else ⟨0, mem_ball_self zero_lt_one⟩
  have hψN_cont : ∀ w ∈ ball (0 : ℂ) R_d, ContinuousAt ψ_N w := by
    have hcont_on : ContinuousOn ψ_N (ball (0 : ℂ) R_d) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (ball (0 : ℂ) R_d).domRestrict ψ_N =
          fun w : ball (0 : ℂ) R_d => e.symm ⟨R_d⁻¹ • w.1, hscale_ball w.1 w.2⟩ := by
        funext w; dsimp [Set.domRestrict, ψ_N]; simp only [w.2, ↓reduceDIte]
      rw [heq]
      refine e.symm.continuous.comp ?_
      exact Continuous.subtype_mk (continuous_subtype_val.const_smul R_d⁻¹) _
    exact fun w hw => hcont_on.continuousAt (isOpen_ball.mem_nhds hw)
  have hψ_val_sm : ∀ w₀ ∈ ball (0 : ℂ) R_d, ContDiffAt ℝ ∞ (fun w => (ψ_N w : ℂ)) w₀ := by
    intro w₀ hw₀
    let z₀ : N_open := ψ_N w₀
    have hz₀_in : (z₀ : ℂ) ∈ ball (0 : ℂ) 1 := z₀.2
    let G : ℂ → ℂ := fun z => R_d • FQ z
    have hFQ_re : ContDiffAt ℝ ∞ (Complex.reCLM ∘ FQ) z₀.1 :=
      (_root_.HarmonicAt.analyticAt ((hharmFQ z₀.1 hz₀_in).comp_CLM Complex.reCLM)).contDiffAt
    have hFQ_im : ContDiffAt ℝ ∞ (Complex.imCLM ∘ FQ) z₀.1 :=
      (_root_.HarmonicAt.analyticAt ((hharmFQ z₀.1 hz₀_in).comp_CLM Complex.imCLM)).contDiffAt
    have hFQ_sm : ContDiffAt ℝ ∞ FQ z₀.1 := by
      have hpair : ContDiffAt ℝ ∞
          (fun z => Complex.equivRealProdCLM.symm ((Complex.reCLM ∘ FQ) z, (Complex.imCLM ∘ FQ) z)) z₀.1 :=
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z₀.1 (hFQ_re.prodMk hFQ_im)
      have hfun : (fun z => Complex.equivRealProdCLM.symm
          ((Complex.reCLM ∘ FQ) z, (Complex.imCLM ∘ FQ) z)) = FQ := by
        funext z; apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
      rwa [hfun] at hpair
    have hG_sm : ContDiffAt ℝ ∞ G z₀.1 := hFQ_sm.const_smul R_d
    have hFQ_diff : DifferentiableAt ℝ FQ z₀.1 := hFQ_sm.differentiableAt (by simp)
    have hGD : fderiv ℝ G z₀.1 = R_d • fderiv ℝ FQ z₀.1 :=
      (hFQ_diff.hasFDerivAt.const_smul R_d).fderiv
    have hG_inj : Injective (fderiv ℝ G z₀.1) := by
      rw [hGD]
      intro a b hab
      exact hRankFQ z₀.1 hz₀_in (smul_right_injective ℂ hRd.ne' hab)
    let L_eq : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ G z₀.1).toLinearMap
        ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩).toContinuousLinearEquiv
    have hGL : HasFDerivAt G (L_eq : ℂ →L[ℝ] ℂ) z₀.1 := (hG_sm.differentiableAt (by simp)).hasFDerivAt
    let loc := hG_sm.toOpenPartialHomeomorph G hGL (by simp)
    have hz₀_src : z₀.1 ∈ loc.source := hG_sm.mem_toOpenPartialHomeomorph_source hGL (by simp)
    have hGz₀ : G z₀.1 = w₀ := by
      have h1 : (e z₀ : ℂ) = R_d⁻¹ • w₀ := by
        dsimp [z₀, ψ_N]; simp only [hw₀, ↓reduceDIte, Homeomorph.apply_symm_apply]
      change R_d • P (Q z₀ : 𝔼) = w₀
      rw [← he_val z₀, h1, smul_inv_smul₀ hRd.ne']
    have hloc_sm : ContDiffAt ℝ ∞ loc.symm w₀ := by
      rw [← hGz₀]
      exact hG_sm.to_localInverse hGL (by simp)
    refine hloc_sm.congr_of_eventuallyEq ?_
    have hψ_tend : Tendsto (fun w => (ψ_N w : ℂ)) (𝓝 w₀) (𝓝 z₀.1) :=
      continuous_subtype_val.continuousAt.comp (hψN_cont w₀ hw₀)
    filter_upwards [isOpen_ball.mem_nhds hw₀, hψ_tend.eventually (loc.open_source.mem_nhds hz₀_src)] with w hw hsrc
    have hGw : G (ψ_N w : ℂ) = w := by
      have h1 : (e (ψ_N w) : ℂ) = R_d⁻¹ • w := by
        dsimp [ψ_N]; simp only [hw, ↓reduceDIte, Homeomorph.apply_symm_apply]
      change R_d • P (Q (ψ_N w) : 𝔼) = w
      rw [← he_val (ψ_N w), h1, smul_inv_smul₀ hRd.ne']
    have hleft := loc.left_inv hsrc
    change loc.symm (G (ψ_N w : ℂ)) = (ψ_N w : ℂ) at hleft
    rw [hGw] at hleft
    exact hleft.symm
  have hYψ_sm : ∀ w₀ ∈ ball (0 : ℂ) R_d, ContDiffAt ℝ ∞ (fun w => Y_Q (ψ_N w)) w₀ := by
    intro w₀ hw₀
    have hVQ_an : AnalyticAt ℝ (surfaceCartesianEquiv ∘ VQ) (ψ_N w₀ : ℂ) := by
      have hH := (hHarm _ (ψ_N w₀).2).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
      exact analyticAt_pi_iff.mpr fun j =>
        _root_.HarmonicAt.analyticAt (hH.comp_CLM (ContinuousLinearMap.proj j))
    change ContDiffAt ℝ ∞ ((surfaceCartesianEquiv ∘ VQ) ∘ fun w => (ψ_N w : ℂ)) w₀
    exact hVQ_an.contDiffAt.comp w₀ (hψ_val_sm w₀ hw₀)
  have hYψ_proj : ∀ w ∈ ball (0 : ℂ) R_d, spatialGraphProjection 0 1 (Y_Q (ψ_N w)) = w := by
    intro w hw
    have h1 : (e (ψ_N w) : ℂ) = R_d⁻¹ • w := by
      dsimp [ψ_N]; simp only [hw, ↓reduceDIte, Homeomorph.apply_symm_apply]
    have h2 : P (Q (ψ_N w) : 𝔼) = R_d⁻¹ • w := (he_val (ψ_N w)).symm.trans h1
    change R_d⁻¹ • spatialGraphProjection 0 1 (Y_Q (ψ_N w)) = R_d⁻¹ • w at h2
    exact smul_right_injective ℂ (inv_ne_zero hRd.ne') h2
  have hGraph_raw := section_height_minimal_graph hRegYQ hMinYQ isOpen_ball hψN_cont hYψ_sm hYψ_proj
  -- Define `v_Q` extending continuously to `S₂ + δ` on `sphere 0 R_d`
  let v_Q : ℂ → ℝ := fun w => if w ∈ ball (0 : ℂ) R_d then Y_Q (ψ_N w) 2 else S₂ w + δ
  have hvQ_eq_ball : ∀ w ∈ ball (0 : ℂ) R_d, v_Q w = Y_Q (ψ_N w) 2 := fun w hw => by
    simp only [v_Q, hw, ↓reduceIte]
  have hvQ_sm_min : ∀ w ∈ ball (0 : ℂ) R_d, ContDiffAt ℝ ∞ v_Q w ∧ MinimalGraphEquation v_Q w := by
    intro w hw
    have hev : v_Q =ᶠ[𝓝 w] fun z => Y_Q (ψ_N z) 2 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz; exact hvQ_eq_ball z hz
    have hraw := hGraph_raw w hw
    refine ⟨hraw.2.1.congr_of_eventuallyEq hev, ?_⟩
    have hgs : ∀ d : ℂ, graphSlope v_Q d =ᶠ[𝓝 w] graphSlope (fun z => Y_Q (ψ_N z) 2) d := fun d => by
      filter_upwards [hev.eventuallyEq_nhds] with z hz
      simp only [graphSlope, hz.fderiv_eq]
    unfold MinimalGraphEquation
    dsimp only
    rw [(hgs 1).self_of_nhds, (hgs I).self_of_nhds, (hgs 1).fderiv_eq, (hgs I).fderiv_eq]
    exact hraw.2.2
  have hvQ_bd : ∀ w ∈ sphere (0 : ℂ) R_d, v_Q w = S₂ w + δ := fun w hw => by
    have hnot : w ∉ ball (0 : ℂ) R_d := by
      rw [mem_sphere_zero_iff_norm] at hw; rw [mem_ball_zero_iff]; linarith only [hw]
    simp only [v_Q, hnot, ↓reduceIte]
  -- Step 8: `ContinuousOn v_Q (closedBall 0 R_d)` via sequential compactness on `closedBall 0 1`
  have hvQ_cont : ContinuousOn v_Q (closedBall (0 : ℂ) R_d) := by
    intro w₀ hw₀
    by_cases hw₀_in : w₀ ∈ ball (0 : ℂ) R_d
    · exact (hvQ_sm_min w₀ hw₀_in).1.continuousAt.continuousWithinAt
    · have hw₀_sph : w₀ ∈ sphere (0 : ℂ) R_d := by
        rw [mem_closedBall_zero_iff] at hw₀
        rw [mem_ball_zero_iff, not_lt] at hw₀_in
        rw [mem_sphere_zero_iff_norm]; linarith only [hw₀, hw₀_in]
      rw [ContinuousWithinAt, hvQ_bd w₀ hw₀_sph]
      refine tendsto_iff_seq_tendsto.mpr fun u hu_tend => ?_
      have hu_nhds : Tendsto u atTop (𝓝 w₀) := tendsto_nhds_of_tendsto_nhdsWithin hu_tend
      refine tendsto_of_subseq_tendsto fun ns hns_tend => ?_
      by_cases hinf : ∃ᶠ k in atTop, u (ns k) ∉ ball (0 : ℂ) R_d
      · obtain ⟨ms, hms_strict, hms_not⟩ := Filter.extraction_of_frequently_atTop hinf
        refine ⟨ms, ?_⟩
        have hcomp_tend : Tendsto (fun j => u (ns (ms j))) atTop (𝓝 w₀) :=
          hu_nhds.comp (hns_tend.comp hms_strict.tendsto_atTop)
        have hS₂_cont : ContinuousAt (fun w => S₂ w + δ) w₀ :=
          ((hS₂_sm.contDiffAt (isOpen_ball.mem_nhds (hsub_open hw₀))).add contDiffAt_const).continuousAt
        have hEq : (fun j => v_Q (u (ns (ms j)))) = fun j => S₂ (u (ns (ms j))) + δ := by
          funext j; simp only [v_Q, hms_not j, ↓reduceIte]
        change Tendsto (fun j => v_Q (u (ns (ms j)))) atTop (𝓝 (S₂ w₀ + δ))
        rw [hEq]
        exact hS₂_cont.tendsto.comp hcomp_tend
      · rw [Filter.not_frequently] at hinf
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hinf
        let z_seq : ℕ → ℂ := fun j => (ψ_N (u (ns (j + K₀))) : ℂ)
        have hz_mem : ∀ j, z_seq j ∈ closedBall (0 : ℂ) 1 := fun j =>
          ball_subset_closedBall (ψ_N (u (ns (j + K₀)))).2
        obtain ⟨z_lim, hz_lim_cb, φ, hφ_strict, hz_tend⟩ :=
          (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_mem
        let ms : ℕ → ℕ := fun j => φ j + K₀
        have hms_strict : StrictMono ms := fun a b hab => Nat.add_lt_add_right (hφ_strict hab) K₀
        refine ⟨ms, ?_⟩
        have hu_sub_tend : Tendsto (fun j => u (ns (ms j))) atTop (𝓝 w₀) :=
          hu_nhds.comp (hns_tend.comp hms_strict.tendsto_atTop)
        have hVQ_tend : Tendsto (fun j => VQ (z_seq (φ j))) atTop (𝓝 (VQ z_lim)) :=
          (hcontVQ z_lim hz_lim_cb).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
              (Eventually.of_forall fun j => hz_mem (φ j)))
        have hFQ_tend : Tendsto (fun j => FQ (z_seq (φ j))) atTop (𝓝 (FQ z_lim)) :=
          P.continuous.continuousAt.tendsto.comp hVQ_tend
        have hFQ_eq : ∀ j, FQ (z_seq (φ j)) = R_d⁻¹ • u (ns (ms j)) := fun j => by
          have hin : u (ns (ms j)) ∈ ball (0 : ℂ) R_d := by
            have := hK₀ (φ j + K₀) (Nat.le_add_left K₀ (φ j))
            exact not_not.mp this
          have h1 : (e (ψ_N (u (ns (ms j)))) : ℂ) = R_d⁻¹ • u (ns (ms j)) := by
            dsimp [ψ_N]; simp only [hin, ↓reduceDIte, Homeomorph.apply_symm_apply]
          exact (he_val (ψ_N (u (ns (ms j))))).symm.trans h1
        have hFQ_lim : FQ z_lim = R_d⁻¹ • w₀ := by
          have h1 : Tendsto (fun j => FQ (z_seq (φ j))) atTop (𝓝 (R_d⁻¹ • w₀)) := by
            simp_rw [hFQ_eq]
            exact (continuous_id.const_smul R_d⁻¹).continuousAt.tendsto.comp hu_sub_tend
          exact tendsto_nhds_unique hFQ_tend h1
        have hFQ_norm : ‖FQ z_lim‖ = 1 := by
          rw [hFQ_lim, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRd.le),
            mem_sphere_zero_iff_norm.mp hw₀_sph, inv_mul_cancel₀ hRd.ne']
        have hz_lim_sph : z_lim ∈ sphere (0 : ℂ) 1 := by
          have hnot_in : z_lim ∉ ball (0 : ℂ) 1 := fun hin => by
            have hlt : ‖FQ z_lim‖ < 1 := by
              have h1 := (e ⟨z_lim, hin⟩).2
              rw [mem_ball_zero_iff, he_val ⟨z_lim, hin⟩] at h1
              exact h1
            linarith only [hFQ_norm, hlt]
          rw [mem_closedBall_zero_iff] at hz_lim_cb
          rw [mem_ball_zero_iff, not_lt] at hnot_in
          rw [mem_sphere_zero_iff_norm]; linarith only [hz_lim_cb, hnot_in]
        have hz_range : z_lim ∈ range (circleMap (0 : ℂ) 1) := by
          simpa only [range_circleMap, abs_one] using hz_lim_sph
        obtain ⟨θ, hθ⟩ := hz_range
        have hVQ_lim : VQ z_lim = Φ (R_d⁻¹ • w₀) := by
          have hscale : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
          have htrace := hψ₀_bd (θ / (2 * Real.pi))
          rw [hscale, hθ] at htrace
          let ζ_bd : ℂ := (diskBoundary (ψ₀ (θ / (2 * Real.pi)) : loopCircle) : ℂ)
          have hVQ_phi : VQ z_lim = Φ ζ_bd := by
            change (Q z_lim : 𝔼) = Φ ζ_bd
            rw [htrace]
            exact hV_val (diskBoundary (ψ₀ (θ / (2 * Real.pi)) : loopCircle))
          have hζ_eq : ζ_bd = R_d⁻¹ • w₀ := by
            calc ζ_bd = P (Φ ζ_bd) := (hP_Phi ζ_bd).symm
              _ = P (VQ z_lim) := by rw [← hVQ_phi]
              _ = R_d⁻¹ • w₀ := hFQ_lim
          rw [hVQ_phi, hζ_eq]
        have hcoord_tend : Tendsto (fun j => (surfaceCartesianEquiv (VQ (z_seq (φ j)))) 2)
            atTop (𝓝 ((surfaceCartesianEquiv (VQ z_lim)) 2)) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).continuous.comp
            surfaceCartesianEquiv.continuous).continuousAt.tendsto.comp hVQ_tend
        have hlim_val : (surfaceCartesianEquiv (VQ z_lim)) 2 = S₂ w₀ + δ := by
          rw [hVQ_lim]
          have hcart : surfaceCartesianEquiv (Φ (R_d⁻¹ • w₀)) = euclideanGraph g w₀ := by
            change surfaceCartesianEquiv (coordinateToEuclidean (euclideanGraph g (R_d • (R_d⁻¹ • w₀)))) =
              euclideanGraph g w₀
            rw [smul_inv_smul₀ hRd.ne']
            exact surfaceCartesian_toEuclidean _
          rw [hcart]; exact hg_eq_closed w₀ hw₀
        have hvQ_sub_eq : ∀ j, v_Q (u (ns (ms j))) = (surfaceCartesianEquiv (VQ (z_seq (φ j)))) 2 :=
          fun j => by
            have hin : u (ns (ms j)) ∈ ball (0 : ℂ) R_d :=
              not_not.mp (hK₀ (φ j + K₀) (Nat.le_add_left K₀ (φ j)))
            exact hvQ_eq_ball _ hin
        change Tendsto (fun j => v_Q (u (ns (ms j)))) atTop (𝓝 (S₂ w₀ + δ))
        simp_rw [hvQ_sub_eq]
        rwa [hlim_val] at hcoord_tend
  -- Step 9: Two applications of `minimal_graph_strict_comparison_ball` (zero gradient bound!)
  have hvQ_gt_S₂ : ∀ w ∈ ball (0 : ℂ) R_d, S₂ w < v_Q w :=
    minimal_graph_strict_comparison_ball hRd
      (hS₂_sm.continuousOn.mono hsub_open) hvQ_cont
      (fun w hw => (hS₂_sm.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hRlt.le hw))).of_le (by simp))
      (fun w hw => (hvQ_sm_min w hw).1.of_le (by simp))
      (fun w hw => hS₂_min w (ball_subset_ball hRlt.le hw))
      (fun w hw => (hvQ_sm_min w hw).2)
      (fun w hw => by rw [hvQ_bd w hw]; linarith only [hδ_pos])
  have hvQ_lt_S₁ : ∀ w ∈ ball (0 : ℂ) R_d, v_Q w < S₁ w :=
    minimal_graph_strict_comparison_ball hRd
      hvQ_cont (hS₁_sm.continuousOn.mono hsub_open)
      (fun w hw => (hvQ_sm_min w hw).1.of_le (by simp))
      (fun w hw => (hS₁_sm.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hRlt.le hw))).of_le (by simp))
      (fun w hw => (hvQ_sm_min w hw).2)
      (fun w hw => hS₁_min w (ball_subset_ball hRlt.le hw))
      (fun w hw => by rw [hvQ_bd w hw]; exact hδ_lt_gap w (sphere_subset_closedBall hw))
  -- Step 10: `v_Q` avoids all of `Y '' M` on `ball 0 R_d`
  have hvQ_avoid : ∀ w ∈ ball (0 : ℂ) R_d, ∀ m : M, Y m ≠ euclideanGraph v_Q w := by
    intro w hw m hm
    have hgr : Y_Q (ψ_N w) = euclideanGraph v_Q w := by
      have h1 := (hGraph_raw w hw).1
      rw [h1]; ext i; fin_cases i <;> simp [euclideanGraph, hvQ_eq_ball w hw]
    have hmemΩ : (Q (ψ_N w) : 𝔼) ∈ Ω := (hInΩ (ψ_N w : ℂ) (ball_subset_closedBall (ψ_N w).2)).1
    have hQeq : (Q (ψ_N w) : 𝔼) = X m := by
      have h1 : coordinateToEuclidean (Y_Q (ψ_N w)) = (Q (ψ_N w) : 𝔼) :=
        surfaceEuclidean_toCartesian _
      rw [← h1, hgr, ← hm]; rfl
    exact hmemΩ.2 ⟨m, hQeq.symm⟩
  exact ⟨v_Q, hvQ_cont, hvQ_sm_min, fun w hw => ⟨hvQ_gt_S₂ w hw, hvQ_lt_S₁ w hw⟩, hvQ_avoid⟩

/-! ## 4. General-center Radó separating minimal graph -/

/-- **Radó separating minimal graph on an arbitrary disk `closedBall w_c R_d`:**
given a closed embedded regular minimal surface `(M, Y)` and two smooth minimal graphs `S₂ < S₁`
on `ball w_c R_open` (`R_d < R_open`) where `S₂` lies on `range Y`, produces a smooth minimal graph
`v_Q` on `ball w_c R_d` (continuous on `closedBall w_c R_d`) satisfying `S₂ < v_Q < S₁` on
`ball w_c R_d` and avoiding all of `Y '' M` on `ball w_c R_d`. -/
theorem cm1_prop_I016_rado_separating_graph
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (w_c : ℂ) {R_d R_open : ℝ} (hRd : 0 < R_d) (hRlt : R_d < R_open)
    {S₂ S₁ : ℂ → ℝ}
    (hS₂_sm : ContDiffOn ℝ ∞ S₂ (ball w_c R_open))
    (hS₁_sm : ContDiffOn ℝ ∞ S₁ (ball w_c R_open))
    (hS₂_min : ∀ w ∈ ball w_c R_open, MinimalGraphEquation S₂ w)
    (hS₁_min : ∀ w ∈ ball w_c R_open, MinimalGraphEquation S₁ w)
    (hS_lt : ∀ w ∈ closedBall w_c R_d, S₂ w < S₁ w)
    (hS₂_on : ∀ w ∈ ball w_c R_open, ∃ m : M, Y m = euclideanGraph S₂ w) :
    ∃ v_Q : ℂ → ℝ,
      ContinuousOn v_Q (closedBall w_c R_d) ∧
      (∀ w ∈ ball w_c R_d, ContDiffAt ℝ ∞ v_Q w ∧ MinimalGraphEquation v_Q w) ∧
      (∀ w ∈ ball w_c R_d, S₂ w < v_Q w ∧ v_Q w < S₁ w) ∧
      (∀ w ∈ ball w_c R_d, ∀ m : M, Y m ≠ euclideanGraph v_Q w) := by
  let c : Fin 3 → ℝ := ![w_c.re, w_c.im, 0]
  let Y_sh : M → Fin 3 → ℝ := fun m => Y m - c
  have hYsh_dil : Y_sh = fun m => (1 : ℝ) • (Y m - c) := by funext m; simp [Y_sh]
  have hYsh_emb : IsClosedEmbedding Y_sh := (Homeomorph.subRight c).isClosedEmbedding.comp embedded
  have hYsh_reg : ∀ q, RegularImmersionChart Y_sh (chartAt ℂ q) := fun q => by
    rw [hYsh_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one c
  have hYsh_min : ∀ q, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 :=
    fun q => by
      have hcomp : Y_sh ∘ (chartAt ℂ q).symm =
          fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - c) := by funext w; simp [Y_sh]
      rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero c (minimal q)
  let S₂' : ℂ → ℝ := fun w => S₂ (w + w_c)
  let S₁' : ℂ → ℝ := fun w => S₁ (w + w_c)
  have hadd_maps : MapsTo (fun w : ℂ => w + w_c) (ball (0 : ℂ) R_open) (ball w_c R_open) :=
    fun w hw => by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.mp hw
  have hS₂'_sm : ContDiffOn ℝ ∞ S₂' (ball (0 : ℂ) R_open) :=
    hS₂_sm.comp (contDiff_id.add contDiff_const).contDiffOn hadd_maps
  have hS₁'_sm : ContDiffOn ℝ ∞ S₁' (ball (0 : ℂ) R_open) :=
    hS₁_sm.comp (contDiff_id.add contDiff_const).contDiffOn hadd_maps
  have hS₂'_min : ∀ w ∈ ball (0 : ℂ) R_open, MinimalGraphEquation S₂' w := fun w hw =>
    cm1_rado_minimalGraphEquation_translate (hS₂_min (w + w_c) (hadd_maps hw))
  have hS₁'_min : ∀ w ∈ ball (0 : ℂ) R_open, MinimalGraphEquation S₁' w := fun w hw =>
    cm1_rado_minimalGraphEquation_translate (hS₁_min (w + w_c) (hadd_maps hw))
  have hS'_lt : ∀ w ∈ closedBall (0 : ℂ) R_d, S₂' w < S₁' w := fun w hw =>
    hS_lt (w + w_c) (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact mem_closedBall_zero_iff.mp hw)
  have hS₂'_on : ∀ w ∈ ball (0 : ℂ) R_open, ∃ m : M, Y_sh m = euclideanGraph S₂' w := fun w hw => by
    obtain ⟨m, hm⟩ := hS₂_on (w + w_c) (hadd_maps hw)
    refine ⟨m, ?_⟩
    dsimp [Y_sh]; rw [hm]
    ext i; fin_cases i <;> simp [euclideanGraph, c, S₂']
  obtain ⟨v₀, hv₀_cont, hv₀_sm, hv₀_btw, hv₀_avoid⟩ :=
    cm1_prop_I016_rado_separating_graph_zero hYsh_emb hYsh_reg hYsh_min hRd hRlt
      hS₂'_sm hS₁'_sm hS₂'_min hS₁'_min hS'_lt hS₂'_on
  let v_Q : ℂ → ℝ := fun w => v₀ (w - w_c)
  have hsub_cb : MapsTo (fun w : ℂ => w - w_c) (closedBall w_c R_d) (closedBall (0 : ℂ) R_d) :=
    fun w hw => by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact mem_closedBall.mp hw
  have hsub_b : ∀ w ∈ ball w_c R_d, w - w_c ∈ ball (0 : ℂ) R_d := fun w hw => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.mp hw
  refine ⟨v_Q, hv₀_cont.comp (continuous_id.sub continuous_const).continuousOn hsub_cb,
    fun w hw => ?_, fun w hw => ?_, fun w hw m hm => ?_⟩
  · have h1 := hv₀_sm (w - w_c) (hsub_b w hw)
    refine ⟨h1.1.comp w (contDiffAt_id.sub contDiffAt_const), ?_⟩
    have hmin_eq : v_Q = fun z => v₀ (z + (-w_c)) := by funext z; simp [v_Q, sub_eq_add_neg]
    rw [hmin_eq]
    exact cm1_rado_minimalGraphEquation_translate (by simpa [sub_eq_add_neg] using h1.2)
  · have h1 := hv₀_btw (w - w_c) (hsub_b w hw)
    simpa [S₂', S₁', v_Q] using h1
  · apply hv₀_avoid (w - w_c) (hsub_b w hw) m
    dsimp [Y_sh]; rw [hm]
    ext i; fin_cases i <;> simp [euclideanGraph, c, v_Q]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_prop_I016_rado_separating_graph_zero
#print axioms TwoAxisHelicoid.cm1_prop_I016_rado_separating_graph
