import TwoAxisHelicoid.LocalSheetOrbit
import TwoAxisHelicoid.UniformMinimalTangentGraph

/-!
# Local sheet constructor, part 2: curvature-scale sheets of a disk in a ball

`local_minimal_curvature_ball_uniform_tangent_graph` is `minimal_curvature_ball_uniform_tangent_graph`
for an *embedded* (not necessarily closed) minimal surface. Closedness is needed only of the
piece `Y(M) ∩ B̄_{ρ₀}(Y p)` with `8 r < ρ₀` (in the sup norm of `Fin 3 → ℝ`), as for an embedded
minimal disk properly embedded in a ball around `Y p` of radius `> ρ₀`.

Copy-with-modification (requested by the coordinator) of `minimal_normal_radial_lifts`,
`minimal_curvature_ball_projection_section`, `minimal_curvature_ball_smooth_graph` and
`minimal_curvature_ball_uniform_tangent_graph`: the radial lifts come from
`local_operator_radial_lifts` on the closed piece, and all statements are restricted to the
directions `u ∈ B_r`, which are the only ones used.

`local_sheet_of_proper_ball`: sheets at every point `q` whose ball `B̄_{ρ₀}(Y q)` lies in a ball
`B̄_{R₀}(c)` where `Y(M)` is closed; this discharges the `sheet` hypotheses of `FirstHitDisk` and
`UpperBall*`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- **Radial lifts on a properly embedded piece of a minimal surface.** -/
theorem local_minimal_normal_radial_lifts {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {r ρ₀ : ℝ} (rp : 0 < r)
    (proper : IsClosed (range Y ∩ closedBall (Y p) ρ₀)) (reach : 8 * r < ρ₀) :
    let X := coordinateToEuclidean ∘ Y
    ∃ γ : SurfaceEuclideanSpace → ℝ → M,
      (∀ u, γ u 0 = p) ∧
      (∀ u ∈ ball (0 : SurfaceEuclideanSpace) r, ∀ t, t ∈ Ioo (-1 : ℝ) 2 →
        HasDerivAt (X ∘ γ u) (normalPlaneLift (N p) (N (γ u t)) u) t) ∧
      (∀ u ∈ ball (0 : SurfaceEuclideanSpace) r, ∀ t, t ∈ Icc (0 : ℝ) 1 →
        dist (X (γ u t)) (X p) ≤ 4 * ‖u‖ * t) ∧
      ContinuousOn (fun u => γ u 1) (ball 0 r) := by
  intro X
  classical
  obtain ⟨A, smooth, bound, agrees⟩ := local_normal_plane_lift_extension embedded proper
    regular minimal continuous unit perpendicular (unit p)
  have charts (x : Fin 3 → ℝ) (hx : x ∈ range Y ∩ ball (Y p) ρ₀) :
      ∃ (Z : ℂ → Fin 3 → ℝ) (z : ℂ), Z z = x ∧ ContDiffAt ℝ 2 Z z ∧
        Function.Injective (fderiv ℝ Z z) ∧ ∀ᶠ w in 𝓝 z, Z w ∈ range Y ∧
          ∀ u : SurfaceEuclideanSpace, ∃ v : ℂ, fderiv ℝ Z w v = A (Z w) u := by
    obtain ⟨⟨q, rfl⟩, hqball⟩ := hx
    let e := chartAt ℂ q
    have inside : e q ∈ e.target := e.map_source (mem_chart_source ℂ q)
    have contZ : ContinuousAt (Y ∘ e.symm) (e q) := (regular q _ inside).1.continuousAt
    have value : (Y ∘ e.symm) (e q) = Y q := congrArg Y (e.left_inv (mem_chart_source ℂ q))
    have nearBall : ∀ᶠ w in 𝓝 (e q), (Y ∘ e.symm) w ∈ ball (Y p) ρ₀ := by
      apply contZ.eventually_mem
      rw [value]
      exact isOpen_ball.mem_nhds hqball
    refine ⟨Y ∘ e.symm, e q, value, (regular q _ inside).1.of_le (by norm_num),
      (regular q _ inside).2, ?_⟩
    filter_upwards [e.open_target.mem_nhds inside, nearBall] with w hw hwball
    refine ⟨mem_range_self _, ?_⟩
    intro u
    obtain ⟨v, tangent⟩ := normal_plane_lift_tangent_in_chart regular continuous unit
      perpendicular (N p) u (regular q) (e.map_target hw)
    refine ⟨v, ?_⟩
    rw [e.right_inv hw] at tangent
    have hA := agrees (e.symm w) (ball_subset_closedBall hwball)
    simpa only [Function.comp_apply, hA, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using tangent
  have Cp : 0 ≤ 4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖ := by positivity
  have reach' : 2 * (4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖) * r < ρ₀ := by
    have h2 := mul_le_mul_of_nonneg_right surfaceCartesian_opNorm_le_one rp.le
    calc 2 * (4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖) * r
        = 8 * (‖surfaceCartesianEquiv.toContinuousLinearMap‖ * r) := by ring
      _ ≤ 8 * (1 * r) := by linarith
      _ < ρ₀ := by linarith
  obtain ⟨η, start, orbit, _, endpoint⟩ := local_operator_radial_lifts proper smooth Cp bound
    charts (mem_range_self p) rp reach'
  let inverse := Function.extend Y id (fun _ => p)
  have inv (q : M) : inverse (Y q) = q := embedded.injective.extend_apply _ _ q
  let γ := fun u t => inverse (η u t)
  have back (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r) (t : ℝ)
      (ht : t ∈ Ioo (-1 : ℝ) 2) : Y (γ u t) = η u t := by
    obtain ⟨q, value⟩ := (orbit u hu t ht).1
    change Y (inverse (η u t)) = η u t
    rw [← value, inv]
  have at0 (u : SurfaceEuclideanSpace) : γ u 0 = p := by
    simp only [γ, start, inv]
  have derivative (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      HasDerivAt (X ∘ γ u) (normalPlaneLift (N p) (N (γ u t)) u) t := by
    have raw := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t (orbit u hu t ht).2.2
    have hball : Y (γ u t) ∈ closedBall (Y p) ρ₀ := by
      rw [back u hu t ht]
      exact ball_subset_closedBall (mem_ball.mpr (orbit u hu t ht).2.1)
    have velocity : coordinateToEuclidean (A (η u t) u) =
        normalPlaneLift (N p) (N (γ u t)) u := by
      rw [← back u hu t ht, agrees (γ u t) hball, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, surfaceEuclidean_toCartesian]
    rw [velocity] at raw
    apply raw.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg coordinateToEuclidean (back u hu s hs)
  have interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ, at0, derivative, ?_, ?_⟩
  · intro u hu t ht
    have speed (s : ℝ) (_ : s ∈ Ico (0 : ℝ) 1) :
        ‖normalPlaneLift (N p) (N (γ u s)) u‖ ≤ 4 * ‖u‖ :=
      ((normalPlaneLift (N p) (N (γ u s))).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg u))
    simpa only [Function.comp_apply, at0, ← dist_eq_norm, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (derivative u hu s (interval hs)).hasDerivWithinAt) speed t ht
  · apply embedded.isInducing.continuousOn_iff.mpr
    have equality : EqOn (Y ∘ (fun u => γ u 1)) (fun u => η u 1) (ball 0 r) :=
      fun u hu => back u hu 1 (by norm_num)
    exact endpoint.congr equality

/-- **A continuous injective section over a disk of the tangent plane, on a properly embedded
piece.** -/
theorem local_minimal_curvature_ball_projection_section {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r ρ₀ : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R →
      surfaceCurvatureScale Y q ≤ B)
    (proper : IsClosed (range Y ∩ closedBall (Y p) ρ₀)) (reach : 8 * r < ρ₀) :
    let X := coordinateToEuclidean ∘ Y
    ∃ f : SurfaceEuclideanSpace → M, f 0 = p ∧ ContinuousOn f (ball 0 r) ∧
      (∀ u ∈ ball 0 r, dist (X (f u)) (X p) ≤ 4*‖u‖ ∧
        ‖N (f u) - N p‖ ≤ 4*B*‖u‖ ∧
        (⟪u,N p⟫ = 0 → fixedNormalProjection (N p) (X (f u) - X p) = u)) ∧
      InjOn f (ball 0 r ∩ {u | ⟪u,N p⟫ = 0}) := by
  intro X
  obtain ⟨γ, start, derivative, travel, endpoint⟩ := local_minimal_normal_radial_lifts
    embedded regular minimal continuous unit perpendicular p rp proper reach
  let f := fun u => γ u 1
  let P := fixedNormalProjection (N p)
  have interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have speed (u : SurfaceEuclideanSpace) (t : ℝ) :
      ‖normalPlaneLift (N p) (N (γ u t)) u‖ ≤ 4*‖u‖ :=
    ((normalPlaneLift (N p) (N (γ u t))).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg u))
  have normal (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖N (γ u t) - N p‖ ≤ 4*B*‖u‖*t := by
    have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
    have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : surfaceCurvatureScale Y (γ u s) ≤ B := by
      apply curvature
      exact (travel u hu s hs).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left small.le (by norm_num : (0 : ℝ) ≤ 4))
        hs.2 hs.1 (by positivity : 0 ≤ 4*r)).trans (by simpa only [mul_one] using room))
    have changeNormal := minimal_normal_curve_variation embedded regular minimal
      continuous unit perpendicular Bp (fun s hs => derivative u hu s (interval hs))
      bound (fun s _ => speed u s) t ht
    calc
      _ ≤ B * (4*‖u‖) * t := by simpa only [Function.comp_apply, start] using changeNormal
      _ = _ := by ring
  have near (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |⟪N p,N (γ u t)⟫ - 1| ≤ 1/4 := by
    apply unit_normal_close_implies_lift_cutoff (unit p)
    have small : ‖u‖ ≤ r := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu)
    exact (normal u hu t ht).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 4*B))
      ht.2 ht.1 (by positivity : 0 ≤ 4*B*r)).trans (by simpa only [mul_one] using angle))
  have right (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) (tangent : ⟪u,N p⟫ = 0) :
      P (X (f u) - X p) = u := by
    have projected (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (P ∘ X ∘ γ u) u t := by
      have hd := P.hasFDerivAt.comp_hasDerivAt t (derivative u hu t (interval ht))
      have value : P (normalPlaneLift (N p) (N (γ u t)) u) = u := by
        rw [fixedNormalProjection_apply]
        exact normalPlaneLift_projects_to_reference (unit p) tangent (near u hu t ht)
      rw [value] at hd
      exact hd
    let h := fun t : ℝ => P (X (γ u t)) - t • u
    have zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h 0 t := by
      simpa only [h, Function.comp_def, id_eq, one_smul, sub_self] using
        (projected t ht).fun_sub ((hasDerivAt_id t).smul_const u)
    have constant := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (zero t ht).hasDerivWithinAt) (C := 0) (fun _ _ => by simp)
      1 (right_mem_Icc.mpr zero_le_one)
    simp only [h, start, one_smul, zero_smul, sub_zero, zero_mul,
      norm_le_zero_iff, sub_eq_zero] at constant
    rw [map_sub]
    change P (X (γ u 1)) - P (X p) = u
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp constant).trans (add_comm _ _))
  have center : f 0 = p := by
    have zero := travel 0 (mem_ball_self rp) 1 (right_mem_Icc.mpr zero_le_one)
    have same : X (f 0) = X p :=
      dist_le_zero.mp (by simpa only [norm_zero, mul_zero, zero_mul] using zero)
    exact embedded.injective (surfaceCartesianEquiv.symm.injective same)
  refine ⟨f, center, endpoint, ?_, ?_⟩
  · intro u hu
    exact ⟨by simpa only [mul_one] using travel u hu 1 (right_mem_Icc.mpr zero_le_one),
      by simpa only [mul_one] using normal u hu 1 (right_mem_Icc.mpr zero_le_one), right u hu⟩
  · intro u hu v hv equal
    have left := right u hu.1 hu.2
    have right' := right v hv.1 hv.2
    rw [equal] at left
    exact left.symm.trans right'

/-- **A smooth graph over a disk of the tangent plane, on a properly embedded piece.** -/
theorem local_minimal_curvature_ball_smooth_graph {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r ρ₀ : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R →
      surfaceCurvatureScale Y q ≤ B)
    (proper : IsClosed (range Y ∩ closedBall (Y p) ρ₀)) (reach : 8 * r < ρ₀) :
    let X := coordinateToEuclidean ∘ Y
    ∃ f : normalReferencePlane (N p) → M, f 0 = p ∧ ContinuousOn f (ball 0 r) ∧
      InjOn f (ball 0 r) ∧
      ∀ u ∈ ball 0 r,
        ContDiffAt ℝ ∞ (X ∘ f) u ∧
        dist (X (f u)) (X p) ≤ 4*‖u‖ ∧
        ‖N (f u) - N p‖ ≤ 4*B*‖u‖ ∧
        (normalReferencePlane (N p)).orthogonalProjectionOnto (X (f u) - X p) = u ∧
        X (f u) = X p + (u : SurfaceEuclideanSpace) +
          ⟪X (f u) - X p, N p⟫ • N p ∧
        ∃ D : normalReferencePlane (N p) →L[ℝ] SurfaceEuclideanSpace,
          HasFDerivAt (X ∘ f) D u ∧ ∀ v, ‖D v‖ ≤ 2*‖v‖ := by
  intro X
  obtain ⟨g, center, cg, bounds, injective⟩ := local_minimal_curvature_ball_projection_section
    embedded regular minimal continuous unit perpendicular p Bp rp room angle curvature proper
    reach
  let K := normalReferencePlane (N p)
  let f : K → M := fun u => g u
  have ambient {u : K} (hu : u ∈ ball 0 r) : (u : SurfaceEuclideanSpace) ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, Submodule.norm_coe] using hu
  have cf (u : K) (hu : u ∈ ball 0 r) : ContinuousAt f u :=
    (cg.continuousAt (isOpen_ball.mem_nhds (ambient hu))).comp continuous_subtype_val.continuousAt
  have tangent (u : K) : ⟪(u : SurfaceEuclideanSpace), N p⟫ = 0 :=
    (normalReferencePlane_mem (N p) u).mp u.property
  have right (u : K) (hu : u ∈ ball 0 r) :
      K.orthogonalProjectionOnto (X (f u) - X p) = u := by
    apply Subtype.ext
    rw [normalReferencePlane_projection (unit p)]
    exact (bounds u (ambient hu)).2.2 (tangent u)
  refine ⟨f, center, fun u hu => (cf u hu).continuousWithinAt, ?_, ?_⟩
  · intro u hu v hv equal
    apply Subtype.ext
    exact injective ⟨ambient hu, tangent u⟩ ⟨ambient hv, tangent v⟩ equal
  · intro u hu
    have close : ‖N (f u) - N p‖ ≤ 1/4 :=
      (bounds u (ambient hu)).2.1.trans ((mul_le_mul_of_nonneg_left
        (le_of_lt (by simpa only [mem_ball, dist_zero_right] using ambient hu))
        (by positivity : 0 ≤ 4*B)).trans angle)
    obtain ⟨smooth, differential⟩ := regular_surface_plane_section_smooth
      (regular (f u)) (unit p) close (cf u hu) (mem_chart_source ℂ (f u))
      (perpendicular (f u)) (by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        exact right v hv)
    refine ⟨smooth, (bounds u (ambient hu)).1, (bounds u (ambient hu)).2.1,
      right u hu, ?_, differential⟩
    have h := (bounds u (ambient hu)).2.2 (tangent u)
    rw [fixedNormalProjection_apply, projectedTangentVelocity] at h
    have equality := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)
    simpa only [add_comm, add_left_comm, add_assoc] using equality

/-- **The local sheet constructor: curvature-scale sheets of an embedded minimal surface whose
piece `Y(M) ∩ B̄_{ρ₀}(Y p)` is closed.** -/
theorem local_minimal_curvature_ball_uniform_tangent_graph {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r ρ₀ : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R →
      surfaceCurvatureScale Y q ≤ B)
    (proper : IsClosed (range Y ∩ closedBall (Y p) ρ₀)) (reach : 8 * r < ρ₀) :
    Nonempty (UniformTangentGraph Y N p B r) := by
  obtain ⟨f, center, cf, inj, data⟩ := local_minimal_curvature_ball_smooth_graph embedded regular
    minimal continuous unit perpendicular p Bp rp room angle curvature proper reach
  let X := coordinateToEuclidean ∘ Y
  have speed (u : normalReferencePlane (N p)) (hu : u ∈ ball 0 r) (v) :
      ‖fderiv ℝ (X ∘ f) u v‖ ≤ 2*‖v‖ := by
    obtain ⟨D, derivative, bound⟩ := (data u hu).2.2.2.2.2
    rw [derivative.fderiv]
    exact bound v
  have localCurvature (u : normalReferencePlane (N p)) (hu : u ∈ ball 0 r) :
      surfaceCurvatureScale Y (f u) ≤ B := by
    apply curvature
    exact (data u hu).2.1.trans ((mul_le_mul_of_nonneg_left
      (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu))
      (by norm_num : (0 : ℝ) ≤ 4)).trans room)
  refine ⟨{
    parameter := f, center := center, continuous := cf, injective := inj
    smooth := fun u hu => (data u hu).1
    travel := fun u hu => (data u hu).2.1
    normal_change := fun u hu => (data u hu).2.2.1
    projection := fun u hu => (data u hu).2.2.2.1
    graph := fun u hu => (data u hu).2.2.2.2.1
    speed := speed
    normal_speed := ?_
    hessian := ?_ }⟩
  · intro u hu v
    obtain ⟨A, derivative, length⟩ := minimal_normal_parameter_derivative embedded
      regular minimal continuous unit perpendicular
        ((data u hu).1.differentiableAt (by simp)).hasFDerivAt
    rw [derivative.fderiv, (length v).1]
    have bound := (mul_le_mul_of_nonneg_right (localCurvature u hu) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (speed u hu v) Bp)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using bound
  · intro u hu v w
    have near : ‖N (f u)-N p‖ ≤ 1/4 := (data u hu).2.2.1.trans
      ((mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu))
        (by positivity : 0 ≤ 4*B)).trans angle)
    have projection : ∀ᶠ y in 𝓝 u, fixedNormalProjection (N p) (X (f y)-X p) =
        (y : SurfaceEuclideanSpace) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with y hy
      rw [← normalReferencePlane_projection (unit p), (data y hy).2.2.2.1]
    have bound := minimal_projected_graph_hessian_bound embedded regular minimal
      continuous unit perpendicular (unit p) ((data u hu).1.of_le (by norm_num)) near
      projection Bp (by norm_num : (0 : ℝ) ≤ 2) (localCurvature u hu) (speed u hu) v w
    convert bound using 1; ring

/-- **Sheets at the points of a properly embedded piece.** If `Y(M) ∩ B̄_{R₀}(c)` is closed, the
curvature is at most `B` on `B̄_R(Y q)` and `B̄_{ρ₀}(Y q) ⊆ B̄_{R₀}(c)`, then `q` has a
curvature-scale sheet of radius `r`. -/
theorem local_sheet_of_proper_ball {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ} (proper : IsClosed (range Y ∩ closedBall c R₀))
    (q : M) {R B r ρ₀ : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q', dist (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y q)) ≤ R →
      surfaceCurvatureScale Y q' ≤ B)
    (inside : closedBall (Y q) ρ₀ ⊆ closedBall c R₀) (reach : 8 * r < ρ₀) :
    Nonempty (UniformTangentGraph Y N q B r) := by
  have closedq : IsClosed (range Y ∩ closedBall (Y q) ρ₀) := by
    have e : range Y ∩ closedBall (Y q) ρ₀ = (range Y ∩ closedBall c R₀) ∩ closedBall (Y q) ρ₀ := by
      ext x
      constructor
      · rintro ⟨hx, hb⟩
        exact ⟨⟨hx, inside hb⟩, hb⟩
      · rintro ⟨⟨hx, _⟩, hb⟩
        exact ⟨hx, hb⟩
    rw [e]
    exact proper.inter isClosed_closedBall
  exact local_minimal_curvature_ball_uniform_tangent_graph embedded regular minimal continuous unit
    perpendicular q Bp rp room angle curvature closedq reach

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_minimal_curvature_ball_uniform_tangent_graph
#print axioms TwoAxisHelicoid.local_sheet_of_proper_ball
