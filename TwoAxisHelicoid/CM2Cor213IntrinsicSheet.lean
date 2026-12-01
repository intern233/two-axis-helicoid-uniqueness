import TwoAxisHelicoid.CM2Lemma215AssemblyCore
import TwoAxisHelicoid.LocalSheetGraph

/-!
# CM II Corollary 2.13 & Theorem 0.4: intrinsic-ball curvature local sheet constructor

* `cm2_curve_edist_le_of_extrinsic_deriv`: intrinsic distance along an extrinsically `C¹` curve.
* `cm2_intrinsic_ball_uniform_tangent_graph`: builds a `UniformTangentGraph Y N p B r` from
  properness and an **intrinsic-ball** curvature bound `riemannianEDistOf g p q ≤ R → κ q ≤ B`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213IntrinsicSheet

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Intrinsic-ball distance bound along an extrinsically `C¹` curve -/

/-- A curve `γ : ℝ → M` on an embedded isometric surface whose Euclidean image `X ∘ γ` has a
continuous derivative bounded by `C` on `Ioo (-1) 2` has `riemannianEDistOf g (γ 0) (γ s) ≤ C * s`
for every `s ∈ Icc 0 1`. -/
theorem cm2_curve_edist_le_of_extrinsic_deriv
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {γ : ℝ → M} {v : ℝ → SurfaceEuclideanSpace} {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ) (v t) t)
    (hcontV : ContinuousOn v (Ioo (-1 : ℝ) 2))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ C)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    riemannianEDistOf g (γ 0) (γ s) ≤ ENNReal.ofReal (C * s) := by
  have hXcont1 : ContDiffOn ℝ 1 ((coordinateToEuclidean ∘ Y) ∘ γ) (Ioo (-1 : ℝ) 2) := by
    have h01 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) ((coordinateToEuclidean ∘ Y) ∘ γ) (Ioo (-1 : ℝ) 2) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, contDiffOn_zero.mpr ?_⟩
      have hcontL : ContinuousOn (fun t => (ContinuousLinearMap.smulRightL ℝ ℝ SurfaceEuclideanSpace
          (1 : ℝ →L[ℝ] ℝ)) (v t)) (Ioo (-1 : ℝ) 2) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ SurfaceEuclideanSpace (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hcontV
      refine hcontL.congr fun t ht => ?_
      exact (hderiv t ht).hasFDerivAt.fderiv
    simpa only [zero_add] using h01
  have hYcont1 : ContDiffOn ℝ 1 (Y ∘ γ) (Ioo (-1 : ℝ) 2) := by
    have heq : Y ∘ γ = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ γ) := by
      funext t; exact (surfaceCartesian_toEuclidean (Y (γ t))).symm
    rw [heq]
    exact (surfaceCartesianEquiv.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn hXcont1
  have hγCont : ContinuousOn γ (Ioo (-1 : ℝ) 2) :=
    embedded.isInducing.continuousOn_iff.mpr hYcont1.continuousOn
  have hγC1At : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ t := by
    intro t ht
    have htOpen : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcontAt : ContinuousAt γ t := hγCont.continuousAt (isOpen_Ioo.mem_nhds htOpen)
    let e := chartAt ℂ (γ t)
    have hsrc : γ t ∈ e.source := mem_chart_source ℂ (γ t)
    have htgt : e (γ t) ∈ e.target := e.map_source hsrc
    obtain ⟨hFs, hFi⟩ := regular (γ t) (e (γ t)) htgt
    obtain ⟨l, U, hUopen, hmemU, hlSmooth, hleft⟩ := smooth_local_left_inverse hFs hFi
    have hnearSrc : ∀ᶠ τ in 𝓝 t, γ τ ∈ e.source := hcontAt.eventually (e.open_source.mem_nhds hsrc)
    have heCont : ContinuousAt (e ∘ γ) t := (e.continuousAt hsrc).comp hcontAt
    have hnearU : ∀ᶠ τ in 𝓝 t, e (γ τ) ∈ U := heCont.eventually (hUopen.mem_nhds hmemU)
    have heqChart : (e ∘ γ) =ᶠ[𝓝 t] (l ∘ (Y ∘ γ)) := by
      filter_upwards [hnearSrc, hnearU] with τ hτs hτu
      have h1 : (Y ∘ e.symm) (e (γ τ)) = Y (γ τ) := congrArg Y (e.left_inv hτs)
      show e (γ τ) = l (Y (γ τ))
      rw [← h1]
      exact (hleft (e (γ τ)) hτu).symm
    have hYat : ContDiffAt ℝ 1 (Y ∘ γ) t := hYcont1.contDiffAt (isOpen_Ioo.mem_nhds htOpen)
    have hlat : ContDiffAt ℝ 1 l ((Y ∘ γ) t) := by
      have h1 : (Y ∘ e.symm) (e (γ t)) = Y (γ t) := congrArg Y (e.left_inv hsrc)
      change ContDiffAt ℝ 1 l (Y (γ t))
      rw [← h1]
      exact hlSmooth.of_le (by simp)
    have heC1 : ContDiffAt ℝ 1 (e ∘ γ) t := (hlat.comp t hYat).congr_of_eventuallyEq heqChart
    rw [contMDiffAt_iff]
    refine ⟨hcontAt, ?_⟩
    simpa only [mfld_simps] using heC1.contDiffWithinAt
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 s) := fun t ht =>
    (hγC1At t ⟨ht.1, ht.2.trans hs.2⟩).contMDiffWithinAt
  have hspeed : ∀ t ∈ Icc (0 : ℝ) s, riemannianCurveSpeed g γ t ≤ C := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
    have htOpen : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩
    have physical : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
      coordinateToEuclidean.contDiff.contMDiff.comp smoothY
    have hchain := mfderiv_comp t (physical.mdifferentiable (by simp) (γ t))
      ((hγC1At t htIcc).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have hval : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)) :=
      congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
    have hfd : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 = v t := by
      rw [(hderiv t htOpen).hasFDerivAt.fderiv]
      simp
    unfold riemannianCurveSpeed
    rw [← isometric (γ t)]
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t))) =
        ‖v t‖ ^ 2 := by
      rw [← hval, hfd, real_inner_self_eq_norm_sq]
    change Real.sqrt
        (@inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) ≤ C
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    exact hbound t htIcc
  have hlen := riemannianCurveELength_le g (C := ⟨C, hC⟩) hspeed
  let cm2CurveRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ s) ≤ _
  have hdist := riemannianEDist_le_pathELength hγC1 rfl rfl hs.1
  rw [← riemannianCurveELength_eq_pathELength] at hdist
  refine hdist.trans (hlen.trans ?_)
  rw [sub_zero, ENNReal.ofReal_mul hC, ← ENNReal.ofReal_coe_nnreal (p := ⟨C, hC⟩)]
  exact le_rfl

/-! ### Intrinsic-ball local sheet constructor -/

/-- **Intrinsic-ball local sheet constructor**: builds a `UniformTangentGraph Y N p B r` assuming
the curvature bound `surfaceCurvatureScale Y q ≤ B` ONLY on the **intrinsic** ball
`{q | riemannianEDistOf g p q ≤ ENNReal.ofReal R}` (`4 * r ≤ R`, `4 * B * r ≤ 1 / 4`, and
properness `IsClosed (range Y ∩ closedBall (Y p) ρ₀)` with `8 * r < ρ₀`). -/
theorem cm2_intrinsic_ball_uniform_tangent_graph
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r ρ₀ : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4 * r ≤ R) (angle : 4 * B * r ≤ 1 / 4)
    (curvature : ∀ q, riemannianEDistOf g p q ≤ ENNReal.ofReal R →
      surfaceCurvatureScale Y q ≤ B)
    (proper : IsClosed (range Y ∩ closedBall (Y p) ρ₀)) (reach : 8 * r < ρ₀) :
    Nonempty (UniformTangentGraph Y N p B r) := by
  let X := coordinateToEuclidean ∘ Y
  obtain ⟨γ, start, derivative, travel, endpoint⟩ := local_minimal_normal_radial_lifts
    embedded regular minimal continuousN unit perpendicular p rp proper reach
  have interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have speed (u : SurfaceEuclideanSpace) (t : ℝ) :
      ‖normalPlaneLift (N p) (N (γ u t)) u‖ ≤ 4 * ‖u‖ :=
    ((normalPlaneLift (N p) (N (γ u t))).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg u))
  have edistRadial (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      riemannianEDistOf g p (γ u s) ≤ ENNReal.ofReal (4 * ‖u‖ * s) := by
    have hγCont : ContinuousOn (γ u) (Ioo (-1 : ℝ) 2) := by
      have hXcont : ContinuousOn (X ∘ γ u) (Ioo (-1 : ℝ) 2) :=
        fun t ht => (derivative u hu t ht).continuousAt.continuousWithinAt
      have hYcont : ContinuousOn (Y ∘ γ u) (Ioo (-1 : ℝ) 2) := by
        have heq : Y ∘ γ u = surfaceCartesianEquiv ∘ (X ∘ γ u) := by
          funext t; exact (surfaceCartesian_toEuclidean (Y (γ u t))).symm
        rw [heq]
        exact surfaceCartesianEquiv.continuous.comp_continuousOn hXcont
      exact embedded.isInducing.continuousOn_iff.mpr hYcont
    have hcontV : ContinuousOn (fun t => normalPlaneLift (N p) (N (γ u t)) u) (Ioo (-1 : ℝ) 2) := by
      have h1 : ContinuousOn (fun t => normalPlaneLift (N p) (N (γ u t))) (Ioo (-1 : ℝ) 2) :=
        ((normalPlaneLift_smooth (N p)).continuous.comp continuousN).comp_continuousOn hγCont
      exact h1.clm_apply continuousOn_const
    have h := cm2_curve_edist_le_of_extrinsic_deriv g embedded smoothY isometric regular
      (C := 4 * ‖u‖) (by positivity) (derivative u hu) hcontV (fun t _ => speed u t) hs
    rwa [start u] at h
  have normal (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖N (γ u t) - N p‖ ≤ 4 * B * ‖u‖ * t := by
    have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
    have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : surfaceCurvatureScale Y (γ u s) ≤ B := by
      apply curvature
      refine (edistRadial u hu s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      calc 4 * ‖u‖ * s ≤ 4 * r * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left small.le (by norm_num)) hs.2 hs.1 (by positivity)
        _ ≤ R := by linarith
    have changeNormal := minimal_normal_curve_variation embedded regular minimal
      continuousN unit perpendicular Bp (fun s hs => derivative u hu s (interval hs))
      bound (fun s _ => speed u s) t ht
    calc _ ≤ B * (4 * ‖u‖) * t := by simpa only [Function.comp_apply, start] using changeNormal
      _ = _ := by ring
  have near (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |⟪N p, N (γ u t)⟫ - 1| ≤ 1 / 4 := by
    apply unit_normal_close_implies_lift_cutoff (unit p)
    have small : ‖u‖ ≤ r := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu)
    exact (normal u hu t ht).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 4 * B))
      ht.2 ht.1 (by positivity : 0 ≤ 4 * B * r)).trans (by simpa only [mul_one] using angle))
  let f0 : SurfaceEuclideanSpace → M := fun u => γ u 1
  let P := fixedNormalProjection (N p)
  have right0 (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (tangent : ⟪u, N p⟫ = 0) : P (X (f0 u) - X p) = u := by
    have projected (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (P ∘ X ∘ γ u) u t := by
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
  have center0 : f0 0 = p := by
    have zero := travel 0 (mem_ball_self rp) 1 (right_mem_Icc.mpr zero_le_one)
    have same : X (f0 0) = X p :=
      dist_le_zero.mp (by simpa only [norm_zero, mul_zero, zero_mul] using zero)
    exact embedded.injective (surfaceCartesianEquiv.symm.injective same)
  let K := normalReferencePlane (N p)
  let f : K → M := fun u => f0 u
  have ambient {u : K} (hu : u ∈ ball (0 : K) r) : (u : SurfaceEuclideanSpace) ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, Submodule.norm_coe] using hu
  have cf (u : K) (hu : u ∈ ball (0 : K) r) : ContinuousAt f u :=
    (endpoint.continuousAt (isOpen_ball.mem_nhds (ambient hu))).comp continuous_subtype_val.continuousAt
  have tangent (u : K) : ⟪(u : SurfaceEuclideanSpace), N p⟫ = 0 :=
    (normalReferencePlane_mem (N p) u).mp u.property
  have right (u : K) (hu : u ∈ ball (0 : K) r) : K.orthogonalProjectionOnto (X (f u) - X p) = u := by
    apply Subtype.ext
    rw [normalReferencePlane_projection (unit p)]
    exact right0 u (ambient hu) (tangent u)
  have inj : InjOn f (ball (0 : K) r) := by
    intro u hu v hv heq
    have h1 := right u hu
    have h2 := right v hv
    rw [heq] at h1
    exact h1.symm.trans h2
  have smoothData (u : K) (hu : u ∈ ball (0 : K) r) :
      ContDiffAt ℝ ∞ (X ∘ f) u ∧
      dist (X (f u)) (X p) ≤ 4 * ‖u‖ ∧
      ‖N (f u) - N p‖ ≤ 4 * B * ‖u‖ ∧
      K.orthogonalProjectionOnto (X (f u) - X p) = u ∧
      X (f u) = X p + (u : SurfaceEuclideanSpace) + ⟪X (f u) - X p, N p⟫ • N p ∧
      ∃ D : K →L[ℝ] SurfaceEuclideanSpace, HasFDerivAt (X ∘ f) D u ∧ ∀ v, ‖D v‖ ≤ 2 * ‖v‖ := by
    have hu' : ‖(u : SurfaceEuclideanSpace)‖ < r := by
      simpa only [mem_ball, dist_zero_right] using ambient hu
    have htr : dist (X (f u)) (X p) ≤ 4 * ‖u‖ := by
      simpa only [mul_one, Submodule.norm_coe] using travel u (ambient hu) 1 (right_mem_Icc.mpr zero_le_one)
    have hnm : ‖N (f u) - N p‖ ≤ 4 * B * ‖u‖ := by
      simpa only [mul_one, Submodule.norm_coe] using normal u (ambient hu) 1 (right_mem_Icc.mpr zero_le_one)
    have close : ‖N (f u) - N p‖ ≤ 1 / 4 :=
      hnm.trans ((mul_le_mul_of_nonneg_left hu'.le (by positivity : 0 ≤ 4 * B)).trans angle)
    obtain ⟨smooth, differential⟩ := regular_surface_plane_section_smooth
      (regular (f u)) (unit p) close (cf u hu) (mem_chart_source ℂ (f u))
      (perpendicular (f u)) (by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        exact right v hv)
    refine ⟨smooth, htr, hnm, right u hu, ?_, differential⟩
    have h := right0 u (ambient hu) (tangent u)
    rw [fixedNormalProjection_apply, projectedTangentVelocity] at h
    have equality := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)
    simpa only [add_comm, add_left_comm, add_assoc] using equality
  have speedF (u : K) (hu : u ∈ ball (0 : K) r) (v : K) : ‖fderiv ℝ (X ∘ f) u v‖ ≤ 2 * ‖v‖ := by
    obtain ⟨D, hd, hb⟩ := (smoothData u hu).2.2.2.2.2
    rw [hd.fderiv]
    exact hb v
  have localCurvature (u : K) (hu : u ∈ ball (0 : K) r) : surfaceCurvatureScale Y (f u) ≤ B := by
    apply curvature
    refine (edistRadial u (ambient hu) 1 (right_mem_Icc.mpr zero_le_one)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu' : ‖(u : SurfaceEuclideanSpace)‖ < r := by
      simpa only [mem_ball, dist_zero_right] using ambient hu
    linarith
  refine ⟨{
    parameter := f, center := center0, continuous := fun u hu => (cf u hu).continuousWithinAt
    injective := inj
    smooth := fun u hu => (smoothData u hu).1
    travel := fun u hu => (smoothData u hu).2.1
    normal_change := fun u hu => (smoothData u hu).2.2.1
    projection := fun u hu => (smoothData u hu).2.2.2.1
    graph := fun u hu => (smoothData u hu).2.2.2.2.1
    speed := speedF
    normal_speed := ?_
    hessian := ?_ }⟩
  · intro u hu v
    obtain ⟨A, hd, hlen⟩ := minimal_normal_parameter_derivative embedded regular minimal continuousN
      unit perpendicular (((smoothData u hu).1.differentiableAt (by simp)).hasFDerivAt)
    rw [hd.fderiv, (hlen v).1]
    have bound := (mul_le_mul_of_nonneg_right (localCurvature u hu) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (speedF u hu v) Bp)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using bound
  · intro u hu v w
    have hu' : ‖u‖ < r := mem_ball_zero_iff.mp hu
    have nearU : ‖N (f u) - N p‖ ≤ 1 / 4 := (smoothData u hu).2.2.1.trans
      ((mul_le_mul_of_nonneg_left hu'.le (by positivity : 0 ≤ 4 * B)).trans angle)
    have hproj : ∀ᶠ y in 𝓝 u, fixedNormalProjection (N p) (X (f y) - X p) =
        (y : SurfaceEuclideanSpace) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with y hy
      rw [← normalReferencePlane_projection (unit p), (smoothData y hy).2.2.2.1]
    have bound := minimal_projected_graph_hessian_bound embedded regular minimal
      continuousN unit perpendicular (unit p) ((smoothData u hu).1.of_le (by norm_num)) nearU
      hproj Bp (by norm_num : (0 : ℝ) ≤ 2) (localCurvature u hu) (speedF u hu) v w
    convert bound using 1; ring


end CM2Cor213IntrinsicSheet
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_curve_edist_le_of_extrinsic_deriv
#print axioms TwoAxisHelicoid.cm2_intrinsic_ball_uniform_tangent_graph
