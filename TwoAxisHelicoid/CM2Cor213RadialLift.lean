import TwoAxisHelicoid.CM2Cor213LiftStep
import TwoAxisHelicoid.FiniteExponentialDistance

/-!
# CM II Corollary 2.13 & Proposition 4.15: iterated radial and curve sheet lifting

Iterates `cm2_lift_single_step` to lift a nearby disjoint sheet:

* `cm2_radial_sheet_lift`: radially over `ball (0 : ℂ) R_rad` via `framedExpMap g₁ p₁`, producing
  a continuous map `L : ℂ → M₂` on `ball 0 R_rad`.
* `cm2_curve_sheet_lift`: along a `C¹` curve from `p₁` to `q₁` of length `< D_max`, transporting
  a nearby disjoint sheet from `p₁` to `q₁`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213RadialLift

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Iterated radial sheet lift over `ball (0 : ℂ) R_rad` -/

/-- **Iterated radial Harnack sheet lift**: given `p₁ : M₁`, `p₂ : M₂` with disjoint `(5 * r, r)`-sheets
and `‖Y₂ p₂ - Y₁ p₁‖ ≤ ρ₀` small enough over `K = Nat.ceil (80 * R_rad / r) + 1` radial steps,
constructs a continuous map `L : ℂ → M₂` on `ball (0 : ℂ) R_rad` tracking the disjoint sheet
throughout `ball 0 R_rad` with `‖Y₂ (L w) - Y₁ (framedExpMap g₁ p₁ w)‖ ≤ C_s ^ K * ρ₀`. -/
theorem cm2_radial_sheet_lift
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℝ,ℂ) ∞ M₂] [T2Space M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₂)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (smoothY₂ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₂)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (isometric₂ : ∀ (q : M₂) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q w⟫ =
        g₂.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN₁ : Continuous N₁)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (p₁ : M₁) (p₂ : M₂) {R_rad B r ρ₀ : ℝ}
    (hRrad : 0 < R_rad) (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * (5 * r) ≤ 1)
    (hρ0 : 0 ≤ ρ₀)
    (domain₁ : ∀ z ∈ ball (0 : ℂ) (2 * R_rad), normalFrame g₁ p₁ z ∈ expDomain g₁ p₁)
    (K : ℕ) (hKpos : 0 < K) (hstepK : R_rad / (K : ℝ) < r / 80)
    (hρMax : 120 * (cm2HarnackStepFactor ^ K * ρ₀) ≤ r)
    (hρTravel : (11 / 10) * (2 * (K : ℝ) * (cm2HarnackStepFactor ^ K * ρ₀)) ≤ r / 2)
    (S₁ : Set M₁) (S₂ : Set M₂)
    (hS₁cover : ∀ q, riemannianEDistOf g₁ p₁ q < ENNReal.ofReal R_rad → q ∈ S₁)
    (hS₂cover : ∀ q, riemannianEDistOf g₂ p₂ q < ENNReal.ofReal ((11 / 10) * R_rad + 2 * r) → q ∈ S₂)
    (G₁ : ∀ q ∈ S₁, UniformTangentGraph Y₁ N₁ q B (5 * r))
    (G₂ : ∀ q ∈ S₂, UniformTangentGraph Y₂ N₂ q B (5 * r))
    (hdisjOfNotOn : ∀ q₁ (hq₁ : q₁ ∈ S₁), ∀ q₂ (hq₂ : q₂ ∈ S₂),
      ‖coordinateToEuclidean (Y₂ q₂) - coordinateToEuclidean (Y₁ q₁)‖ ≤ r / 2 →
      (∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r), Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ q₂) →
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂)) r,
        Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ ((G₂ q₂ hq₂).parameter b))
    (hp₁in : p₁ ∈ S₁) (hp₂in : p₂ ∈ S₂)
    (hclose0 : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤ ρ₀)
    (hdisj0 : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r,
        Y₁ ((G₁ p₁ hp₁in).parameter a) ≠ Y₂ ((G₂ p₂ hp₂in).parameter b)) :
    ∃ L : ℂ → M₂,
      ContinuousOn L (ball (0 : ℂ) R_rad) ∧
      (∀ w ∈ ball (0 : ℂ) R_rad, L w ∈ S₂) ∧
      (∀ w ∈ ball (0 : ℂ) R_rad,
        riemannianEDistOf g₂ p₂ (L w) ≤ ENNReal.ofReal ((11 / 10) * R_rad + r / 2)) ∧
      (∀ w ∈ ball (0 : ℂ) R_rad,
        ‖coordinateToEuclidean (Y₂ (L w)) - coordinateToEuclidean (Y₁ (framedExpMap g₁ p₁ w))‖ ≤
          cm2HarnackStepFactor ^ K * ρ₀) ∧
      (∀ w ∈ ball (0 : ℂ) R_rad, ∀ (hq₁ : framedExpMap g₁ p₁ w ∈ S₁) (hq₂ : L w ∈ S₂),
        ∀ a ∈ ball (0 : normalReferencePlane (N₁ (framedExpMap g₁ p₁ w))) (5 * r),
        ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L w))) r,
          Y₁ ((G₁ (framedExpMap g₁ p₁ w) hq₁).parameter a) ≠ Y₂ ((G₂ (L w) hq₂).parameter b)) := by
  set C_s := cm2HarnackStepFactor
  have hCs1 : 1 ≤ C_s := cm2HarnackStepFactor_ge_one
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  let qStep : ℕ → ℂ → M₁ := fun k w => framedExpMap g₁ p₁ (((k : ℝ) / (K : ℝ)) • w)
  have hstepCont : ∀ k ≤ K, ContinuousOn (qStep k) (ball (0 : ℂ) R_rad) := fun k hk w hw => by
    have hz : ((k : ℝ) / (K : ℝ)) • w ∈ ball (0 : ℂ) (2 * R_rad) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hw' : ‖w‖ < R_rad := mem_ball_zero_iff.mp hw
      have hk1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKreal).mpr (by exact_mod_cast hk)
      nlinarith [norm_nonneg w]
    have hmd := (contMDiffAt_framedExpMap g₁ p₁ (domain₁ _ hz)).continuousAt
    exact (hmd.comp ((continuous_const_smul ((k : ℝ) / (K : ℝ))).continuousAt)).continuousWithinAt
  have hstepInS₁ : ∀ k ≤ K, ∀ w ∈ ball (0 : ℂ) R_rad, qStep k w ∈ S₁ := fun k hk w hw => by
    apply hS₁cover
    have hw' : ‖w‖ < R_rad := mem_ball_zero_iff.mp hw
    have hk1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKreal).mpr (by exact_mod_cast hk)
    have hz : ((k : ℝ) / (K : ℝ)) • w ∈ ball (0 : ℂ) (2 * R_rad) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg w]
    have hd := finite_exponential_distance_le_norm g₁ p₁ domain₁ hz
    refine lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff hRrad).mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg w]
  -- Radial segment distance bound between consecutive steps `k` and `k + 1`
  have hradStep : ∀ k < K, ∀ w ∈ ball (0 : ℂ) R_rad,
      riemannianEDistOf g₁ (qStep k w) (qStep (k + 1) w) < ENNReal.ofReal (r / 80) ∧
      ‖coordinateToEuclidean (Y₁ (qStep (k + 1) w)) - coordinateToEuclidean (Y₁ (qStep k w))‖ ≤
        R_rad / (K : ℝ) := by
    intro k hk w hw
    have hw' : ‖w‖ < R_rad := mem_ball_zero_iff.mp hw
    have hk1 : (k + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have hα : ∀ s ∈ Icc ((k : ℝ) / (K : ℝ)) (((k : ℝ) + 1) / (K : ℝ)),
        s • w ∈ ball (0 : ℂ) (2 * R_rad) := fun s hs => by
      have hsnn : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg k) hKreal.le) hs.1
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hsnn]
      have hdiv : ((k : ℝ) + 1) / (K : ℝ) ≤ 1 := (div_le_one hKreal).mpr hk1
      nlinarith [norm_nonneg w, hs.2]
    -- Along the radial geodesic `s ↦ framedExpMap g₁ p₁ (s • w)`, speed is `‖w‖`!
    have hdistRadial : riemannianEDistOf g₁ (qStep k w) (qStep (k + 1) w) ≤
        ENNReal.ofReal (‖w‖ / (K : ℝ)) := by
      have hspeed : ∀ s ∈ Icc ((k : ℝ) / (K : ℝ)) (((k : ℝ) + 1) / (K : ℝ)),
          riemannianCurveSpeed g₁ (fun τ => framedExpMap g₁ p₁ (τ • w)) s ≤ ‖w‖ := fun s hs => by
        have hdom := domain₁ (s • w) (hα s hs)
        have hray := finite_exponential_radial_speed g₁ p₁ hdom
        linarith
      have hC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w))
          (Icc ((k : ℝ) / (K : ℝ)) (((k : ℝ) + 1) / (K : ℝ))) := fun s hs => by
        have hmd := (contMDiffAt_framedExpMap g₁ p₁ (domain₁ _ (hα s hs))).comp s
          ((contDiff_id.smul contDiff_const).contMDiff s)
        exact (hmd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
      have hle : (k : ℝ) / (K : ℝ) ≤ ((k : ℝ) + 1) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKreal.le
      have hlen := riemannianCurveELength_le g₁ (C := ⟨‖w‖, norm_nonneg w⟩) hspeed
      let cm2RadRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M₁ → Type _) := ⟨g₁.toRiemannianMetric⟩
      change riemannianEDist 𝓘(ℝ,ℂ) (qStep k w) (qStep (k + 1) w) ≤ _
      have hfinish : framedExpMap g₁ p₁ ((((k : ℝ) + 1) / (K : ℝ)) • w) = qStep (k + 1) w := by
        simp [qStep]
      have hdist := riemannianEDist_le_pathELength hC1 rfl hfinish hle
      rw [← riemannianCurveELength_eq_pathELength] at hdist
      refine hdist.trans (hlen.trans ?_)
      rw [show ((k : ℝ) + 1) / (K : ℝ) - (k : ℝ) / (K : ℝ) = 1 / (K : ℝ) by ring,
        ← ENNReal.ofReal_coe_nnreal (p := ⟨‖w‖, norm_nonneg w⟩)]
      change ENNReal.ofReal ‖w‖ * ENNReal.ofReal (1 / (K : ℝ)) ≤ _
      rw [← ENNReal.ofReal_mul (norm_nonneg w), mul_one_div]
    -- Also Euclidean distance along radial geodesic `≤ ‖w‖ / K ≤ R_rad / K`!
    have hXdist : ‖coordinateToEuclidean (Y₁ (qStep (k + 1) w)) -
        coordinateToEuclidean (Y₁ (qStep k w))‖ ≤ R_rad / (K : ℝ) := by
      let f : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (Y₁ (framedExpMap g₁ p₁ (τ • w)))
      have hsmYE : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y₁) :=
        coordinateToEuclidean.contDiff.contMDiff.comp smoothY₁
      have hfDiff : ∀ s ∈ Icc ((k : ℝ) / (K : ℝ)) (((k : ℝ) + 1) / (K : ℝ)),
          DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ ‖w‖ := fun s hs => by
        have hdom := domain₁ (s • w) (hα s hs)
        have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s :=
          ((contMDiffAt_framedExpMap g₁ p₁ hdom).comp s
            ((contDiff_id.smul contDiff_const).contMDiff s)).mdifferentiableAt (by simp)
        have hmdF := (hsmYE.mdifferentiable (by simp) _).comp s hmdγ
        refine ⟨mdifferentiableAt_iff_differentiableAt.mp hmdF, ?_⟩
        have hchain := mfderiv_comp s (hsmYE.mdifferentiable (by simp) _) hmdγ
        rw [mfderiv_eq_fderiv] at hchain
        have hval : deriv f s = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
            (coordinateToEuclidean ∘ Y₁) (framedExpMap g₁ p₁ (s • w))
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s (1 : TangentSpace 𝓘(ℝ,ℝ) s)) :=
          congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
        have hsq : ‖deriv f s‖ = riemannianCurveSpeed g₁ (fun τ => framedExpMap g₁ p₁ (τ • w)) s := by
          unfold riemannianCurveSpeed
          rw [← isometric₁ (framedExpMap g₁ p₁ (s • w))]
          have hinner :
              @inner ℝ SurfaceEuclideanSpace _
                (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁)
                  (framedExpMap g₁ p₁ (s • w))
                  (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s
                    (1 : TangentSpace 𝓘(ℝ,ℝ) s)))
                (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁)
                  (framedExpMap g₁ p₁ (s • w))
                  (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s
                    (1 : TangentSpace 𝓘(ℝ,ℝ) s))) = ‖deriv f s‖ ^ 2 := by
            rw [← hval, real_inner_self_eq_norm_sq]
          change ‖deriv f s‖ = Real.sqrt
            (@inner ℝ SurfaceEuclideanSpace _
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁)
                (framedExpMap g₁ p₁ (s • w))
                (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s
                  (1 : TangentSpace 𝓘(ℝ,ℝ) s)))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁)
                (framedExpMap g₁ p₁ (s • w))
                (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => framedExpMap g₁ p₁ (τ • w)) s
                  (1 : TangentSpace 𝓘(ℝ,ℝ) s))))
          rw [hinner, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq]
        exact (finite_exponential_radial_speed g₁ p₁ hdom).le
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (hfDiff s hs).1)
        (fun s hs => (hfDiff s hs).2) (convex_Icc _ _)
        (left_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hKreal.le))
        (right_mem_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hKreal.le))
      have heq1 : f (((k : ℝ) + 1) / (K : ℝ)) = coordinateToEuclidean (Y₁ (qStep (k + 1) w)) := by
        simp [f, qStep]
      have heq0 : f ((k : ℝ) / (K : ℝ)) = coordinateToEuclidean (Y₁ (qStep k w)) := rfl
      rw [heq1, heq0, Real.norm_eq_abs,
        show ((k : ℝ) + 1) / (K : ℝ) - (k : ℝ) / (K : ℝ) = 1 / (K : ℝ) by ring,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))] at hmv
      calc ‖coordinateToEuclidean (Y₁ (qStep (k + 1) w)) - coordinateToEuclidean (Y₁ (qStep k w))‖
          ≤ ‖w‖ * (1 / (K : ℝ)) := hmv
        _ ≤ R_rad / (K : ℝ) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hw'.le hKreal.le
    refine ⟨lt_of_le_of_lt hdistRadial ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_), hXdist⟩
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hw'.le hKreal.le) hstepK
  -- Induct `k = 0, ..., K`
  have hind : ∀ (k : ℕ) (hk : k ≤ K),
      ∃ L : ℂ → M₂,
        ContinuousOn L (ball (0 : ℂ) R_rad) ∧
        (∀ w ∈ ball (0 : ℂ) R_rad, L w ∈ S₂) ∧
        (∀ w ∈ ball (0 : ℂ) R_rad,
          riemannianEDistOf g₂ p₂ (L w) ≤
            ENNReal.ofReal ((11 / 10) * ((k : ℝ) * (R_rad / (K : ℝ)) +
              2 * (k : ℝ) * (C_s ^ K * ρ₀)))) ∧
        (∀ w ∈ ball (0 : ℂ) R_rad,
          ‖coordinateToEuclidean (Y₂ (L w)) - coordinateToEuclidean (Y₁ (qStep k w))‖ ≤
            C_s ^ k * ρ₀) ∧
        (∀ w (hw : w ∈ ball (0 : ℂ) R_rad), ∀ (hq₂ : L w ∈ S₂),
          ∀ a ∈ ball (0 : normalReferencePlane (N₁ (qStep k w))) (5 * r),
          ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L w))) r,
            Y₁ ((G₁ (qStep k w) (hstepInS₁ k hk w hw)).parameter a) ≠
              Y₂ ((G₂ (L w) hq₂).parameter b)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => p₂, continuousOn_const, fun _ _ => hp₂in, ?_, ?_, ?_⟩
      · intro w _
        rw [riemannianEDistOf_self]; exact bot_le
      · intro w _
        have hq0 : qStep 0 w = p₁ := by
          simp only [qStep, Nat.cast_zero, zero_div, zero_smul]
          change expMap g₁ p₁ (normalFrame g₁ p₁ 0) = p₁
          rw [map_zero, expMap_zero]
        rw [hq0, pow_zero, one_mul]; exact hclose0
      · intro w hw _ a ha b hb
        have hq0 : qStep 0 w = p₁ := by
          simp only [qStep, Nat.cast_zero, zero_div, zero_smul]
          change expMap g₁ p₁ (normalFrame g₁ p₁ 0) = p₁
          rw [map_zero, expMap_zero]
        have h1 : ∀ q (hq : q ∈ S₁), q = p₁ →
            ∀ a' ∈ ball (0 : normalReferencePlane (N₁ q)) (5 * r),
              Y₁ ((G₁ q hq).parameter a') ≠ Y₂ ((G₂ p₂ hp₂in).parameter b) := by
          rintro _ _ rfl; exact fun a' ha' => hdisj0 a' ha' b hb
        exact h1 (qStep 0 w) (hstepInS₁ 0 (Nat.zero_le K) w hw) hq0 a ha
    | succ k ih =>
      intro hkS
      have hk : k < K := Nat.lt_of_succ_le hkS
      obtain ⟨L_k, hLkCont, hLkIn, hLkDist, hLkClose, hLkDisj⟩ := ih hk.le
      have hpowLe : C_s ^ (k + 1) ≤ C_s ^ K := pow_le_pow_right₀ hCs1 hkS
      have hpowPrev : C_s ^ k ≤ C_s ^ K := pow_le_pow_right₀ hCs1 hk.le
      have hρMaxK : 120 * (C_s * (C_s ^ k * ρ₀)) ≤ r := by
        have : C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ := by rw [pow_succ]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hpowLe hρ0
        linarith
      have hS₂ballK : ∀ w (hw : w ∈ ball (0 : ℂ) R_rad),
          ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L_k w))) (r / 2),
            (G₂ (L_k w) (hLkIn w hw)).parameter b ∈ S₂ := fun w hw b hb => by
        apply hS₂cover
        have h1 := hLkDist w hw
        have h2 := cm2_uniformTangentGraph_riemannianEDist_tight g₂ embedded₂ smoothY₂ isometric₂
          regular₂ perpendicular₂ (G₂ (L_k w) (hLkIn w hw)) (unit₂ (L_k w)) hB hsmall
          (ball_subset_ball (by linarith) hb)
        have hb' : ‖b‖ < r / 2 := mem_ball_zero_iff.mp hb
        have htri := riemannianEDistOf_triangle g₂ p₂ (L_k w) ((G₂ (L_k w) (hLkIn w hw)).parameter b)
        refine lt_of_le_of_lt (htri.trans (add_le_add h1 h2)) ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hkR : (k : ℝ) * (R_rad / (K : ℝ)) ≤ R_rad := by
          rw [mul_div_assoc', div_le_iff₀ hKreal]
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
          nlinarith
        have h2k : (11 / 10) * (2 * (k : ℝ) * (C_s ^ K * ρ₀)) ≤ r / 2 := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
          have hnn : 0 ≤ C_s ^ K * ρ₀ := by positivity
          nlinarith
        linarith
      obtain ⟨L_next, hLnCont, hLnIn, hLnDist, hLnClose, hLnDisj⟩ :=
        cm2_lift_single_step g₁ g₂ embedded₁ embedded₂ smoothY₁ smoothY₂ isometric₁ isometric₂
          regular₁ regular₂ minimal₁ minimal₂ continuousN₁ unit₁ unit₂ perpendicular₁ perpendicular₂
          hB hr hsmall (by positivity) hstepK.le (by positivity) hρMaxK isOpen_ball
          (hstepCont (k + 1) hkS) hLkCont (fun w hw => (hradStep k hk w hw).1)
          (fun w hw => (hradStep k hk w hw).2) hLkClose S₁ S₂ (hstepInS₁ k hk.le)
          (hstepInS₁ (k + 1) hkS) hLkIn G₁ G₂ hS₂ballK hdisjOfNotOn
          (fun w hw => hLkDisj w hw (hLkIn w hw))
      refine ⟨L_next, hLnCont, hLnIn, ?_, ?_, hLnDisj⟩
      · intro w hw
        have htri := riemannianEDistOf_triangle g₂ p₂ (L_k w) (L_next w)
        refine (htri.trans (add_le_add (hLkDist w hw) (hLnDist w hw))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_s ^ k * ρ₀ ≤ C_s ^ K * ρ₀ := mul_le_mul_of_nonneg_right hpowPrev hρ0
        have h2 : C_s * (C_s ^ k * ρ₀) ≤ C_s ^ K * ρ₀ := by
          rw [show C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ by rw [pow_succ]; ring]
          exact mul_le_mul_of_nonneg_right hpowLe hρ0
        push_cast
        linarith
      · intro w hw
        have h := hLnClose w hw
        rwa [show C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ by rw [pow_succ]; ring] at h
  obtain ⟨L, hLCont, hLIn, hLDist, hLClose, hLDisj⟩ := hind K le_rfl
  have hqK : ∀ w, qStep K w = framedExpMap g₁ p₁ w := fun w => by
    simp only [qStep, div_self hKreal.ne', one_smul]
  refine ⟨L, hLCont, hLIn, ?_, ?_, ?_⟩
  · intro w hw
    refine (hLDist w hw).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul : (K : ℝ) * (R_rad / (K : ℝ)) = R_rad := mul_div_cancel₀ R_rad hKreal.ne'
    rw [hmul]
    linarith
  · intro w hw
    simpa only [hqK w] using hLClose w hw
  · intro w hw hq₁ hq₂ a ha b hb
    have h1 : ∀ q (hq : q ∈ S₁), qStep K w = q →
        ∀ a' ∈ ball (0 : normalReferencePlane (N₁ q)) (5 * r),
          Y₁ ((G₁ q hq).parameter a') ≠ Y₂ ((G₂ (L w) hq₂).parameter b) := by
      rintro _ _ rfl; exact fun a' ha' => hLDisj w hw hq₂ a' ha' b hb
    exact h1 (framedExpMap g₁ p₁ w) hq₁ (hqK w) a ha

/-! ### Curve Harnack sheet lift (for Proposition 4.15) -/

/-- **Curve Harnack sheet lift**: transports a nearby disjoint sheet from `p₁` to `q₁` along a `C¹`
curve of length `< D_max` in `K = Nat.ceil (80 * D_max / r) + 1` steps. -/
theorem cm2_curve_sheet_lift
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℝ,ℂ) ∞ M₂] [T2Space M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₂)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (smoothY₂ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₂)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (isometric₂ : ∀ (q : M₂) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q w⟫ =
        g₂.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN₁ : Continuous N₁)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (p₁ q₁ : M₁) (p₂ : M₂) {D_max B r ρ₀ : ℝ}
    (hDmax : 0 < D_max) (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * (5 * r) ≤ 1)
    (hρ0 : 0 ≤ ρ₀) (hdist1 : riemannianEDistOf g₁ p₁ q₁ < ENNReal.ofReal D_max)
    (K : ℕ) (hKpos : 0 < K) (hstepK : D_max / (K : ℝ) < r / 80)
    (hρMax : 120 * (cm2HarnackStepFactor ^ K * ρ₀) ≤ r)
    (hρTravel : (11 / 10) * (2 * (K : ℝ) * (cm2HarnackStepFactor ^ K * ρ₀)) ≤ r / 2)
    (S₁ : Set M₁) (S₂ : Set M₂)
    (hS₁cover : ∀ q, riemannianEDistOf g₁ p₁ q < ENNReal.ofReal D_max → q ∈ S₁)
    (hS₂cover : ∀ q, riemannianEDistOf g₂ p₂ q < ENNReal.ofReal ((11 / 10) * D_max + 2 * r) → q ∈ S₂)
    (G₁ : ∀ q ∈ S₁, UniformTangentGraph Y₁ N₁ q B (5 * r))
    (G₂ : ∀ q ∈ S₂, UniformTangentGraph Y₂ N₂ q B (5 * r))
    (hdisjOfNotOn : ∀ q₁' (hq₁ : q₁' ∈ S₁), ∀ q₂' (hq₂ : q₂' ∈ S₂),
      ‖coordinateToEuclidean (Y₂ q₂') - coordinateToEuclidean (Y₁ q₁')‖ ≤ r / 2 →
      (∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁')) (5 * r), Y₁ ((G₁ q₁' hq₁).parameter a) ≠ Y₂ q₂') →
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁')) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂')) r,
        Y₁ ((G₁ q₁' hq₁).parameter a) ≠ Y₂ ((G₂ q₂' hq₂).parameter b))
    (hp₁in : p₁ ∈ S₁) (hp₂in : p₂ ∈ S₂)
    (hclose0 : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤ ρ₀)
    (hdisj0 : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r,
        Y₁ ((G₁ p₁ hp₁in).parameter a) ≠ Y₂ ((G₂ p₂ hp₂in).parameter b)) :
    ∃ q₂ : M₂, ∃ hq₂ : q₂ ∈ S₂,
      riemannianEDistOf g₂ p₂ q₂ ≤ ENNReal.ofReal ((11 / 10) * D_max + r / 2) ∧
      ‖coordinateToEuclidean (Y₂ q₂) - coordinateToEuclidean (Y₁ q₁)‖ ≤
        cm2HarnackStepFactor ^ K * ρ₀ ∧
      ∀ (hq₁ : q₁ ∈ S₁),
        ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r),
        ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂)) r,
          Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ ((G₂ q₂ hq₂).parameter b) := by
  classical
  set C_s := cm2HarnackStepFactor
  have hCs1 : 1 ≤ C_s := cm2HarnackStepFactor_ge_one
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  let cm2CurveLiftRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M₁ → Type _) := ⟨g₁.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hdist1
  have hlen : riemannianCurveELength g₁ γ 0 1 < ENNReal.ofReal D_max := by
    rwa [riemannianCurveELength_eq_pathELength]
  let X₁ := coordinateToEuclidean ∘ Y₁
  have hX₁sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X₁ :=
    coordinateToEuclidean.contDiff.contMDiff.comp smoothY₁
  have hXγC1 : ContDiffOn ℝ 1 (X₁ ∘ γ) (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hX₁sm.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn hγC1
  have hcontDeriv : ContinuousOn (fun s => derivWithin (X₁ ∘ γ) (Icc 0 1) s) (Icc 0 1) := by
    have hf := hXγC1.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
    exact (hf.clm_apply continuousOn_const).congr fun s _ => rfl
  have hspeedEq : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖ = riemannianCurveSpeed g₁ γ s := fun s hs => by
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s :=
      (hγC1.contMDiffAt hmem).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp s (hX₁sm.mdifferentiable (by simp) (γ s)) hmdγ
    rw [mfderiv_eq_fderiv] at hchain
    have hval : derivWithin (X₁ ∘ γ) (Icc 0 1) s =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X₁ (γ s)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s)) := by
      rw [derivWithin_of_mem_nhds hmem]
      exact congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
    unfold riemannianCurveSpeed
    rw [← isometric₁ (γ s)]
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X₁ (γ s)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X₁ (γ s)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s))) =
          ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖ ^ 2 := by
      rw [← hval, real_inner_self_eq_norm_sq]
    change ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖ = Real.sqrt
      (@inner ℝ SurfaceEuclideanSpace _
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X₁ (γ s)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s)))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X₁ (γ s)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s))))
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
  -- Arc-length function `arc t = ∫ s in 0..t, ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖` on `[0, 1]`
  let arc : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖
  have harcCont : ContinuousOn arc (Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖)
      (by rw [uIcc_of_le zero_le_one]; exact hcontDeriv.norm.integrableOn_Icc)
    simpa only [uIcc_of_le zero_le_one] using h1
  have harcSeg : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      riemannianCurveELength g₁ γ a b = ENNReal.ofReal (arc b - arc a) ∧
      ‖X₁ (γ b) - X₁ (γ a)‖ ≤ arc b - arc a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
    have hInt1 : IntervalIntegrable (fun s => ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖) volume 0 a :=
      (hcontDeriv.norm.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
    have hInt2 : IntervalIntegrable (fun s => ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖) volume a b :=
      (hcontDeriv.norm.mono hsub).intervalIntegrable_of_Icc hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    have hdiffEq : arc b - arc a = ∫ s in a..b, ‖derivWithin (X₁ ∘ γ) (Icc 0 1) s‖ := by
      dsimp only [arc]; linarith
    constructor
    · rw [hdiffEq, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal (hcontDeriv.norm.mono hsub).integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ => norm_nonneg _)]
      unfold riemannianCurveELength
      have hae : ∀ᵐ s ∂(volume.restrict (Icc a b)), s ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnull : volume ({0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hsab
        have hs01 := hsub hsab
        exact ⟨lt_of_le_of_ne hs01.1 (fun h => hs (Or.inl h.symm)),
          lt_of_le_of_ne hs01.2 (fun h => hs (Or.inr h))⟩
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with s hs
      rw [hspeedEq s hs]
    · rw [hdiffEq]
      have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (X₁ ∘ γ) (derivWithin (X₁ ∘ γ) (Icc 0 1) s) s := by
        intro s hs
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 s :=
          Icc_mem_nhds (lt_of_le_of_lt ha.1 hs.1) (lt_of_lt_of_le hs.2 hb.2)
        have hdiff : DifferentiableAt ℝ (X₁ ∘ γ) s :=
          (hXγC1.differentiableOn (by simp)).differentiableAt hmem
        simpa only [derivWithin_of_mem_nhds hmem] using hdiff.hasDerivAt
      have hintV : IntervalIntegrable (fun s => derivWithin (X₁ ∘ γ) (Icc 0 1) s) volume a b :=
        (hcontDeriv.mono hsub).intervalIntegrable_of_Icc hab
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hXγC1.continuousOn.mono hsub) hderiv hintV
      change ‖(X₁ ∘ γ) b - (X₁ ∘ γ) a‖ ≤ _
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hab
  have harc0 : arc 0 = 0 := by simp [arc]
  have harc1lt : arc 1 < D_max := by
    have h1 := (harcSeg 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one).1
    rw [harc0, sub_zero] at h1
    rw [h1] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff hDmax).mp hlen
  have harc1nn : 0 ≤ arc 1 := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  -- Subdivide `[0, 1]` into `0 = t_0 ≤ t_1 ≤ ... ≤ t_K = 1` with `arc t_k = (k / K) * arc 1`
  have hsubdiv : ∃ t : ℕ → ℝ, t 0 = 0 ∧ t K = 1 ∧
      (∀ k ≤ K, t k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k < K, t k ≤ t (k + 1)) ∧
      (∀ k ≤ K, arc (t k) = (k : ℝ) / (K : ℝ) * arc 1) := by
    have harcMono : MonotoneOn arc (Icc 0 1) := fun a ha b hb hab => by
      have h1 := (harcSeg a b ha hb hab).2
      linarith [norm_nonneg (X₁ (γ b) - X₁ (γ a))]
    have hstepEx : ∀ k < K, ∀ s ∈ Icc (0 : ℝ) 1, arc s = (k : ℝ) / (K : ℝ) * arc 1 →
        ∃ s' ∈ Icc s 1, arc s' = ((k + 1 : ℕ) : ℝ) / (K : ℝ) * arc 1 := by
      intro k hk s hs harcs
      have hval : ((k + 1 : ℕ) : ℝ) / (K : ℝ) * arc 1 ∈ Icc (arc s) (arc 1) := by
        rw [harcs]
        have hk1 : ((k + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKreal).mpr (by exact_mod_cast Nat.succ_le_of_lt hk)
        have hkk1 : (k : ℝ) / (K : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hKreal.le
        exact ⟨mul_le_mul_of_nonneg_right hkk1 harc1nn, by nlinarith⟩
      exact intermediate_value_Icc hs.2 (harcCont.mono (Icc_subset_Icc_left hs.1)) hval
    have hrec : ∀ n ≤ K, ∃ t : ℕ → ℝ, t 0 = 0 ∧
        (∀ k ≤ n, t k ∈ Icc (0 : ℝ) 1) ∧
        (∀ k < n, t k ≤ t (k + 1)) ∧
        (∀ k ≤ n, arc (t k) = (k : ℝ) / (K : ℝ) * arc 1) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨fun _ => 0, rfl, fun k hk => by rw [Nat.le_zero.mp hk]; exact left_mem_Icc.mpr zero_le_one,
          fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => by rw [Nat.le_zero.mp hk]; simp [harc0]⟩
      | succ m ih =>
        intro hmS
        obtain ⟨t, ht0, htMem, htMono, htArc⟩ := ih (Nat.le_of_succ_le hmS)
        obtain ⟨s', hs', hs'Arc⟩ := hstepEx m (Nat.lt_of_succ_le hmS) (t m) (htMem m le_rfl) (htArc m le_rfl)
        let t' : ℕ → ℝ := fun k => if k = m + 1 then s' else t k
        refine ⟨t', by simp [t', ht0], ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkm : k = m + 1
          · simp only [t', hkm, ↓reduceIte]; exact ⟨(htMem m le_rfl).1.trans hs'.1, hs'.2⟩
          · simp only [t', hkm, ↓reduceIte]; exact htMem k (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkm))
        · intro k hk
          by_cases hkm : k = m
          · subst hkm
            have hne : k ≠ k + 1 := by omega
            simp only [t', hne, ↓reduceIte]
            exact hs'.1
          · have hlt : k < m := lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
            have hne1 : k ≠ m + 1 := by omega
            have hne2 : k + 1 ≠ m + 1 := by omega
            simp only [t', hne1, hne2, ↓reduceIte]
            exact htMono k hlt
        · intro k hk
          by_cases hkm : k = m + 1
          · simp only [t', hkm, ↓reduceIte]; exact hs'Arc
          · simp only [t', hkm, ↓reduceIte]; exact htArc k (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkm))
    obtain ⟨t, ht0, htMem, htMono, htArc⟩ := hrec K le_rfl
    -- Replace `t K` by `1` (which also has `arc 1 = (K / K) * arc 1` and `t (K - 1) ≤ 1`)
    let tFinal : ℕ → ℝ := fun k => if k = K then 1 else t k
    have h0neK : (0 : ℕ) ≠ K := hKpos.ne
    refine ⟨tFinal, by simp [tFinal, h0neK, ht0], by simp [tFinal], ?_, ?_, ?_⟩
    · intro k hk
      by_cases h : k = K
      · simp [tFinal, h, zero_le_one]
      · simp [tFinal, h, htMem k hk]
    · intro k hk
      by_cases h : k + 1 = K
      · simp only [tFinal, h, ↓reduceIte, hk.ne]; exact (htMem k hk.le).2
      · simp only [tFinal, h, hk.ne, ↓reduceIte]; exact htMono k hk
    · intro k hk
      by_cases h : k = K
      · subst h; simp [tFinal, div_self hKreal.ne']
      · simp [tFinal, h, htArc k hk]
  obtain ⟨t, ht0, htK, htMem, htMono, htArc⟩ := hsubdiv
  have hγInS₁ : ∀ k ≤ K, γ (t k) ∈ S₁ := fun k hk => by
    apply hS₁cover
    have hseg := (harcSeg 0 (t k) (left_mem_Icc.mpr zero_le_one) (htMem k hk) (htMem k hk).1).1
    have hd := riemannianEDist_le_pathELength (hγC1.mono (Icc_subset_Icc_right (htMem k hk).2))
      hγ0 rfl (htMem k hk).1
    rw [← riemannianCurveELength_eq_pathELength, hseg, harc0, sub_zero, htArc k hk] at hd
    refine lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff hDmax).mpr ?_)
    have hk1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKreal).mpr (by exact_mod_cast hk)
    nlinarith
  -- Induct `k = 0, ..., K` using `cm2_lift_single_step` on constant maps over `U = univ`!
  have hind : ∀ (k : ℕ) (hk : k ≤ K),
      ∃ q₂ : M₂, ∃ hq₂ : q₂ ∈ S₂,
        riemannianEDistOf g₂ p₂ q₂ ≤
          ENNReal.ofReal ((11 / 10) * ((k : ℝ) * (D_max / (K : ℝ)) +
            2 * (k : ℝ) * (C_s ^ K * ρ₀))) ∧
        ‖coordinateToEuclidean (Y₂ q₂) - coordinateToEuclidean (Y₁ (γ (t k)))‖ ≤ C_s ^ k * ρ₀ ∧
        ∀ a ∈ ball (0 : normalReferencePlane (N₁ (γ (t k)))) (5 * r),
        ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂)) r,
          Y₁ ((G₁ (γ (t k)) (hγInS₁ k hk)).parameter a) ≠ Y₂ ((G₂ q₂ hq₂).parameter b) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨p₂, hp₂in, by rw [riemannianEDistOf_self]; exact bot_le, ?_, ?_⟩
      · rw [ht0, hγ0, pow_zero, one_mul]; exact hclose0
      · intro a ha b hb
        have hEq : γ (t 0) = p₁ := by rw [ht0, hγ0]
        have h1 : ∀ q (hq : q ∈ S₁), q = p₁ →
            ∀ a' ∈ ball (0 : normalReferencePlane (N₁ q)) (5 * r),
              Y₁ ((G₁ q hq).parameter a') ≠ Y₂ ((G₂ p₂ hp₂in).parameter b) := by
          rintro _ _ rfl; exact fun a' ha' => hdisj0 a' ha' b hb
        exact h1 (γ (t 0)) (hγInS₁ 0 (Nat.zero_le K)) hEq a ha
    | succ k ih =>
      intro hkS
      have hk : k < K := Nat.lt_of_succ_le hkS
      obtain ⟨q₂k, hq₂kIn, hq₂kDist, hq₂kClose, hq₂kDisj⟩ := ih hk.le
      have hpowLe : C_s ^ (k + 1) ≤ C_s ^ K := pow_le_pow_right₀ hCs1 hkS
      have hpowPrev : C_s ^ k ≤ C_s ^ K := pow_le_pow_right₀ hCs1 hk.le
      have hρMaxK : 120 * (C_s * (C_s ^ k * ρ₀)) ≤ r := by
        rw [show C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ by rw [pow_succ]; ring]
        have := mul_le_mul_of_nonneg_right hpowLe hρ0; linarith
      have hseg := harcSeg (t k) (t (k + 1)) (htMem k hk.le) (htMem (k + 1) hkS) (htMono k hk)
      have harcDiff : arc (t (k + 1)) - arc (t k) = arc 1 / (K : ℝ) := by
        rw [htArc (k + 1) hkS, htArc k hk.le]; push_cast; ring
      have hstepDist : riemannianEDistOf g₁ (γ (t k)) (γ (t (k + 1))) < ENNReal.ofReal (r / 80) := by
        have hd := riemannianEDist_le_pathELength
          (hγC1.mono (Icc_subset_Icc (htMem k hk.le).1 (htMem (k + 1) hkS).2)) rfl rfl (htMono k hk)
        rw [← riemannianCurveELength_eq_pathELength, hseg.1, harcDiff] at hd
        refine lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
        exact lt_trans (div_lt_div_of_pos_right harc1lt hKreal) hstepK
      have hstepX : ‖coordinateToEuclidean (Y₁ (γ (t (k + 1)))) -
          coordinateToEuclidean (Y₁ (γ (t k)))‖ ≤ D_max / (K : ℝ) := by
        have h := hseg.2
        rw [harcDiff] at h
        exact h.trans (div_le_div_of_nonneg_right harc1lt.le hKreal.le)
      have hS₂ballK : ∀ w : ℂ, w ∈ (univ : Set ℂ) →
          ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂k)) (r / 2),
            (G₂ q₂k hq₂kIn).parameter b ∈ S₂ := fun _ _ b hb => by
        apply hS₂cover
        have h2 := cm2_uniformTangentGraph_riemannianEDist_tight g₂ embedded₂ smoothY₂ isometric₂
          regular₂ perpendicular₂ (G₂ q₂k hq₂kIn) (unit₂ q₂k) hB hsmall
          (ball_subset_ball (by linarith) hb)
        have hb' : ‖b‖ < r / 2 := mem_ball_zero_iff.mp hb
        have htri := riemannianEDistOf_triangle g₂ p₂ q₂k ((G₂ q₂k hq₂kIn).parameter b)
        refine lt_of_le_of_lt (htri.trans (add_le_add hq₂kDist h2)) ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hkD : (k : ℝ) * (D_max / (K : ℝ)) ≤ D_max := by
          rw [mul_div_assoc', div_le_iff₀ hKreal]
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
          nlinarith
        have h2k : (11 / 10) * (2 * (k : ℝ) * (C_s ^ K * ρ₀)) ≤ r / 2 := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
          have hnn : 0 ≤ C_s ^ K * ρ₀ := by positivity
          nlinarith
        linarith
      obtain ⟨L_next, _, hLnIn, hLnDist, hLnClose, hLnDisj⟩ :=
        cm2_lift_single_step g₁ g₂ embedded₁ embedded₂ smoothY₁ smoothY₂ isometric₁ isometric₂
          regular₁ regular₂ minimal₁ minimal₂ continuousN₁ unit₁ unit₂ perpendicular₁ perpendicular₂
          hB hr hsmall (by positivity) hstepK.le (by positivity) hρMaxK isOpen_univ
          continuousOn_const continuousOn_const (fun _ _ => hstepDist) (fun _ _ => hstepX)
          (fun _ _ => hq₂kClose) S₁ S₂ (fun _ _ => hγInS₁ k hk.le) (fun _ _ => hγInS₁ (k + 1) hkS)
          (fun _ _ => hq₂kIn) G₁ G₂ hS₂ballK hdisjOfNotOn (fun _ _ => hq₂kDisj)
      refine ⟨L_next 0, hLnIn 0 trivial, ?_, ?_, hLnDisj 0 trivial (hLnIn 0 trivial)⟩
      · have htri := riemannianEDistOf_triangle g₂ p₂ q₂k (L_next 0)
        refine (htri.trans (add_le_add hq₂kDist (hLnDist 0 trivial))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_s ^ k * ρ₀ ≤ C_s ^ K * ρ₀ := mul_le_mul_of_nonneg_right hpowPrev hρ0
        have h2 : C_s * (C_s ^ k * ρ₀) ≤ C_s ^ K * ρ₀ := by
          rw [show C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ by rw [pow_succ]; ring]
          exact mul_le_mul_of_nonneg_right hpowLe hρ0
        push_cast
        linarith
      · have h := hLnClose 0 trivial
        rwa [show C_s * (C_s ^ k * ρ₀) = C_s ^ (k + 1) * ρ₀ by rw [pow_succ]; ring] at h
  obtain ⟨q₂, hq₂In, hq₂Dist, hq₂Close, hq₂Disj⟩ := hind K le_rfl
  have hγK : γ (t K) = q₁ := by rw [htK, hγ1]
  refine ⟨q₂, hq₂In, ?_, ?_, ?_⟩
  · refine hq₂Dist.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul : (K : ℝ) * (D_max / (K : ℝ)) = D_max := mul_div_cancel₀ D_max hKreal.ne'
    rw [hmul]; linarith
  · rwa [hγK] at hq₂Close
  · intro hq₁ a ha b hb
    have h1 : ∀ q (hq : q ∈ S₁), γ (t K) = q →
        ∀ a' ∈ ball (0 : normalReferencePlane (N₁ q)) (5 * r),
          Y₁ ((G₁ q hq).parameter a') ≠ Y₂ ((G₂ q₂ hq₂In).parameter b) := by
      rintro _ _ rfl; exact fun a' ha' => hq₂Disj a' ha' b hb
    exact h1 q₁ hq₁ hγK a ha

end CM2Cor213RadialLift
end TwoAxisHelicoid


#print axioms TwoAxisHelicoid.cm2_radial_sheet_lift
#print axioms TwoAxisHelicoid.cm2_curve_sheet_lift
