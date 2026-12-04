import TwoAxisHelicoid.PaperIntrinsicDifferentialLipschitz
import TwoAxisHelicoid.PaperPointedProjectionDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A differential bound into the actual intrinsic metric integrates along
straight segments of the disk; completeness of the target is unnecessary. -/
theorem intrinsic_lipschitz_on_convex_of_speed
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (H : ℂ → M) {V : Set ℂ} (conv : Convex ℝ V) (C : ℝ≥0)
    (smooth : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 H z)
    (speed : ∀ z ∈ V, ∀ v : ℂ, let w := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) H z v
      Real.sqrt (g.inner (H z) w w) ≤ (C:ℝ)*‖v‖) :
    letI := intrinsicSurfaceMetric g
    LipschitzOnWith C H V := by
  let _ := intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let γ (t : ℝ) := x + t • (y-x)
  have g0 : γ 0 = x := by simp [γ]
  have g1 : γ 1 = y := by simp [γ]
  have gin {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ V := by
    have h := conv hx hy (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    have e : γ t = (1-t) • x + t • y := by
      dsimp only [γ];rw [smul_sub,sub_smul,one_smul];abel
    exact e ▸ h
  have dg (t : ℝ) : HasDerivAt γ (y-x) t := by
    have h := ((hasDerivAt_id t).smul_const (y-x)).const_add x
    simpa [γ] using h
  have sg : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have cv : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (H ∘ γ) (Icc 0 1) :=
    fun t ht => ((smooth _ (gin ht)).comp t (sg.contMDiff t)).contMDiffWithinAt
  let A : ℝ≥0 := ⟨(C:ℝ)*dist x y,by positivity⟩
  have step : ∀ t ∈ Icc (0:ℝ) 1, riemannianCurveSpeed g (H ∘ γ) t ≤ A := by
    intro t ht
    rw [riemannianCurveSpeed_comp g ((smooth _ (gin ht)).mdifferentiableAt (by simp))
      (dg t).differentiableAt]
    have de : deriv γ t = y-x := (dg t).deriv
    have s := speed _ (gin ht) (deriv γ t)
    apply s.trans
    change (C:ℝ)*‖deriv γ t‖ ≤ (C:ℝ)*dist x y
    rw [de,← dist_eq_norm y x,dist_comm]
  have len := riemannianCurveELength_le g step
  have ne : riemannianEDistOf g (H x) (H y) ≤ riemannianCurveELength g (H ∘ γ) 0 1 := by
    rw [riemannianCurveELength_eq_pathELength]
    exact Manifold.riemannianEDist_le_pathELength cv (congrArg H g0) (congrArg H g1) zero_le_one
  have bd : edist (H x) (H y) ≤ (A : ℝ≥0∞) := by
    rw [intrinsicSurfaceMetric_edist]
    exact ne.trans (by simpa using len)
  have := ENNReal.toReal_mono ENNReal.coe_ne_top bd
  change dist (H x) (H y) ≤ (A:ℝ)
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg,ENNReal.coe_toReal] using this

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_lipschitz_on_convex_of_speed
