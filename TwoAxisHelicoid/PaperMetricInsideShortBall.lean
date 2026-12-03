import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths
import TwoAxisHelicoid.NormalIntrinsicBallCovering
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Bundle MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M]

/-- Extended length measured by a specified smooth metric, with no ambient
metric instance left implicit. -/
def specifiedPathELength (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f:ℝ→M) (t:ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength 𝓘(ℝ,ℂ) f 0 t

omit [T2Space M] [PreconnectedSpace M] in
theorem specifiedPathELength_formula (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f:ℝ→M) (t:ℝ) :
    specifiedPathELength g f t=
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (Real.sqrt (g.inner (f u)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) f u (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) f u (1:ℝ)))) := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  rw [specifiedPathELength,Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro u
  rw [←ofReal_norm,norm_eq_sqrt_real_inner]
  rfl

omit [T2Space M] [PreconnectedSpace M] in
theorem specifiedPathELength_comparison (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f:ℝ→M)
    {C:ℝ} (nonneg:0≤C)
    (bound:∀ t∈Icc (0:ℝ) 1,∀ v:TangentSpace 𝓘(ℝ,ℂ) (f t),
      Real.sqrt (k.inner (f t) v v)≤C*Real.sqrt (g.inner (f t) v v)) :
    specifiedPathELength k f 1≤ENNReal.ofReal C*specifiedPathELength g f 1 := by
  rw [specifiedPathELength_formula,specifiedPathELength_formula,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  rw [←ENNReal.ofReal_mul nonneg]
  exact ENNReal.ofReal_le_ofReal (bound t ht _)

omit [T2Space M] [PreconnectedSpace M] in
/-- Compare distances on a ball by comparing the metrics only on that
ball. Connectedness and the length-distance definition provide a path
staying in the ball; no global upper bound on the second metric is used. -/
theorem metric_compares_inside_short_ball (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (p q:M) {B C:ℝ} (Cpos:0≤C) (short:riemannianEDistOf g p q<ENNReal.ofReal B)
    (bound:∀ u,riemannianEDistOf g p u<ENNReal.ofReal B → ∀ v:TangentSpace 𝓘(ℝ,ℂ) u,
      Real.sqrt (k.inner u v v)≤C*Real.sqrt (g.inner u v v)) :
    riemannianEDistOf k p q≤ENNReal.ofReal (C*B) := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨f,f0,f1,sm,len⟩:=Manifold.exists_lt_of_riemannianEDist_lt
    (show Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q<ENNReal.ofReal B from short)
  have tube (t:ℝ) (ht:t∈Icc (0:ℝ) 1):riemannianEDistOf g p (f t)<ENNReal.ofReal B:=by
    have d:=Manifold.riemannianEDist_le_pathELength (sm.mono (Icc_subset_Icc_right ht.2)) f0 rfl ht.1
    exact (d.trans (Manifold.pathELength_mono (I:=𝓘(ℝ,ℂ)) (γ:=f) le_rfl ht.2)).trans_lt len
  have compare:=specifiedPathELength_comparison g k f Cpos (fun t ht=>bound (f t) (tube t ht))
  have boundLen:specifiedPathELength k f 1≤ENNReal.ofReal (C*B):=by
    rw [ENNReal.ofReal_mul Cpos]
    exact compare.trans (mul_le_mul_of_nonneg_left len.le bot_le)
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨k.toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength sm f0 f1 zero_le_one).trans boundLen

end TwoAxisHelicoid.Paper
