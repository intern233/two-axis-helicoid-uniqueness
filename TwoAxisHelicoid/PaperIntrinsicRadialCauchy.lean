import TwoAxisHelicoid.PaperRadialObservableDistance
import TwoAxisHelicoid.PaperCauchyRadialCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem intrinsic_radial_coordinates_lipschitz {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (g.inner q v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    :
    letI:=intrinsicSurfaceMetric g
    LipschitzWith 1 (fun q=>Real.log ‖X q‖) ∧
      LipschitzWith 1 (fun q=>(1/2:ℝ) • (‖X q‖⁻¹ • X q)) := by
  let _:=intrinsicSurfaceMetric g
  let R:=fun y:E3=>Real.log ‖y‖
  let D:=fun y:E3=>(1/2:ℝ) • (‖y‖⁻¹ • y)
  have sr (y:E3) (hy:y≠0) : ContDiffAt ℝ 1 R y :=
    (contDiffAt_id.norm ℝ hy).log (norm_ne_zero_iff.mpr hy)
  have sd (y:E3) (hy:y≠0) : ContDiffAt ℝ 1 D y := by
    change ContDiffAt ℝ 1 (fun w:E3=>(1/2:ℝ) • (‖w‖⁻¹ • w)) y
    exact (contDiffAt_const (c:=(1/2:ℝ))).smul (((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)
  have ang (y:E3) (hy:y≠0) (v:E3) : ‖fderiv ℝ D y v‖≤‖v‖/‖y‖ := by
    have a:=radial_log_direction_differentials hy v
    let U:=fun w:E3=>‖w‖⁻¹ • w
    have diff : DifferentiableAt ℝ U y :=
      (((contDiffAt_id (𝕜:=ℝ) (n:=1)).norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).differentiableAt one_ne_zero
        |>.smul (differentiableAt_id)
    have eq : fderiv ℝ D y v=(1/2:ℝ) • (fderiv ℝ U y v) :=
      congrArg (fun T:E3→L[ℝ]E3=>T v) (diff.hasFDerivAt.const_smul (1/2:ℝ)).fderiv
    rw [eq,norm_smul,Real.norm_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
    dsimp only [U]
    linarith only [a.2]
  have lr : LipschitzWith 1 (R ∘ X) := by
    intro p q
    simpa only [Function.comp_apply,ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using
      (observable_edist_le_radial_riemannian g sx away speed sr
        (fun _ hy v=>(radial_log_direction_differentials hy v).1) p q)
  have ld : LipschitzWith 1 (D ∘ X) := by
    intro p q
    simpa only [Function.comp_apply,ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using
      (observable_edist_le_radial_riemannian g sx away speed sd ang p q)
  exact ⟨lr,ld⟩

/-- A Cauchy sequence for the ordinary intrinsic distance of the
rescaled metric has a single nonzero ambient limit. There is no
ambient properness assumption on the immersed manifold. -/
theorem intrinsic_radial_cauchy_converges_spatially {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (g.inner q v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    (u:ℕ→M) :
    letI:=intrinsicSurfaceMetric g
    CauchySeq u → ∃ y:E3,y≠0 ∧ Tendsto (X ∘ u) atTop (𝓝 y) := by
  let _:=intrinsicSurfaceMetric g
  intro cauchy
  obtain ⟨lr,ld⟩ := intrinsic_radial_coordinates_lipschitz g sx away speed
  exact cauchy_radial_coordinates_converge_in_punctured_space (fun n=>away (u n))
    (lr.uniformContinuous.comp_cauchySeq cauchy) (ld.uniformContinuous.comp_cauchySeq cauchy)

end TwoAxisHelicoid.Paper
