import TwoAxisHelicoid.PaperActualLeafClosureCompleteness
import TwoAxisHelicoid.PaperHalfspacePlaneCover
import TwoAxisHelicoid.MinimalNonpositiveCurvature
import TwoAxisHelicoid.StableUniversalCurvatureEstimate
import TwoAxisHelicoid.CoordinateMeanCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
  (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)

/-- The actual intrinsically charted leaf is minimal in every preferred
coordinate, and its first fundamental form is isometric to the spatial
inclusion. These constructions do not require a global Gauss orientation. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_minimal_data :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    let g:=A.intrinsicLeafInducedMetric reg
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y ∧
    (∀ q (v w:TangentSpace 𝓘(ℝ,ℂ) q),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q w)=g.inner q v w) ∧
    (∀ q,RegularImmersionChart Y (chartAt ℂ q)) ∧
    ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have sm:= (A.intrinsicLeaf_position_immersion reg).1
  refine ⟨surfaceCartesianEquiv.toContinuousLinearMap.contDiff.contMDiff.comp sm,?_,
    fun q=>(A.intrinsicLeaf_chart_geometry reg _ (chart_mem_atlas ℂ q)).1,?_⟩
  · have same:coordinateToEuclidean ∘ Y=X := by
      funext q
      exact surfaceEuclidean_toCartesian (X q)
    rw [same]
    intro q v w
    rfl
  · intro q
    let e:=Classical.choose (A.intrinsicLeaf_chart_at reg q)
    obtain ⟨r,rp,rs,_,center,_,eq⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg q)
    let P:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
    have germ:(Y ∘ e.symm)=ᶠ[𝓝 0] P.position:=by
      filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw
      exact congrArg WithLp.ofLp (eq w hw)
    have within:=ball_subset_ball rs (mem_ball_self (x:=(0:ℂ)) rp)
    have met:=(conformalCoordinateDerivatives_iff_dot (P.analytic 0 within).differentiableAt).mp (P.conformal 0 within)
    change coordinateMeanCurvature (Y ∘ e.symm) (e q)=0
    rw [center,coordinateMeanCurvature_congr germ]
    exact conformal_harmonic_coordinate_mean_curvature_zero (P.harmonic 0 within) rfl met.1.symm met.2

theorem BlowdownRegularAtlas.intrinsicLeaf_sectional_nonpositive :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ q (v w:TangentSpace 𝓘(ℝ,ℂ) q),g.inner q (riemannOp (LeviCivita g) q v w w) v≤0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  obtain ⟨sm,iso,regs,zero⟩:=A.intrinsicLeaf_minimal_data reg
  exact minimal_nonpos_curv_sectional (A.intrinsicLeafInducedMetric reg) sm iso regs zero

/-- Taking arbitrarily large actual compact intrinsic balls in the
universal curvature estimate kills the full second fundamental form on
a complete stable leaf, with no ambient halfspace assumption. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_complete_stable_curvature_zero :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    DifferentialGeometry.RiemannianMetricComplete g →
    (∀ f:IntrinsicBlowdownLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun q=> -2*surfaceGaussianCurvature g q) f) →
    ∀ q:IntrinsicBlowdownLeaf A x,surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  obtain ⟨sm,iso,regs,zero⟩:=A.intrinsicLeaf_minimal_data reg
  dsimp only
  intro complete stable q
  by_contra h
  have pos:0<surfaceCurvatureScale Y q := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
  let R:=(universalStableCurvatureConstant+1)/surfaceCurvatureScale Y q
  have rp:0<R:=div_pos (by linarith only [universalStableCurvatureConstant_ge_one]) pos
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex];norm_num⟩
  have bd:=stable_immersed_universal_curvature_estimate g sm iso regs zero (A.intrinsicLeaf_sectional_nonpositive reg)
    stable q R rp (complete.closedEBall_isCompact q (2*R))
  change (universalStableCurvatureConstant+1)/surfaceCurvatureScale Y q*surfaceCurvatureScale Y q≤_ at bd
  rw [div_mul_cancel₀ _ pos.ne'] at bd
  linarith

end TwoAxisHelicoid.Paper
