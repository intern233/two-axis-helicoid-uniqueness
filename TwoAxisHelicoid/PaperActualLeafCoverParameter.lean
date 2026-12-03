import TwoAxisHelicoid.PaperActualLeafInducedMetric
import TwoAxisHelicoid.PaperHalfspaceGlobalParameter
import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.CoordinateMeanCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- The original smoothly covered leaf carries a global harmonic conformal
plane or disk coordinate on its real plane cover. No complex atlas is
postulated on the leaf or the cover. -/
theorem BlowdownRegularAtlas.real_plane_cover_harmonic_parameter
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F →
      ∃ c:OpenPartialHomeomorph ℂ ℂ,c.source=univ ∧ (c.target=univ ∨ c.target=ball (0:ℂ) 1) ∧
        c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ ∧ HarmonicImmersionChart (IntrinsicBlowdownLeaf.cartesian A ∘ F) c := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  intro F loc
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  obtain ⟨sm,inj⟩:=A.intrinsicLeaf_position_immersion reg
  let C:=surfaceCartesianEquiv.toContinuousLinearMap
  have sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y:=C.contDiff.contMDiff.comp sm
  have iy (p:IntrinsicBlowdownLeaf A x):Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y p):=by
    change Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (C ∘ X) p)
    rw [mfderiv_comp p ((C.contDiff (n:=∞)).contMDiff.mdifferentiableAt (by simp)) ((sm p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,C.fderiv]
    exact surfaceCartesianEquiv.injective.comp (inj p)
  have sc:=sy.comp loc.contMDiff
  have ic (z:ℂ) : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (Y ∘ F) z) := by
    rw [mfderiv_comp z ((sy (F z)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))]
    have fi:= (loc.mfderivToContinuousLinearEquiv (by simp) z).injective
    exact (iy (F z)).comp fi
  have hr (p:IntrinsicBlowdownLeaf A x):RegularImmersionChart Y (chartAt ℂ p):=
    (A.intrinsicLeaf_chart_geometry reg _ (chart_mem_atlas ℂ p)).1
  have zero (p:IntrinsicBlowdownLeaf A x):coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=by
    let d:=Classical.choose (A.intrinsicLeaf_chart_at reg p)
    obtain ⟨r,rp,rs,_,center,_,eq⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg p)
    let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
    have germ:(Y ∘ d.symm)=ᶠ[𝓝 0] P.position:=by
      filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw
      exact congrArg WithLp.ofLp (eq w hw)
    have within:=ball_subset_ball rs (mem_ball_self (x:=(0:ℂ)) rp)
    have met := (conformalCoordinateDerivatives_iff_dot (P.analytic 0 within).differentiableAt).mp (P.conformal 0 within)
    change coordinateMeanCurvature (Y ∘ d.symm) (d p)=0
    rw [center,coordinateMeanCurvature_congr germ]
    exact conformal_harmonic_coordinate_mean_curvature_zero (P.harmonic 0 within) rfl met.1.symm met.2
  have hzero (z:ℂ):coordinateMeanCurvature ((Y ∘ F) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)=0:=by
    change coordinateMeanCurvature (Y ∘ F) z=0
    exact continuous_minimal_surface_parameter hr zero loc.contMDiff.continuous.continuousAt ((sc z).contDiffAt)
  have pos:PositiveSurfaceAtlas ℂ:=by
    intro z w _
    change 0<planeRealJacobian (fderiv ℝ id z)
    simp [planeRealJacobian]
  exact full_harmonic_parameter_of_minimal_topological_plane sc ic pos hzero ⟨Homeomorph.refl _⟩

end TwoAxisHelicoid.Paper
