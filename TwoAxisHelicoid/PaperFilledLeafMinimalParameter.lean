import TwoAxisHelicoid.PaperPhysicalFilledLeafStability
import TwoAxisHelicoid.PaperFilledLeafCountability
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S)
/-- The genuine filled leaf is minimal and isometric in its induced
metric, including the added points. -/
theorem BlowdownRegularAtlas.filled_leaf_minimal_data :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
    let g:=A.removableLeafInducedMetric finer regular reg
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y ∧
    (∀ q (v w:TangentSpace 𝓘(ℝ,ℂ) q),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q w)=g.inner q v w) ∧
    (∀ q,RegularImmersionChart Y (chartAt ℂ q)) ∧
    ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 := by
  let C:=A.removableLeafChartCore finer regular reg
  let _:=C.toTopologicalSpace
  let _:=C.toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  have sm:=(A.removableLeaf_position_immersion finer regular reg).1
  have data:=A.removableLeaf_chart_geometry finer regular reg
  refine ⟨surfaceCartesianEquiv.toContinuousLinearMap.contDiff.contMDiff.comp sm,?_,
    fun q=>(data _ (chart_mem_atlas ℂ q)).1,?_⟩
  · have same:coordinateToEuclidean ∘ Y=X:=funext (fun q=>surfaceEuclidean_toCartesian _)
    rw [same]
    intro q v w
    rfl
  · intro q
    let e:=chartAt ℂ q
    have hit:e q∈e.target:=e.map_source (mem_chart_source ℂ q)
    have spec:=(data e (chart_mem_atlas ℂ q)).2
    have hh: HarmonicAt (Y ∘ e.symm) (e q):=by
      exact (harmonicAt_comp_CLE_iff surfaceCartesianEquiv.symm).mp (physical_geometry_of_harmonic_immersion_chart e spec hit).1
    have met:=(conformalCoordinateDerivatives_iff_dot (hh.1.differentiableAt (by norm_num))).mp (spec _ hit).2.1
    exact conformal_harmonic_coordinate_mean_curvature_zero hh rfl met.1.symm met.2

/-- Any full smooth real plane parameter into the filled leaf admits
one actual harmonic conformal disk or plane coordinate. -/
theorem BlowdownRegularAtlas.filled_real_plane_harmonic_parameter :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    ∀ F:ℂ→RemovableLeafPoint (A.leaf x) S, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F →
      ∃ c:OpenPartialHomeomorph ℂ ℂ,c.source=univ ∧ (c.target=univ ∨ c.target=ball (0:ℂ) 1) ∧
        c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ ∧ HarmonicImmersionChart (RemovableLeafPoint.cartesian ∘ F) c := by
  let C:=A.removableLeafChartCore finer regular reg
  let _:=C.toTopologicalSpace
  let _:=C.toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  intro F loc
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  obtain ⟨sm,inj⟩:=A.removableLeaf_position_immersion finer regular reg
  let D:=surfaceCartesianEquiv.toContinuousLinearMap
  have sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y:=D.contDiff.contMDiff.comp sm
  have iy (p:RemovableLeafPoint (A.leaf x) S):Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) Y p):=by
    change Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (D ∘ X) p)
    rw [mfderiv_comp p ((D.contDiff (n:=∞)).contMDiff.mdifferentiableAt (by simp)) ((sm p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,D.fderiv]
    exact surfaceCartesianEquiv.injective.comp (inj p)
  have sc:=sy.comp loc.contMDiff
  have ic (z:ℂ) : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) (Y ∘ F) z) := by
    rw [mfderiv_comp z ((sy (F z)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))]
    have fi:= (loc.mfderivToContinuousLinearEquiv (by simp) z).injective
    exact (iy (F z)).comp fi
  obtain ⟨_,_,hr,zero⟩:=A.filled_leaf_minimal_data finer regular reg
  have hzero (z:ℂ):coordinateMeanCurvature ((Y ∘ F) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)=0:=by
    change coordinateMeanCurvature (Y ∘ F) z=0
    exact continuous_minimal_surface_parameter hr zero loc.contMDiff.continuous.continuousAt ((sc z).contDiffAt)
  have pos:PositiveSurfaceAtlas ℂ:=by
    intro z w _
    change 0<planeRealJacobian (fderiv ℝ id z)
    simp [planeRealJacobian]
  exact full_harmonic_parameter_of_minimal_topological_plane sc ic pos hzero ⟨Homeomorph.refl _⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_minimal_data
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_real_plane_harmonic_parameter
