import TwoAxisHelicoid.PaperEveryGenuineMinimalHeightGraphInAThinDiskHasAUniformOriginalSlopeBoundWithoutAnyInitialSlopeControl
import TwoAxisHelicoid.PaperTrueOriginalUnitNormalAndShortPhysicalPathsTransportThroughTheActualCenteredDiskFrames
import TwoAxisHelicoid.TransversePhysicalGraphRegularity
import TwoAxisHelicoid.EmbeddedMinimalParametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- A continuous transverse material section in actual Cartesian
coordinates is a smooth scalar minimal graph. Neither smoothness of the
section nor the scalar equation is assumed. -/
theorem a_continuous_transverse_material_cartesian_sheet_of_an_embedded_minimal_immersion_is_a_classical_minimal_graph
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Z:M→Fin 3→ℝ}
    (embedded:IsEmbedding Z)(regular:∀q,RegularImmersionChart Z (chartAt ℂ q))
    (minimal:∀q,coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {p:ℂ→M}{u:ℂ→ℝ}{z:ℂ}{N:E3}(normal:TubeUnitNormalAt Z (p z) N)(trans:N 2≠0)
    (cp:ContinuousAt p z)(cu:ContinuousAt u z)
    (represented:(Z ∘ p)=ᶠ[𝓝 z] euclideanGraph u) :
    ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z:=by
  obtain ⟨_,e,reg,src,perp⟩:=normal
  let g:=e ∘ p
  let Y:=coordinateToEuclidean ∘ (Z ∘ e.symm)
  let E:=coordinateToEuclidean (![0,0,1]:Fin 3→ℝ)
  let B:=fun w:ℂ=>coordinateToEuclidean (![w.re,w.im,0]:Fin 3→ℝ)
  have tgt:g z∈e.target:=e.map_source src
  have back:e.symm (g z)=p z:=e.left_inv src
  have cg:ContinuousAt g z:=(e.continuousAt src).comp cp
  have same:(Z ∘ e.symm) ∘ g =ᶠ[𝓝 z] Z ∘ p:=by
    filter_upwards [cp (e.open_source.mem_nhds src)] with w hw
    exact congrArg Z (e.left_inv hw)
  have basis:ContDiffAt ℝ ∞ B z:=by
    apply coordinateToEuclidean.contDiff.contDiffAt.comp z
    apply contDiffAt_pi.mpr
    intro j;fin_cases j
    · exact Complex.reCLM.contDiff.contDiffAt
    · exact Complex.imCLM.contDiff.contDiffAt
    · exact contDiffAt_const
  have gs:(Y ∘ g)=ᶠ[𝓝 z] fun w:ℂ=>B w+u w • E:=by
    filter_upwards [same,represented] with w eq h
    change coordinateToEuclidean (((Z ∘ e.symm) ∘ g) w)=_
    rw [eq,h]
    dsimp only [B,E];rw [←map_smul,←map_add]
    apply congrArg coordinateToEuclidean
    ext i;fin_cases i <;> simp [euclideanGraph]
  have angle:inner ℝ E N≠0:=by
    have id:N=coordinateToEuclidean (surfaceCartesianEquiv N):=(surfaceEuclidean_toCartesian _).symm
    have direction:inner ℝ E N=N 2:=by
      calc _=inner ℝ E (coordinateToEuclidean (surfaceCartesianEquiv N)):=congrArg (fun x=>inner ℝ E x) id
           _=_:=by rw [show inner ℝ E (coordinateToEuclidean (surfaceCartesianEquiv N))=(![0,0,1]:Fin 3→ℝ) ⬝ᵥ surfaceCartesianEquiv N from tube_coordinate_dot _ _];simp [dotProduct,Fin.sum_univ_three];rfl
    rwa [direction]
  obtain ⟨_,sh,_,_⟩:=continuous_transverse_normal_graph_regular (X:=B) (N:=fun _=>E) (Y:=Y) (g:=g) (u:=u) (n:=∞) (by simp)
    basis contDiffAt_const (tube_chart_position_contDiffAt reg tgt) (tube_chart_position_injective reg tgt)
    (m:=N) (fun v=>(real_inner_comm _ _).trans (perp v)) angle cu cg gs
  have us:=euclideanGraph_contDiffAt sh
  have curvature:=embedded_minimal_surface_parameter embedded regular minimal (us.congr_of_eventuallyEq represented)
  rw [coordinateMeanCurvature_congr represented] at curvature
  exact ⟨sh,(euclideanGraph_zero_mean_curvature_iff (sh.of_le (by simp))).mp curvature⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_transverse_material_cartesian_sheet_of_an_embedded_minimal_immersion_is_a_classical_minimal_graph

