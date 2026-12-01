import TwoAxisHelicoid.PaperHarmonicCotangentDifferential
import TwoAxisHelicoid.MinimalManifoldComplexStructure

/-! Intrinsic conformal immersion and minimality on an arbitrary genuine
Riemann surface, encoded by the actual first/second coordinate derivatives.
The harmonicity needed for spin holomorphy is proved, not assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Smooth immersive conformal coordinate maps in the given surface atlas. -/
def IsConformalSurfaceImmersion (X : Y → Fin 3 → ℝ) : Prop :=
  (∀ q : Y,RegularImmersionChart X (chartAt ℂ q)) ∧
  ∀ q : Y,∀ z∈(chartAt ℂ q).target,
    ConformalCoordinateDerivatives (X ∘ (chartAt ℂ q).symm) z

/-- The actual geometric mean curvature vanishes, computed from the
first and second derivatives in each point's given coordinate chart. -/
def IsMinimalSurfaceMap (X : Y → Fin 3 → ℝ) : Prop :=
  ∀ q : Y,coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)=0

theorem minimal_conformal_surface_harmonic {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) (minimal : IsMinimalSurfaceMap X)
    (q : Y) (z : ℂ) (hz : z∈(chartAt ℂ q).target) (j : Fin 3) :
    HarmonicAt (fun w=>X ((chartAt ℂ q).symm w) j) z := by
  have hh : HarmonicAt (X ∘ (chartAt ℂ q).symm) z := by
    apply conformal_minimal_chart_harmonicAt ((hX.1 q z hz).1.of_le (by norm_num))
      (Filter.Eventually.mono ((chartAt ℂ q).open_target.mem_nhds hz) fun w hw=>hX.2 q w hw)
      (Filter.Eventually.mono ((chartAt ℂ q).open_target.mem_nhds hz) fun w hw=>(hX.1 q w hw).2)
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds hz] with w hw
    exact minimal_surface_chart_meanCurvature_zero hX.1 minimal (hX.1 q) hw
  exact hh.comp_CLM (ContinuousLinearMap.proj j)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_conformal_surface_harmonic
