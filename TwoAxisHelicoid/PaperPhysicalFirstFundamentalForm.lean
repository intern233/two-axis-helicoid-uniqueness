import TwoAxisHelicoid.PaperPhysicalDiskInteriorCurvature
import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.PlanarCoefficientMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 3000000
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- First fundamental form as a fixed smooth expression of the physical
differential of a planar parametrization. -/
def physicalBilinearForm (D:ℂ→L[ℝ]E3):ℂ→L[ℝ]ℂ→L[ℝ]ℝ:=
  (((ContinuousLinearMap.compL ℝ ℂ E3 ℝ).flip D).comp ((innerSL ℝ).comp D))

theorem physicalBilinearForm_apply (D:ℂ→L[ℝ]E3) (v w:ℂ):
    physicalBilinearForm D v w=inner ℝ (D v) (D w):=rfl

theorem physicalBilinearForm_smooth:ContDiff ℝ ∞ physicalBilinearForm:=by
  apply ContDiff.clm_comp
  · exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=ℂ→L[ℝ]E3) (F:=(E3→L[ℝ]ℝ)→L[ℝ](ℂ→L[ℝ]ℝ)) ((ContinuousLinearMap.compL ℝ ℂ E3 ℝ).flip)
  · exact contDiff_const.clm_comp contDiff_id

theorem physicalBilinearForm_positive {D:ℂ→L[ℝ]E3} (inj:Injective D) (v:ℂ) (vn:v≠0) :
    0<physicalBilinearForm D v v:=by
  rw [physicalBilinearForm_apply,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun zero=>vn (inj (zero.trans (map_zero _).symm))))

theorem PhysicalStableHeightDisk.ordinary_pullback_matches_physical_differential
    {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) {F:ℂ→cm1OpenDisk 1} {z:ℂ}
    (sm:ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) :
    pullbackMetricCoefficients Y.ordinaryMetric F z=
      physicalBilinearForm (fderiv ℝ (fun w=>Y.X (F w)) z) := by
  let X:=fun q:cm1OpenDisk 1=>Y.X q
  have sx:=euclidean_chart_restriction_smooth (cm1OpenDisk 1) Y.X Y.smooth
  have chain:=mfderiv_comp z ((sx (F z)).mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have deriv(v:ℂ):fderiv ℝ (fun w=>Y.X (F w)) z v=mvfderiv 𝓘(ℝ,ℂ) X (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v):=
    DFunLike.congr_fun chain v
  ext v w
  rw [physicalBilinearForm_apply,deriv v,deriv w]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalStableHeightDisk.ordinary_pullback_matches_physical_differential
#print axioms TwoAxisHelicoid.Paper.physicalBilinearForm_smooth
