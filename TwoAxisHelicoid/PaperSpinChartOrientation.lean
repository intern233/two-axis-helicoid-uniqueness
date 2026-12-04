import TwoAxisHelicoid.PaperSpinReferenceMarkJacobian
import TwoAxisHelicoid.PaperSpinPhysicalChartRealRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology Metric
open scoped Manifold ContDiff ComplexConjugate

theorem spinBeltramiJacobian_pos {d m : ℂ} (hd : d≠0) (hm : ‖m‖<1) :
    0<LinearMap.det (spinWirtingerLinear d (m*d)).toLinearMap := by
  rw [spin_plane_jacobian,spinWirtingerLinear_area,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,sub_pos]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  rw [norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hd) hm

theorem spinScalarJacobian_pos {d : ℂ} (hd : d≠0) :
    0 < LinearMap.det (d • (1 : SpinPlaneEnd)).toLinearMap := by
  have he : d • (1 : SpinPlaneEnd) = spinWirtingerLinear d (0*d) := by
    ext v
    simp [spinWirtingerLinear_apply]
  rw [he]
  exact spinBeltramiJacobian_pos hd (by simp)

theorem spinJacobian_inverse_pos {K : ℂ ≃L[ℝ] ℂ} (hK : 0<LinearMap.det K.toContinuousLinearMap.toLinearMap) :
    0<LinearMap.det K.symm.toContinuousLinearMap.toLinearMap := by
  let a := K.toContinuousLinearMap.toLinearMap
  let b := K.symm.toContinuousLinearMap.toLinearMap
  have c : b.comp a = LinearMap.id := by ext v; exact K.symm_apply_apply v
  have c' := congrArg LinearMap.det c
  rw [LinearMap.det_comp,LinearMap.det_id] at c'
  exact pos_of_mul_pos_left (c' ▸ zero_lt_one) hK.le

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}
variable {A : SpinMarkedSurfacePatch F} {p : ℝ} (W : SpinPhysicalChartWindow A p)

theorem SpinPhysicalChartWindow.inverse_jacobian {t : W.time} (ht : t.1∈Icc 0 1) {z : ℂ}
    (hz : z∈closedBall 0 (2*W.radius)) : 0<LinearMap.det (fderiv ℝ (W.plane t).symm z).toLinearMap := by
  let u := (W.plane t).symm z
  have hu : u∈A.src.target ∩ W.data.disk := W.inverse_valid t z hz
  let d := W.data.dz ⟨t.1,W.time_subset t.2⟩ u
  let m := spinMarkedPathCoefficient A.read (t.1,u)
  have dn : d≠0 := W.data.dz_ne _ _
  have mn : ‖m‖<1 := A.path_norm ht hu.1
  let K := spinBeltramiDerivativeEquiv dn mn
  have D : HasFDerivAt (W.plane t) K.toContinuousLinearMap u := by
    rw [spinBeltramiDerivativeEquiv_linear]
    exact spinCenteredPlaneChart_hasFDerivAt W.data.chart (W.data.beltrami _ u hu.2)
  have htD := (W.plane t).toOpenPartialHomeomorph.hasFDerivAt_symm (show z∈Set.univ from trivial) D
  change 0<LinearMap.det (fderiv ℝ (W.plane t).toOpenPartialHomeomorph.symm z).toLinearMap
  rw [htD.fderiv]
  apply spinJacobian_inverse_pos
  rw [spinBeltramiDerivativeEquiv_linear]
  exact spinBeltramiJacobian_pos dn mn

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.inverse_jacobian
