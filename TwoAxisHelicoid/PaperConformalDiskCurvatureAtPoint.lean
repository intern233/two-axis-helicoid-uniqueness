import TwoAxisHelicoid.PaperConformalPhysicalFrameExpansion
import TwoAxisHelicoid.PaperActualConformalDiskCurvatureGeometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology ContDiff RealInnerProductSpace
/-- The actual principal curvature of an immersed open disk, expressed
by its two physical normal jets in the given conformal coordinate. -/
theorem actual_disk_curvature_of_physical_conformal_jets (Z:ℂ→E3)(p:cm1OpenDisk 1)
    (smooth:ContDiffAt ℝ ∞ Z p)(g:ℝ)(gp:0<g)
    (aa:inner ℝ (fderiv ℝ Z p 1) (fderiv ℝ Z p 1)=g)
    (bb:inner ℝ (fderiv ℝ Z p I) (fderiv ℝ Z p I)=g)
    (ab:inner ℝ (fderiv ℝ Z p 1) (fderiv ℝ Z p I)=0)
    (harm:fderiv ℝ (fderiv ℝ Z) p I I= -fderiv ℝ (fderiv ℝ Z) p 1 1):
    let N:=coordinateToEuclidean (unitCrossNormal (surfaceCartesianEquiv (fderiv ℝ Z p 1)) (surfaceCartesianEquiv (fderiv ℝ Z p I)))
    surfaceCurvatureScale (physicalDiskCartesian Z) p =
      Real.sqrt ((inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 1) N)^2+(inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 I) N)^2)/g:=by
  intro N
  let X:=surfaceCartesianEquiv ∘ Z
  let Y:=physicalDiskCartesian Z ∘ (chartAt ℂ p).symm
  have eq:Y=ᶠ[𝓝 (p:ℂ)] X:=open_surface_chart_germ (cm1OpenDisk 1) p X ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
  have dx(v:ℂ):fderiv ℝ Y p v=surfaceCartesianEquiv (fderiv ℝ Z p v):=by
    rw [eq.fderiv_eq,(surfaceCartesianEquiv.hasFDerivAt.comp (p:ℂ) (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv];rfl
  have step:=surfaceCartesianEquiv.toContinuousLinearMap.iteratedFDeriv_comp_left smooth (i:=2) (by simp)
  have d2(v w:ℂ):iteratedFDeriv ℝ 2 Y p ![v,w]=surfaceCartesianEquiv (fderiv ℝ (fderiv ℝ Z) p v w):=by
    have equal:iteratedFDeriv ℝ 2 Y p ![v,w]=iteratedFDeriv ℝ 2 X p ![v,w]:=by
      simp only [iteratedFDeriv_two_apply,eq.fderiv.fderiv_eq]
    rw [equal]
    change iteratedFDeriv ℝ 2 (surfaceCartesianEquiv.toContinuousLinearMap ∘ Z) p ![v,w]=_
    rw [step]
    change surfaceCartesianEquiv (iteratedFDeriv ℝ 2 Z p ![v,w])=_
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have normal:unitCrossNormal (fderiv ℝ Y p 1) (fderiv ℝ Y p I)=surfaceCartesianEquiv N:=by
    rw [dx,dx];exact (surfaceCartesian_toEuclidean _).symm
  have form(v w:ℂ):chartScalarSecondFundamentalForm Y p v w=inner ℝ (fderiv ℝ (fderiv ℝ Z) p v w) N:=by
    unfold chartScalarSecondFundamentalForm
    rw [d2,normal,physical_cartesian_dot]
  change Real.sqrt (-chartGaussianCurvature Y (p:ℂ))=_
  unfold chartGaussianCurvature
  dsimp only
  rw [form,form,form,dx,dx,physical_cartesian_dot,physical_cartesian_dot,physical_cartesian_dot,
    aa,ab,bb,harm,inner_neg_left,zero_pow (by norm_num : 2≠0),sub_zero]
  rw [←neg_div]
  rw [show -(inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 1) N * (-inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 1) N)-
      inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 I) N ^2)/(g*g)=
      ((inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 1) N)^2+(inner ℝ (fderiv ℝ (fderiv ℝ Z) p 1 I) N)^2)/g^2 by ring]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq gp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_disk_curvature_of_physical_conformal_jets
