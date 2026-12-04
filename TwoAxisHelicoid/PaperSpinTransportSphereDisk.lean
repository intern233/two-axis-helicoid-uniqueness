import TwoAxisHelicoid.PaperSpinTwoSphericalPieces
import Mathlib.Analysis.Complex.OperatorNorm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold ComplexConjugate
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "PP" => PartialDiffeomorph Rp Rp SpinRiemannSphere ℂ ∞

def spinPlaneRealConj:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ where
  toEquiv:=Complex.conjCLE.toEquiv
  contMDiff_toFun:=Complex.conjCLE.contDiff.contMDiff
  contMDiff_invFun:=Complex.conjCLE.contDiff.contMDiff

theorem spinPlaneDet_comp {X Y Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {f:X→Y} {g:Y→Z} (x:X) (dg:MDifferentiableAt Rp Rp g (f x)) (df:MDifferentiableAt Rp Rp f x):
    LinearMap.det (mfderiv Rp Rp (g ∘ f) x).toLinearMap=
      LinearMap.det (mfderiv Rp Rp g (f x)).toLinearMap*LinearMap.det (mfderiv Rp Rp f x).toLinearMap:=by
  rw [mfderiv_comp x dg df];exact LinearMap.det_comp .. 

theorem spinPlaneRealConj_det:LinearMap.det (mfderiv Rp Rp (spinPlaneRealConj:ℂ→ℂ) 0).toLinearMap= -1:=by
  rw [mfderiv_eq_fderiv]
  change LinearMap.det (fderiv ℝ (Complex.conjCLE:ℂ→ℂ) (0:ℂ)).toLinearMap= -1
  rw [show fderiv ℝ (Complex.conjCLE:ℂ→ℂ) 0=Complex.conjCLE.toContinuousLinearMap from Complex.conjCLE.toContinuousLinearMap.fderiv]
  exact Complex.det_conjLIE

theorem spin_sphere_disk_transport (F:SpinSphereDiffeomorphism) (C:SpinParamDisk SpinRiemannSphere):
    ∃D:SpinParamDisk SpinRiemannSphere,D.radius=C.radius ∧
      ((∀z:ℂ,D.chart.symm z=F (C.chart.symm z)) ∨ (∀z:ℂ,D.chart.symm z=F (C.chart.symm (conj z)))):=by
  let P:PP:=F.symm.toPartialDiffeomorph.trans C.chart
  have all {z:ℂ} (h:z∈C.chart.target):z∈P.target:=⟨h,mem_univ _⟩
  have df:=C.inverse_smooth C.zero_target
  have dg:=F.contMDiff.contMDiffAt (x:=C.chart.symm 0)
  have prod:LinearMap.det (mfderiv Rp Rp P.symm 0).toLinearMap=
      LinearMap.det (mfderiv Rp Rp F C.center).toLinearMap * LinearMap.det (mfderiv Rp Rp C.chart.symm 0).toLinearMap:=
    spinPlaneDet_comp (f:=C.chart.symm) (g:=F) 0 (dg.mdifferentiableAt (by simp)) (df.mdifferentiableAt (by simp))
  rcases spinMark_orientation_constant F with plus|minus
  · have pos:=prod ▸ mul_pos (plus C.center) C.orientation
    exact ⟨⟨P,C.radius,C.radius_pos,fun _ h=>all (C.domain h),pos⟩,rfl,Or.inl (fun _=>rfl)⟩
  · let Q:=P.trans spinPlaneRealConj.toPartialDiffeomorph
    have neg:LinearMap.det (mfderiv Rp Rp P.symm 0).toLinearMap<0:=by rw [prod];exact mul_neg_of_neg_of_pos (minus C.center) C.orientation
    have hzero:spinPlaneRealConj (0:ℂ)=0:=Complex.conj_ofReal (0:ℝ)
    have du:=((P.symm.contMDiffOn_toFun _ (all C.zero_target)).contMDiffAt (P.open_target.mem_nhds (all C.zero_target))).mdifferentiableAt (by simp)
    have du':MDifferentiableAt Rp Rp P.symm (spinPlaneRealConj 0):=by rw [hzero];exact du
    have qq:=spinPlaneDet_comp (f:=spinPlaneRealConj) (g:=P.symm) (0:ℂ) du' (spinPlaneRealConj.contMDiff.mdifferentiable (by simp) _)
    rw [hzero,spinPlaneRealConj_det] at qq
    have pos:0<LinearMap.det (mfderiv Rp Rp Q.symm 0).toLinearMap:=by
      change 0<LinearMap.det (mfderiv Rp Rp (P.symm ∘ spinPlaneRealConj) 0).toLinearMap
      rw [qq];linarith
    refine ⟨⟨Q,C.radius,C.radius_pos,?_,pos⟩,rfl,Or.inr (fun _=>rfl)⟩
    intro z hz
    refine ⟨mem_univ _,all (C.domain ?_)⟩
    change conj z∈closedBall (0:ℂ) C.radius
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj] using hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_sphere_disk_transport
