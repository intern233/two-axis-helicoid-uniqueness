import TwoAxisHelicoid.PaperActualPhysicalGaussPatchJets
import TwoAxisHelicoid.FiniteExponentialMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

def physicalGaussHeightDensity (a:ℝ) (T:E3→L[ℝ]ℝ) (q:ℂ×E3):ℝ:=
  ((1+normSq q.1)/(2*a*T q.2))^2

theorem physicalGaussHeightDensity_smooth {a:ℝ} (ap:0<a) (T:E3→L[ℝ]ℝ) :
    ContDiffOn ℝ ∞ (physicalGaussHeightDensity a T) {q:ℂ×E3|0<T q.2} := by
  intro q hq
  have num:ContDiffAt ℝ ∞ (fun q:ℂ×E3=>1+normSq q.1) q:=by
    have re:ContDiffAt ℝ ∞ (fun x:ℂ×E3=>x.1.re) q:=reCLM.contDiff.contDiffAt.comp q contDiffAt_fst
    have im:ContDiffAt ℝ ∞ (fun x:ℂ×E3=>x.1.im) q:=imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
    exact contDiffAt_const.add ((re.mul re).add (im.mul im))
  have den:ContDiffAt ℝ ∞ (fun q:ℂ×E3=>2*a*T q.2) q:=by fun_prop
  have nz:2*a*T q.2≠0:=mul_ne_zero (mul_ne_zero (by norm_num) ap.ne') (show 0<T q.2 from hq).ne'
  exact ((num.div den nz).pow 2).contDiffWithinAt

theorem actual_height_metric_in_physical_gauss_chart
    {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) {F:ℂ→cm1OpenDisk 1}
    {a:ℝ} (ap:0<a) (P:PhysicalGaussPatch a) (physical:P.W=fun z=>Y.X (F z)) {z:ℂ}
    (loc:IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) (inside:z∈ball 0 (1/4096)) :
    ∀ v w:ℂ,pullbackMetricCoefficients Y.heightMetric F z v w=
      physicalGaussHeightDensity a T (P.G z,P.W z)*inner ℝ v w := by
  let b:=pullbackMetricCoefficients Y.heightMetric F z
  let X:=fun q:cm1OpenDisk 1=>Y.X q
  let h:=T (P.W z)
  let d:=physicalGaussHeightDensity a T (P.G z,P.W z)
  have hp:0<h:=by change 0<T (P.W z);rw [physical];exact Y.positive _ (F z).2
  have sx:=euclidean_chart_restriction_smooth (cm1OpenDisk 1) Y.X Y.smooth
  have chain:=mfderiv_comp z ((sx (F z)).mdifferentiableAt (by simp)) (loc.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have diag(v:ℂ):b v v=d*‖v‖^2:=by
    let v':=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v
    have hc:fderiv ℝ P.W z v=mvfderiv 𝓘(ℝ,ℂ) X (F z) v':=by
      rw [physical];exact DFunLike.congr_fun chain v
    have vs:=Y.speed (F z) v'
    change Real.sqrt (b v v)=‖mvfderiv 𝓘(ℝ,ℂ) X (F z) v'‖/T (Y.X (F z)) at vs
    have ph:P.W z=Y.X (F z):=congrFun physical z
    rw [←hc,←ph,P.physical_speed ap inside] at vs
    have sq:=congrArg (fun x:ℝ=>x^2) vs
    change (Real.sqrt (b v v))^2=_ at sq
    have nn:0≤b v v:=by
      change 0≤Y.heightMetric.inner (F z) v' v'
      by_cases zero:v'=0
      · simp only [zero,map_zero,le_refl]
      · exact (Y.heightMetric.pos (F z) v' zero).le
    rw [Real.sq_sqrt nn] at sq
    apply sq.trans
    dsimp only [d,physicalGaussHeightDensity,Prod.fst,Prod.snd]
    ring
  intro u v
  have vv:=diag (u+v)
  change b u v=d*inner ℝ u v
  have symm:b v u=b u v:=Y.heightMetric.symm _ _ _
  simp only [map_add, _root_.add_apply,norm_add_sq_real] at vv
  linarith only [vv,diag u,diag v,symm]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_height_metric_in_physical_gauss_chart
