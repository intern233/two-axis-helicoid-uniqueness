import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.ConformalJacobiFrame
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Matrix Topology Metric
open scoped Topology ContDiff Manifold

/-- The slopes and levels at which a tilted height has a critical point in
an immersed chart are parametrized by two chart coordinates and one normal
coefficient. The fourth coordinate records the actual critical value. -/
def physicalCriticalTilt {Y:ℂ→Fin 3→ℝ} (f:ℂ→ℝ) (p:ℂ×ℝ) : (Fin 3→ℝ)×ℝ :=
  let A:=planePartial 1 Y p.1
  let B:=planePartial I Y p.1
  let g:=A ⬝ᵥ A
  let v:=(-planePartial 1 f p.1/g) • A + (-planePartial I f p.1/g) • B + p.2 • harmonicChartNormal Y p.1
  (v,f p.1+v ⬝ᵥ Y p.1)

theorem physical_critical_tilt_parametrizes {Y:ℂ→Fin 3→ℝ} {f:ℂ→ℝ} {z:ℂ}
    (ay:AnalyticAt ℝ Y z) (con:ConformalCoordinateDerivatives Y z) (inj:Injective (fderiv ℝ Y z))
    (v:Fin 3→ℝ) (critical:∀ e:ℂ,planePartial e f z+v ⬝ᵥ planePartial e Y z=0) :
    ∃ h:ℝ,physicalCriticalTilt (Y:=Y) f (z,h)=(v,f z+v ⬝ᵥ Y z) := by
  let A:=planePartial 1 Y z
  let B:=planePartial I Y z
  let n:=harmonicChartNormal Y z
  let g:=A ⬝ᵥ A
  obtain ⟨_,gp,equal,ab,_,nn,na,nb⟩:=harmonicChartNormal_data ay con inj
  change 0<g at gp
  change g=B ⬝ᵥ B at equal
  change A ⬝ᵥ B=0 at ab
  change n ⬝ᵥ n=1 at nn
  change n ⬝ᵥ A=0 at na
  change n ⬝ᵥ B=0 at nb
  let t:=n ⬝ᵥ v
  let u:=(-planePartial 1 f z/g) • A+(-planePartial I f z/g) • B+t • n
  have ba:B ⬝ᵥ A=0:=(dotProduct_comm _ _).trans ab
  have an:A ⬝ᵥ n=0:=(dotProduct_comm _ _).trans na
  have bn:B ⬝ᵥ n=0:=(dotProduct_comm _ _).trans nb
  have one:=critical 1
  have im:=critical I
  change _+v ⬝ᵥ A=0 at one
  change _+v ⬝ᵥ B=0 at im
  have eq:u=v:=by
    apply sub_eq_zero.mp
    apply conformal_triple_orthogonal_zero gp rfl equal.symm ab nn na nb
    · simp only [u,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,ab,an,mul_zero,add_zero]
      change -planePartial 1 f z/g*g-A ⬝ᵥ v=0
      rw [div_mul_cancel₀ _ gp.ne',dotProduct_comm A v];linarith only [one]
    · simp only [u,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,ba,bn,equal.symm,mul_zero,zero_add,add_zero]
      rw [div_mul_cancel₀ _ gp.ne',dotProduct_comm B v];linarith only [im]
    · simp only [u,t,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,na,nb,nn,mul_zero,mul_one,zero_add,sub_self]
  exact ⟨t,congrArg (fun w=> (w,f z+w ⬝ᵥ Y z)) eq⟩

/-- A chartwise countable family of differentiable three-parameter exceptional
sets cannot contain an open set of the four-dimensional slope-level space. -/
theorem dense_regular_tilt_of_chart_parameters {ι:Type*} [Countable ι]
    (F:ι→ℂ×ℝ→(Fin 3→ℝ)×ℝ) (D:ι→Set (ℂ×ℝ))
    (df:∀ i,DifferentiableOn ℝ (F i) (D i)) :
    Dense (⋃ i,F i '' D i)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  have bd:∀ i,dimH (F i '' D i)≤3:=fun i=>(df i).dimH_image_le.trans (by
    calc
      dimH (D i)≤dimH (univ:Set (ℂ×ℝ)):=dimH_mono (subset_univ _)
      _ = _ := by rw [Real.dimH_univ_eq_finrank,Module.finrank_prod];norm_num)
  have total:(⨆ i,dimH (F i '' D i))≤3:=iSup_le bd
  apply total.trans_lt
  rw [Module.finrank_prod]
  norm_num

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_critical_tilt_parametrizes
#print axioms TwoAxisHelicoid.Paper.dense_regular_tilt_of_chart_parameters
