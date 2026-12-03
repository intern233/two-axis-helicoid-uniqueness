import TwoAxisHelicoid.PaperCKMRLogRadiusAlgebra
import Mathlib.Analysis.Complex.Harmonic.Analytic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- The CKMR radial numerator in an unrestricted conformal chart, including
critical points of height. -/
theorem conformal_radial_numerator_height_energy (x y a b c d t s : ℝ)
    (eqLen : a^2+b^2+t^2=c^2+d^2+s^2) (orth : a*c+b*d+t*s=0) :
    2*(x^2+y^2)*(a^2+b^2+c^2+d^2)-4*((x*a+y*b)^2+(x*c+y*d)^2)
      ≤2*(x^2+y^2)*(t^2+s^2) := by
  let A := a^2+c^2-b^2-d^2
  let B := 2*(a*b+c*d)
  let P := y^2-x^2
  let Q := -2*x*y
  have av : A^2+B^2=(t^2+s^2)^2 := by
    have identity : A^2+B^2=(c^2+d^2-(a^2+b^2))^2+4*(a*c+b*d)^2 := by dsimp [A,B];ring
    rw [identity,show c^2+d^2-(a^2+b^2)=t^2-s^2 by linarith,
      show a*c+b*d= -(t*s) by linarith]
    ring
  have pq : P^2+Q^2=(x^2+y^2)^2 := by dsimp [P,Q];ring
  have circle : (P*A+Q*B)^2+(P*B-Q*A)^2=((x^2+y^2)*(t^2+s^2))^2 := by
    calc
      _ = (P^2+Q^2)*(A^2+B^2) := by ring
      _ = _ := by rw [av,pq]; ring
  have sqle : (P*A+Q*B)^2 ≤ ((x^2+y^2)*(t^2+s^2))^2 := by
    linarith only [circle,sq_nonneg (P*B-Q*A)]
  have bound := sq_le_sq.mp sqle
  rw [abs_of_nonneg (by positivity : 0≤(x^2+y^2)*(t^2+s^2))] at bound
  have estimate := (le_abs_self (P*A+Q*B)).trans bound
  have lhs : 2*(x^2+y^2)*(a^2+b^2+c^2+d^2)-4*((x*a+y*b)^2+(x*c+y*d)^2)
      =2*(P*A+Q*B) := by dsimp [A,B,P,Q];ring
  rw [lhs]
  linarith

/-- The logarithmic radial exhaustion is superharmonic across horizontal
tangent planes, including branch points of the height coordinate. -/
theorem conformal_ckmr_laplacian_le_neg_height_energy {x y h : ℂ → ℝ} {z : ℂ}
    (hx : HarmonicAt x z) (hy : HarmonicAt y z) (hh : HarmonicAt h z)
    (eqLen : (planePartial 1 x z)^2+(planePartial 1 y z)^2+(planePartial 1 h z)^2 =
      (planePartial I x z)^2+(planePartial I y z)^2+(planePartial I h z)^2)
    (orth : (planePartial 1 x z)*(planePartial I x z)+(planePartial 1 y z)*(planePartial I y z)+
      (planePartial 1 h z)*(planePartial I h z)=0) (outside : 1≤x z*x z+y z*y z) :
    let F := fun w => Real.log (x w*x w+y w*y w)-2*(h w*h w)
    AnalyticAt ℝ F z ∧ (Δ F) z≤ -2*((planePartial 1 h z)^2+(planePartial I h z)^2) := by
  let d := fun w => x w*x w+y w*y w
  let E := (planePartial 1 h z)^2+(planePartial I h z)^2
  have posE : 0≤E := by dsimp [E]; positivity
  have ax := _root_.HarmonicAt.analyticAt hx
  have ay := _root_.HarmonicAt.analyticAt hy
  have ah := _root_.HarmonicAt.analyticAt hh
  have xx : AnalyticAt ℝ (fun w => x w*x w) z := ax.mul ax
  have yy : AnalyticAt ℝ (fun w => y w*y w) z := ay.mul ay
  have dA : AnalyticAt ℝ d z := xx.add yy
  have big : 1≤d z := outside
  have dp : 0<d z := zero_lt_one.trans_le big
  have la : AnalyticAt ℝ (fun w => Real.log (d w)) z := (analyticAt_log dp).comp dA
  have sq : AnalyticAt ℝ (fun w => h w*h w) z := ah.mul ah
  have scale : AnalyticAt ℝ (fun w => 2*(h w*h w)) z := analyticAt_const.mul sq
  refine ⟨la.sub scale,?_⟩
  have line (v : ℂ) : planePartial v d z=2*(x z*planePartial v x z+y z*planePartial v y z) := by
    change planePartial v (fun w => x w*x w+y w*y w) z=_
    rw [planePartial_add xx.differentiableAt yy.differentiableAt,
      planePartial_mul ax.differentiableAt ax.differentiableAt,planePartial_mul ay.differentiableAt ay.differentiableAt]
    ring
  have lap : (Δ d) z=2*((planePartial 1 x z)^2+(planePartial 1 y z)^2+
      (planePartial I x z)^2+(planePartial I y z)^2) := by
    change (Δ ((fun w => x w*x w)+(fun w => y w*y w))) z=_
    rw [xx.contDiffAt.laplacian_add yy.contDiffAt,
      laplacian_mul_plane ax ax,laplacian_mul_plane ay ay,hx.2.self_of_nhds,hy.2.self_of_nhds]
    simp only [Pi.zero_apply,mul_zero,zero_add]
    ring
  have logBound : (Δ (fun w => Real.log (d w))) z≤2*E := by
    rw [plane_laplacian_real_log dA dp,div_le_iff₀ (sq_pos_of_pos dp),line,line,lap]
    have alg := conformal_radial_numerator_height_energy (x z) (y z) _ _ _ _ _ _ eqLen orth
    have dd : 2*(d z) ≤ 2*(d z)^2 := by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr big)]
    have scaleD := mul_le_mul_of_nonneg_right dd posE
    dsimp [d,E] at scaleD ⊢
    linarith only [alg,scaleD]
  have base : (Δ (fun w => h w*h w)) z=2*E := by
    rw [laplacian_mul_plane ah ah,hh.2.self_of_nhds]
    simp only [Pi.zero_apply,mul_zero,zero_add]
    dsimp [E]
    ring
  change (Δ ((fun w => Real.log (d w))-(2:ℝ) • (fun w => h w*h w))) z≤ -2*E
  have lc : ContDiffAt ℝ 2 (fun w => Real.log (d w)) z := la.contDiffAt
  have sc : ContDiffAt ℝ 2 (fun w => h w*h w) z := sq.contDiffAt
  have sm : ContDiffAt ℝ 2 ((2:ℝ) • (fun w => h w*h w)) z := sc.const_smul (2:ℝ)
  rw [lc.laplacian_sub sm,laplacian_smul (2:ℝ) sc,base,smul_eq_mul]
  linarith

end TwoAxisHelicoid.Paper
