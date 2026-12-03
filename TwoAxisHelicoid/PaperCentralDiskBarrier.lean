import TwoAxisHelicoid.LocalMinimumLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

def centralDiskWeight (a : ℂ) (L : ℝ) (z : ℂ) : ℝ :=
  L^2 - ((z.re-a.re)^2 + (z.im-a.im)^2)

def centralDiskBarrier (a : ℂ) (L : ℝ) (z : ℂ) : ℝ :=
  Real.log (L^2)-Real.log (centralDiskWeight a L z)

theorem centralDiskWeight_norm (a z : ℂ) (L : ℝ) :
    centralDiskWeight a L z = L^2 - ‖z-a‖^2 := by
  rw [Complex.sq_norm]
  simp [centralDiskWeight,Complex.normSq_apply,pow_two]

theorem centralDiskWeight_pos {a z : ℂ} {L : ℝ} (h : z∈ball a L) :
    0<centralDiskWeight a L z := by
  rw [centralDiskWeight_norm]
  have h' : ‖z-a‖<L := by simpa [mem_ball,dist_eq_norm] using h
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (z-a)] : -L < ‖z-a‖) h']

theorem centralDiskBarrier_analytic {a z : ℂ} {L : ℝ} (h : z∈ball a L) :
    AnalyticAt ℝ (centralDiskBarrier a L) z := by
  have hq : AnalyticAt ℝ (centralDiskWeight a L) z :=
    analyticAt_const.sub ((((reCLM.analyticAt z).sub analyticAt_const).pow 2).add
      (((imCLM.analyticAt z).sub analyticAt_const).pow 2))
  exact analyticAt_const.sub ((analyticAt_log (centralDiskWeight_pos h)).comp hq)

private theorem barrier_line_second (C K x : ℝ) (nz : K-x^2≠0) :
    deriv (deriv (fun t : ℝ => C-Real.log (K-(x+t)^2))) 0 =
      (2*(K-x^2)+4*x^2)/(K-x^2)^2 := by
  let q := fun t : ℝ => K-(x+t)^2
  have dq (t : ℝ) : HasDerivAt q (-(2*(x+t))) t := by
    convert ((((hasDerivAt_id t).const_add x).pow 2).const_sub K) using 1 <;> simp [q]
  have c : Continuous q := by dsimp [q]; fun_prop
  have q0 : q 0≠0 := by simpa [q] using nz
  have de : deriv (fun t : ℝ => C-Real.log (q t)) =ᶠ[𝓝 (0:ℝ)] fun t=>2*(x+t)/q t := by
    filter_upwards [c.continuousAt.eventually_ne q0] with t ht
    convert (((dq t).log ht).const_sub C).deriv using 1
    ring
  have dn : HasDerivAt (fun t : ℝ => 2*(x+t)) 2 0 := by
    convert ((hasDerivAt_id (0:ℝ)).const_add x).const_mul 2 using 1 <;> simp
  change deriv (deriv (fun t : ℝ => C-Real.log (q t))) 0=_
  rw [de.deriv_eq]
  change deriv ((fun t : ℝ=>2*(x+t))/q) 0=_
  rw [(dn.div (dq 0) q0).deriv]
  simp only [q,add_zero]
  ring

theorem centralDiskBarrier_laplacian {a z : ℂ} {L : ℝ} (h : z∈ball a L) :
    (Δ (centralDiskBarrier a L)) z=4*L^2/(centralDiskWeight a L z)^2 := by
  have ha:=centralDiskBarrier_analytic h
  have pos:=centralDiskWeight_pos h
  let x:=z.re-a.re
  let y:=z.im-a.im
  have hx : L^2-y^2-x^2≠0 := by
    change 0<L^2-(x^2+y^2) at pos
    linarith
  have hy : L^2-x^2-y^2≠0 := by
    change 0<L^2-(x^2+y^2) at pos
    linarith
  have alongX : (fun t : ℝ=>centralDiskBarrier a L (z+t • (1:ℂ))) =
      fun t=>Real.log (L^2)-Real.log (L^2-y^2-(x+t)^2) := by
    funext t
    dsimp only [centralDiskBarrier]
    congr 2
    simp [centralDiskWeight,x,y,sub_eq_add_neg]
    ring
  have alongY : (fun t : ℝ=>centralDiskBarrier a L (z+t • I)) =
      fun t=>Real.log (L^2)-Real.log (L^2-x^2-(y+t)^2) := by
    funext t
    dsimp only [centralDiskBarrier]
    congr 2
    simp [centralDiskWeight,x,y,sub_eq_add_neg]
    ring
  rw [laplacian_plane_partials ha,←analytic_plane_line_second_derivative ha 1,
    ←analytic_plane_line_second_derivative ha I,alongX,alongY,
    barrier_line_second _ _ _ hx,barrier_line_second _ _ _ hy]
  change _=4*L^2/(L^2-(x^2+y^2))^2
  have qx : L^2-y^2-x^2 = L^2-(x^2+y^2) := by ring
  have qy : L^2-x^2-y^2 = L^2-(x^2+y^2) := by ring
  rw [qx,qy]
  ring
end
end TwoAxisHelicoid.Paper
