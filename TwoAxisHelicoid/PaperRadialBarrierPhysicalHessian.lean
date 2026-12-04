import TwoAxisHelicoid.MinimalGraphSeparationEquation
import TwoAxisHelicoid.PlanarRadialBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff

def diskCartesianDot (u v : ℂ) : ℝ := u.re*v.re+u.im*v.im

theorem radial_barrier_cartesian_derivative (c z v : ℂ) (k r : ℝ) :
    fderiv ℝ (planarRadialBarrier c k r) z v =
      -2*k*diskCartesianDot (z-c) v*Real.exp (-k*dist z c^2) := planarRadialBarrier_partial c z v k r

/-- The full mixed Hessian of the radial barrier, including the mixed entry
which is invisible to the Laplacian. -/
theorem radial_barrier_cartesian_hessian (c z v w : ℂ) (k r : ℝ) :
    fderiv ℝ (fderiv ℝ (planarRadialBarrier c k r)) z v w =
    (4*k^2*diskCartesianDot (z-c) v*diskCartesianDot (z-c) w-2*k*diskCartesianDot v w)*
      Real.exp (-k*dist z c^2) := by
  let B := planarRadialBarrier c k r
  let γ (t:ℝ) := z+t • v
  have dz : HasDerivAt γ v 0 := by
    simpa only [γ,id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have zero : γ 0 = z := by simp [γ]
  have smooth : ContDiffAt ℝ 2 B z := (planarRadialBarrier_analytic c z k r).contDiffAt
  let d (t:ℝ) := diskCartesianDot (γ t-c) w
  have dd : HasDerivAt d (diskCartesianDot v w) 0 := by
    have re := (reCLM.hasFDerivAt.comp_hasDerivAt 0 dz).sub_const c.re
    have im := (imCLM.hasFDerivAt.comp_hasDerivAt 0 dz).sub_const c.im
    exact (re.mul_const w.re).add (im.mul_const w.im)
  have db : HasDerivAt (B ∘ γ) (-2*k*diskCartesianDot (z-c) v*Real.exp (-k*dist z c^2)) 0 := by
    have hb := ((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dz zero.symm)
    simpa only [B,radial_barrier_cartesian_derivative] using hb
  have E (t:ℝ) : Real.exp (-k*dist (γ t) c^2)=B (γ t)+Real.exp (-k*r^2) := by
    rw [show B (γ t)=_ from planarRadialBarrier_value _ _ _ _];ring
  have dg := ((dd.const_mul (-2*k)).mul (db.add_const (Real.exp (-k*r^2))))
  have actual := (graph_line_deriv ((graphSlope_smooth smooth w).differentiableAt one_ne_zero) v).deriv
  have eq : (fun t : ℝ => graphSlope B w (z+t • v)) =
      fun t => (-2*k*d t)*((B ∘ γ) t+Real.exp (-k*r^2)) := by
    funext t
    change fderiv ℝ (planarRadialBarrier c k r) (γ t) w = _
    rw [radial_barrier_cartesian_derivative,E t]
    rfl
  rw [eq,graphSlope_fderiv smooth] at actual
  have calcD := actual.symm.trans dg.deriv
  change fderiv ℝ (fderiv ℝ B) z v w = _
  rw [calcD]
  simp only [Function.comp_apply,d,zero]
  rw [show B z = _ from planarRadialBarrier_value c z k r]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_barrier_cartesian_hessian
