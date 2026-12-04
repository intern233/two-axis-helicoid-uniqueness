import TwoAxisHelicoid.TransverseDoublePointPersistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Real

/-- The horizontal projection of the zero-height trace of an associate
catenoid/helicoid, in the argument parameter for exp and up to a real
horizontal similarity. Here k is the ratio of the two nonzero components
of the height differential in its exponential Gauss coordinate. -/
def associatePlanarZero (k t : ℝ) : ℝ × ℝ :=
  (cos t * cosh (k*t) - k * sin t * sinh (k*t),
   sin t * cosh (k*t) + k * cos t * sinh (k*t))

theorem associatePlanarZero_derivative (k t : ℝ) :
    HasDerivAt (associatePlanarZero k)
      (-sin t * ((1+k^2)*cosh (k*t)), cos t * ((1+k^2)*cosh (k*t))) t := by
  have lin : HasDerivAt (fun y : ℝ => k*y) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have ch := (Real.hasDerivAt_cosh (k*t)).comp t lin
  have sh := (Real.hasDerivAt_sinh (k*t)).comp t lin
  have hr := ((Real.hasDerivAt_cos t).mul ch).sub (((Real.hasDerivAt_sin t).const_mul k).mul sh)
  have hi := ((Real.hasDerivAt_sin t).mul ch).add (((Real.hasDerivAt_cos t).const_mul k).mul sh)
  exact HasDerivAt.prodMk (hr.congr_deriv (by dsimp; ring)) (hi.congr_deriv (by dsimp; ring))

/-- Each mixed associate has a transverse double point on one physical
horizontal level. The two points lie on opposite rays of the level line
in the height parameter. -/
theorem associate_planar_zero_transverse_crossing {k : ℝ} (hk : k≠0) :
    ∃ r : ℝ,0<r ∧ r<2*Real.pi ∧ associatePlanarZero k r=associatePlanarZero k (-r) ∧
      ∀ x : ℝ×ℝ,∃ u v : ℝ,
        fderiv ℝ (associatePlanarZero k) r u - fderiv ℝ (associatePlanarZero k) (-r) v=x := by
  let f := fun t : ℝ => (associatePlanarZero k t).2
  let l := Real.pi/2
  let b := l+Real.pi
  have bounds : l≤b := by dsimp [b]; linarith [Real.pi_pos]
  have fl : 0<f l := by simp [f,associatePlanarZero,l,Real.cosh_pos]
  have fb : f b<0 := by
    simp [f,associatePlanarZero,b,l,Real.sin_add_pi,Real.cos_add_pi,Real.cosh_pos]
  have ct : Continuous f := by unfold f associatePlanarZero; fun_prop
  obtain ⟨r,rangeR,hit⟩ := intermediate_value_Icc' bounds ct.continuousOn (show 0∈Icc (f b) (f l) from ⟨fb.le,fl.le⟩)
  have pos : 0<r := lt_of_lt_of_le (by dsimp [l]; positivity) rangeR.1
  have zero : sin r * cosh (k*r) + k*cos r*sinh (k*r)=0 := hit
  have sn : sin r≠0 := by
    intro h
    have c : cos r≠0 := by intro hc; have eq := Real.sin_sq_add_cos_sq r; rw [h,hc] at eq; norm_num at eq
    have nz := mul_ne_zero (mul_ne_zero hk c) (Real.sinh_ne_zero.mpr (mul_ne_zero hk pos.ne'))
    exact nz (by simpa [h] using zero)
  have cs : cos r≠0 := by
    intro h
    exact (mul_ne_zero sn (Real.cosh_pos _).ne') (by simpa [h] using zero)
  have rup : r < 2*Real.pi := lt_of_le_of_lt rangeR.2 (by dsimp [b,l]; linarith [Real.pi_pos])
  refine ⟨r,pos,rup,?_,?_⟩
  · apply Prod.ext
    · simp [associatePlanarZero]
    · change sin r * cosh (k*r) + k*cos r*sinh (k*r) = _
      simp [associatePlanarZero,mul_neg]
      linarith
  · let d := (1+k^2)*cosh (k*r)
    have dpos : 0<d := by dsimp [d]; positivity
    let A := -sin r*d
    let B := cos r*d
    have hA : A≠0 := mul_ne_zero (neg_ne_zero.mpr sn) dpos.ne'
    have hB : B≠0 := mul_ne_zero cs dpos.ne'
    intro x
    let u := (x.1/A+x.2/B)/2
    let v := (x.1/A-x.2/B)/2
    refine ⟨u,v,?_⟩
    rw [(associatePlanarZero_derivative k r).hasFDerivAt.fderiv,
      (associatePlanarZero_derivative k (-r)).hasFDerivAt.fderiv]
    change u • (-sin r*d,cos r*d) - v •
      (-sin (-r)*((1+k^2)*cosh (k*(-r))),cos (-r)*((1+k^2)*cosh (k*(-r))))=x
    simp only [sin_neg,cos_neg,mul_neg,cosh_neg,neg_neg]
    apply Prod.ext
    · change u*A - v*(sin r*d)=x.1
      have flip : sin r*d= -A := by dsimp [A]; ring
      rw [flip]
      dsimp [u,v]
      field_simp [hA,hB]
      ring
    · change u*B-v*B=x.2
      dsimp [u,v]
      field_simp [hA,hB]
      ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.associate_planar_zero_transverse_crossing
