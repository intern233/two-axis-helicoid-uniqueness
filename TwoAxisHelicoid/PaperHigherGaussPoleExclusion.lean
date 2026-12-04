import TwoAxisHelicoid.PaperPolarGaussDirectionRigidity
import TwoAxisHelicoid.PaperInversePoleGaussRays
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology

private theorem pole_half_step (n : ℕ) : ∃ e : ℂ, 0 < e.re ∧ 0 < e.im ∧ e^(n+3) = -1 := by
  let t : ℝ := Real.pi/(n+3)
  let e := exp ((t:ℂ)*I)
  have pos : 0 < t := by dsimp [t]; positivity
  have small : t < Real.pi/2 := by
    apply (div_lt_div_iff₀ (by positivity : (0:ℝ) < n+3) (by norm_num : (0:ℝ)<2)).mpr
    nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]
  refine ⟨e,?_,?_,?_⟩
  · rw [show e=exp ((t:ℂ)*I) from rfl, exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith,small⟩
  · rw [show e=exp ((t:ℂ)*I) from rfl, exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi pos (by linarith [Real.pi_pos])
  · rw [show e=exp ((t:ℂ)*I) from rfl, ← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    dsimp [t]
    push_cast
    field_simp
    exact div_self (by exact_mod_cast (show n+3 ≠ 0 by omega))

private theorem rotation_excludes_axial_pair {e u : ℂ} (hr : 0 < e.re)
    (hi : 0 < e.im) (hu : u ≠ 0) (ax : u.re=0 ∨ u.im=0) :
    ¬ ((-e*u).re=0 ∨ (-e*u).im=0) := by
  rcases ax with r|i
  · have ni : u.im ≠ 0 := fun h => hu (Complex.ext r h)
    simp [Complex.mul_re,Complex.mul_im,r,hr.ne',hi.ne',ni]
  · have nr : u.re ≠ 0 := fun h => hu (Complex.ext h i)
    simp [Complex.mul_re,Complex.mul_im,i,hr.ne',hi.ne',nr]

/-- A physically embedded minimal exterior with its univalent height as
coordinate cannot have a meromorphic logarithmic Gauss pole of order at
least three. The argument uses the two adjacent exact unit-value rays
of its actual local inverse, with no curvature estimate on the surface. -/
theorem embedded_height_exterior_excludes_gauss_log_poles_ge_three
    {U : Set ℂ} (X : ℂ → Fin 3 → ℝ) (G : ℂ → ℂ)
    (exterior : ∀ᶠ z in 𝓝[≠] (0:ℂ), z⁻¹ ∈ U)
    (inj : InjOn X U) (height : ∀ z ∈ U, X z 2=z.re)
    (data : ∀ z ∈ U, DifferentiableAt ℂ G z ∧
      HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z)
    (mer : MeromorphicAt (fun z : ℂ => G z⁻¹) 0) (n : ℕ) :
    meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 ≠ (-(n+3 : ℕ) : ℤ) := by
  intro order
  obtain ⟨A,B,_,_,a0,ab,_,b0,_,jets⟩ := exterior_higher_pole_derivative_units (G:=G) (n+1) mer order
  have bN : B 0 ≠ 0 := by rw [b0]; exact mul_ne_zero (by exact_mod_cast (show n+1+2 ≠ 0 by omega)) a0
  obtain ⟨f,k,af,ak,f0,k0,inv,_,pole⟩ := meromorphic_pole_power_coordinate mer (by omega : 0<n+3) order
  let T := (2*(Real.pi:ℂ)*I)
  have nT : T ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  obtain ⟨b,powB⟩ := IsAlgClosed.exists_pow_nat_eq T⁻¹ (by omega : 0<n+3)
  have nb : b ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by omega : n+3≠0)] at powB
    exact inv_ne_zero nT powB.symm
  obtain ⟨e,er,ei,powE⟩ := pole_half_step n
  have ne : e ≠ 0 := fun h => er.ne' (by simp [h])
  have axial (w : ℂ) (nw : w ≠ 0) (unit : (w^(n+3))⁻¹=T ∨ (w^(n+3))⁻¹= -T) :
      deriv k 0 ≠ 0 ∧
        ((((w*deriv k 0)⁻¹)^(n+2)*B 0).re=0 ∨ (((w*deriv k 0)⁻¹)^(n+2)*B 0).im=0) := by
    obtain ⟨dk,r,W,small,nr,lim,phase⟩ := pole_ray_realizes_unit_values (n+3) f k G
      af ak f0 k0 inv pole w nw unit
    refine ⟨dk,polar_gauss_track_direction_is_axial X G exterior inj height data (n+1)
      ab.continuousAt (jets.mono fun _ h => h.2.1) small nr lim (inv_ne_zero (mul_ne_zero nw dk)) phase⟩
  obtain ⟨dk,first⟩ := axial b nb (Or.inl (by rw [powB,inv_inv]))
  obtain ⟨_,second⟩ := axial (b*e) (mul_ne_zero nb ne) (Or.inr (by rw [mul_pow,powB,powE]; simp))
  have step : (e⁻¹)^(n+2) = -e := by
    rw [inv_pow]
    apply (inv_eq_iff_eq_inv).mpr
    field_simp
    have eq := powE
    rw [show n+3=n+2+1 by omega,pow_succ] at eq
    linear_combination eq
  let u := ((b*deriv k 0)⁻¹)^(n+2)*B 0
  have nonzero : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero nb dk))) bN
  have repr : (((b*e)*deriv k 0)⁻¹)^(n+2)*B 0 = -e*u := by
    rw [show b*e*deriv k 0=(b*deriv k 0)*e by ring,mul_inv_rev,mul_pow,step]
    dsimp [u]
    ring
  rw [repr] at second
  exact rotation_excludes_axial_pair er ei nonzero first second

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_height_exterior_excludes_gauss_log_poles_ge_three
