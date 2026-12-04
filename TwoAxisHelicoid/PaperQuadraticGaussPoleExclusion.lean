import TwoAxisHelicoid.PaperProperQuadraticInverseRays
import TwoAxisHelicoid.PaperHigherGaussPoleExclusion

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- Properness excludes a quadratic logarithmic Gauss pole, including the
right-angle case where both inverse rays have axial derivative directions.
It would produce a divergent height parameter with bounded spatial image. -/
theorem proper_embedded_height_exterior_excludes_quadratic_gauss_log_pole
    {U : Set ℂ} (X : ℂ → Fin 3 → ℝ) (G : ℂ → ℂ)
    (exterior : ∀ᶠ z in 𝓝[≠] (0:ℂ), z⁻¹ ∈ U) (inj : InjOn X U)
    (height : ∀ z ∈ U, X z 2=z.re)
    (data : ∀ z ∈ U, DifferentiableAt ℂ G z ∧
      HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z)
    (escape : Tendsto (fun z : ℂ => ‖X z⁻¹‖) (𝓝[≠] (0:ℂ)) atTop)
    (mer : MeromorphicAt (fun z : ℂ => G z⁻¹) 0) :
    meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 ≠ ((-2:ℤ):WithTop ℤ) := by
  intro order
  obtain ⟨A,B,_,aa,aN,ab,_,b0,_,jets⟩ := exterior_higher_pole_derivative_units (G:=G) 0 mer order
  obtain ⟨f,k,af,ak,f0,k0,inv,_,pole⟩ := meromorphic_pole_power_coordinate mer (by decide : 0<2) order
  let T := (2*(Real.pi:ℂ)*I)
  have nT : T ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  obtain ⟨b,powB⟩ := IsAlgClosed.exists_pow_nat_eq T⁻¹ (by decide : 0<2)
  have nb : b ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide : 2 ≠ 0)] at powB
    exact inv_ne_zero nT powB.symm
  have phase1 : (b^2)⁻¹=T := by rw [powB,inv_inv]
  obtain ⟨dk,r,w,small,nr,lim,phase⟩ := pole_ray_realizes_unit_values 2 f k G
    af ak f0 k0 inv pole b nb (Or.inl phase1)
  let v := (b*deriv k 0)⁻¹
  let u := v*B 0
  have nv : v ≠ 0 := inv_ne_zero (mul_ne_zero nb dk)
  have bu : B 0 ≠ 0 := by rw [b0]; exact mul_ne_zero (by norm_num) aN
  have nu : u ≠ 0 := mul_ne_zero nv bu
  have dir : u.re=0 ∨ u.im=0 := by
    simpa [u,v] using polar_gauss_track_direction_is_axial X G exterior inj height data 0
      ab.continuousAt (jets.mono fun _ h => h.2.1) small nr lim nv phase
  have a0 := inverse_pole_leading_coefficient 2 f k G A ak aa.continuousAt k0 f0 inv pole
    (jets.mono fun _ h => h.1)
  have twoT : v*u=2*T := by
    calc
      v*u = (b^2)⁻¹*2 := by
        dsimp [u,v]
        rw [b0,a0]
        field_simp [nb,dk]
        ring
      _ = 2*T := by rw [phase1,mul_comm]
  have realZero : (v*u).re = 0 := by rw [twoT]; simp [T]
  let κ : ℝ := 2*Real.pi
  have positive : 0<κ := by dsimp [κ]; positivity
  have phase' : (b^2)⁻¹=(κ:ℂ)*I := by simpa [κ,T] using phase1
  have vr : v.re ≠ 0 := quadratic_inverse_ray_has_nonzero_real_direction X G f k ak k0 f0 dk
    inv pole b nb positive.ne' phase' exterior height (fun z hz => (data z hz).2) escape
  have secondPhase : ((b*I)^2)⁻¹ = ((-κ:ℝ):ℂ)*I := by
    rw [mul_pow,I_sq,powB]
    simp [κ,T]
  have second := quadratic_inverse_ray_has_nonzero_real_direction X G f k ak k0 f0 dk
    inv pole (b*I) (mul_ne_zero nb I_ne_zero) (neg_ne_zero.mpr positive.ne') secondPhase
    exterior height (fun z hz => (data z hz).2) escape
  have secondDir : ((b*I)*deriv k 0)⁻¹= -I*v := by
    rw [show b*I*deriv k 0=(b*deriv k 0)*I by ring,mul_inv_rev,Complex.inv_I]
  have vi : v.im ≠ 0 := by simpa [secondDir,Complex.mul_re] using second
  rcases dir with real|imag
  · have ui : u.im ≠ 0 := fun h => nu (Complex.ext real h)
    simp [Complex.mul_re,real,vi,ui] at realZero
  · have ur : u.re ≠ 0 := fun h => nu (Complex.ext h imag)
    simp [Complex.mul_re,imag,vr,ur] at realZero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_embedded_height_exterior_excludes_quadratic_gauss_log_pole
