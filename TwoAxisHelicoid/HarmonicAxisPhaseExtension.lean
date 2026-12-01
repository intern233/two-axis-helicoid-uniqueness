import TwoAxisHelicoid.IntegerAxisPhaseRegularity
import TwoAxisHelicoid.ContinuousUnitPhaseUniqueness
import TwoAxisHelicoid.GeometricAxisWinding

/-! Every continuous argument of the actual Gauss map has the same
smooth relative phase and both exact endpoint increments. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1800000

theorem harmonic_axis_continuous_phase {t a c:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) (closed:thetaG t a=0) (m:ℤ)
    {X:ℂ → Fin 3 → ℝ} (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (height:∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=coordinateData t a c ht z 2) :
    ∃ φ:ℝ → ℝ,ContinuousOn φ (Ioo 0 (2*t)) ∧
      ∀ y∈Ioo (0:ℝ) (2*t),thetaGauss t a m (I*y)=exp (I*(φ y:ℂ)) := by
  let b:=Complex.arg (thetaGauss t a m (I*t))
  let α:=2*(a-(m:ℝ))/c
  let φ:=fun y:ℝ=>b+α*(X (I*y) 2-X (I*t) 2)+integerAxisPhase t a m y
  have norm:‖thetaGauss t a m (I*t)‖=1:=by
    have h:=thetaGauss_axis_normSq ht ha m (show t∈Ioo (0:ℝ) (2*t) from ⟨ht,by linarith⟩)
    rw [Complex.norm_def,h,Real.sqrt_one]
  have base:exp (I*(b:ℂ))=thetaGauss t a m (I*t):=by
    have e:=Complex.norm_mul_exp_arg_mul_I (thetaGauss t a m (I*t))
    rw [norm,Complex.ofReal_one,one_mul] at e
    simpa only [b,mul_comm I] using e
  have cx:ContinuousOn (fun y:ℝ=>X (I*y) 2) (Ioo 0 (2*t)):=by
    intro y hy
    exact ((continuous_apply 2).continuousAt.comp ((hX.differentiable _
      (integerAxis_regular_points ht ha hy).1).continuousAt.comp
      (f:=fun y:ℝ=>I*(y:ℂ)) (by fun_prop))).continuousWithinAt
  refine ⟨φ,(continuousOn_const.add (continuousOn_const.mul (cx.sub continuousOn_const))).add
    (integerAxisPhase_continuous ht ha m).continuousOn,?_⟩
  intro y hy
  have eq:=thetaGauss_integerAxisPhase_identity ht ha closed hc m hy
  dsimp only at eq
  rw [harmonic_integer_axis_height_difference ht hX height hy,← base] at eq
  rw [← exp_add] at eq
  convert eq using 1
  dsimp only [φ,α]
  push_cast
  ring

theorem harmonic_axis_relative_phase_extension {t a c:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) (closed:thetaG t a=0) (m:ℤ)
    {X:ℂ → Fin 3 → ℝ} (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (height:∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=coordinateData t a c ht z 2)
    {φ:ℝ → ℝ} (continuous:ContinuousOn φ (Ioo 0 (2*t)))
    (lift:∀ y∈Ioo (0:ℝ) (2*t),thetaGauss t a m (I*y)=exp (I*(φ y:ℂ))) :
    ∃ δ:ℝ → ℝ,ContDiff ℝ ∞ δ ∧
      (∀ y∈Ioo (0:ℝ) (2*t),δ y=φ y-(2*(a-(m:ℝ))/c)*X (I*y) 2) ∧
      δ t-δ 0=Real.pi*(2*(m:ℝ)-1) ∧ δ (2*t)-δ t=Real.pi*(2*(m:ℝ)-1) := by
  let J:=Ioo (0:ℝ) (2*t)
  let α:=2*(a-(m:ℝ))/c
  let ψ:=fun y:ℝ=>φ t+α*(X (I*y) 2-X (I*t) 2)+integerAxisPhase t a m y
  have htJ:t∈J:=⟨ht,by linarith⟩
  have cx:ContinuousOn (fun y:ℝ=>X (I*y) 2) J:=by
    intro y hy
    exact ((continuous_apply 2).continuousAt.comp ((hX.differentiable _
      (integerAxis_regular_points ht ha hy).1).continuousAt.comp
      (f:=fun y:ℝ=>I*(y:ℂ)) (by fun_prop))).continuousWithinAt
  have cψ:ContinuousOn ψ J:=(continuousOn_const.add
    (continuousOn_const.mul (cx.sub continuousOn_const))).add
    (integerAxisPhase_continuous ht ha m).continuousOn
  have exponential (y:ℝ) (hy:y∈J):exp (I*(ψ y:ℂ))=exp (I*(φ y:ℂ)):=by
    have eq:=thetaGauss_integerAxisPhase_identity ht ha closed hc m hy
    dsimp only at eq
    rw [harmonic_integer_axis_height_difference ht hX height hy,lift t htJ,lift y hy,
      ← exp_add] at eq
    convert eq.symm using 1
    dsimp only [ψ,α]
    push_cast
    ring
  let _ : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨n,eq⟩:=continuous_real_argument_difference (⟨t,htJ⟩:J)
    (continuousOn_iff_continuous_domRestrict.mp cψ)
    (continuousOn_iff_continuous_domRestrict.mp continuous)
    (fun y=>exponential y y.property)
  have center:ψ t=φ t:=by simp [ψ,integerAxisPhase_midpoint]
  have shift:2*Real.pi*(n:ℝ)=0:=by
    have e:=eq ⟨t,htJ⟩
    change ψ t-φ t=2*Real.pi*(n:ℝ) at e
    simpa only [center,sub_self] using e.symm
  have same (y:ℝ) (hy:y∈J):ψ y=φ y:=sub_eq_zero.mp ((eq ⟨y,hy⟩).trans shift)
  let δ:=fun y:ℝ=>φ t-α*X (I*t) 2+integerAxisPhase t a m y
  obtain ⟨lo,mid,hi,_⟩:=integerAxisPhase_exact_half_increments ht ha m
  refine ⟨δ,contDiff_const.add (integerAxisPhase_smooth ht ha m),?_,?_,?_⟩
  · intro y hy
    rw [← same y hy]
    dsimp only [δ,ψ,α]
    ring
  · dsimp only [δ]
    rw [mid,lo]
    ring
  · dsimp only [δ]
    rw [hi,mid]
    ring

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.harmonic_axis_continuous_phase
#print axioms TwoAxisHelicoid.harmonic_axis_relative_phase_extension
