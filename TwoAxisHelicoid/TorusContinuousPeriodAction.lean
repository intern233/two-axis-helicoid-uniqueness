import TwoAxisHelicoid.TorusActualLifts
import TwoAxisHelicoid.PlaneOrientationCircleDegree

/-! The actual continuous lift of a torus map induces a real-linear
map on lattice periods. Equivariance on an actual parametrized circle
computes its actual period as an eigenvector, with the actual circle degree. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Topology Function

theorem continuous_torus_lift_has_linear_period_action
    (L M : PeriodPair) (f : PeriodTorus L → PeriodTorus M)
    (F : ℂ → ℂ) (continuous : Continuous F)
    (lift : ∀ z, periodTorusProjection M (F z)=f (periodTorusProjection L z)) :
    ∃ A : ℂ →L[ℝ] ℂ, ∀ ω∈L.lattice, ∀ z, F (z+ω)=F z+A ω := by
  let b := fun i : Fin 2 => F (L.basis i)-F 0
  let T := L.basis.constr ℝ b
  let residual := fun z => F z-T z
  have generators (i : Fin 2) : Periodic residual (L.basis i) := by
    have member : L.basis i∈L.lattice := by
      fin_cases i <;> simp [L.ω₁_mem_lattice,L.ω₂_mem_lattice]
    obtain ⟨v,_,step⟩ := torus_continuous_lift_lattice_increments L M continuous lift _ member
    have atZero := step 0
    rw [zero_add] at atZero
    intro z
    change F (z+L.basis i)-T (z+L.basis i)=F z-T z
    rw [step,map_add,show T (L.basis i)=b i from L.basis.constr_basis ℝ b i]
    dsimp only [b]
    linear_combination -atZero
  have allPeriods (z ω : ℂ) (member : ω∈L.lattice) : residual (z+ω)=residual z := by
    obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp member
    simpa only [PeriodPair.basis_zero,PeriodPair.basis_one,zsmul_eq_mul] using!
      (((generators 0).zsmul m).add_period ((generators 1).zsmul n)) z
  refine ⟨⟨T,T.continuous_of_finiteDimensional⟩,?_⟩
  intro ω member z
  have same := allPeriods z ω member
  change F (z+ω)-T (z+ω)=F z-T z at same
  rw [map_add] at same
  change F (z+ω)=F z+T ω
  linear_combination same

theorem complex_curve_integer_period (ξ : ℝ → ℂ) (ω : ℂ)
    (period : ∀ t, ξ (t+1)=ξ t+ω) (n : ℤ) (t : ℝ) :
    ξ (t+n)=ξ t+(n : ℝ) • ω := by
  have residual : Periodic (fun r : ℝ => ξ r-r • ω) 1 := by
    intro r
    change ξ (r+1)-(r+1) • ω=ξ r-r • ω
    rw [period,add_smul,one_smul]
    abel
  have same := residual.int_mul n t
  change ξ (t+n*1)-(t+n*1) • ω=ξ t-t • ω at same
  rw [mul_one,add_smul] at same
  linear_combination same

theorem torus_circle_equivariance_period_eigenvector
    (L : PeriodPair) (f : PeriodTorus L → PeriodTorus L)
    (F : ℂ → ℂ) (continuousF : Continuous F)
    (liftF : ∀ z, periodTorusProjection L (F z)=f (periodTorusProjection L z))
    (A : ℂ →L[ℝ] ℂ) (action : ∀ ω∈L.lattice, ∀ z, F (z+ω)=F z+A ω)
    (u : OrientationCircle → PeriodTorus L) (ξ : ℝ → ℂ) (continuousξ : Continuous ξ)
    (liftξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (member : ω∈L.lattice) (period : ∀ t, ξ (t+1)=ξ t+ω)
    (k : OrientationCircle → OrientationCircle) (n : ℤ)
    (degree : HasOrientationCircleDegree k n) (equivariance : ∀ q, f (u q)=u (k q)) :
    A ω=(n : ℝ) • ω := by
  obtain ⟨r,continuousR,liftR,periodR⟩ := degree
  have lattice (t : ℝ) : F (ξ t)-ξ (r t)∈L.lattice :=
    (periodTorusProjection_eq_iff L _ _).mp (by
      rw [liftξ,liftF,liftξ,equivariance,liftR])
  let difference : ℝ → L.lattice := fun t => ⟨F (ξ t)-ξ (r t),lattice t⟩
  have continuousDifference : Continuous difference :=
    ((continuousF.comp continuousξ).sub (continuousξ.comp continuousR)).subtype_mk lattice
  have equal : difference 1=difference 0 :=
    (isPreconnected_range continuousDifference).subsingleton ⟨1,rfl⟩ ⟨0,rfl⟩
  have constant := congrArg Subtype.val equal
  change F (ξ 1)-ξ (r 1)=F (ξ 0)-ξ (r 0) at constant
  have first : ξ 1=ξ 0+ω := by simpa only [zero_add] using period 0
  have second : ξ (r 1)=ξ (r 0)+(n : ℝ) • ω := by
    have shift : r 1=r 0+n := by simpa only [zero_add] using periodR 0
    rw [shift,complex_curve_integer_period ξ ω period]
  rw [first,action ω member,second] at constant
  linear_combination constant

theorem nonzero_opposite_eigenvectors_independent
    (A : ℂ →L[ℝ] ℂ) (v w : ℂ) (vne : v≠0) (wne : w≠0)
    (positive : A v=v) (negative : A w= -w) : LinearIndependent ℝ ![v,w] := by
  apply linearIndependent_fin2.mpr
  refine ⟨wne,?_⟩
  intro a equal
  change a • w=v at equal
  have image := congrArg A equal
  rw [map_smul,negative,positive,smul_neg,equal] at image
  have zero : v=0 := by
    have twice : (2 : ℝ) • v=0 := by
      rw [two_smul]
      linear_combination -image
    exact (smul_eq_zero.mp twice).resolve_left (by norm_num)
  exact vne zero

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.continuous_torus_lift_has_linear_period_action
#print axioms TwoAxisHelicoid.torus_circle_equivariance_period_eigenvector
#print axioms TwoAxisHelicoid.nonzero_opposite_eigenvectors_independent
