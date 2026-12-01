import TwoAxisHelicoid.TorusContinuousPeriodAction
import Mathlib.Algebra.Group.Int.Units

/-! Once an actual lifted reflection has exactly one actual fixed
proper line, the period of its embedded quotient circle is primitive.
All fixed-set and covering conditions below refer to actual maps. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem reflection_axis_fixed_lattice_vectors_integral
    (L : PeriodPair) (G : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ)
    (action : ∀ ν∈L.lattice, ∀ z, G (z+ν)=G z+A ν)
    (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (period : ∀ t, ξ (t+1)=ξ t+ω)
    (fixed : ∀ z, G z=z ↔ z∈range ξ)
    (ν : ℂ) (member : ν∈L.lattice) (invariant : A ν=ν) :
    ∃ n : ℤ, ν=(n : ℝ) • ω := by
  have basepoint : G (ξ 0)=ξ 0 := (fixed _).mpr (mem_range_self 0)
  have translated : G (ξ 0+ν)=ξ 0+ν := by rw [action ν member,basepoint,invariant]
  obtain ⟨t,point⟩ := (fixed _).mp translated
  have classZero : (t : OrientationCircle)=0 := by
    apply injective
    rw [← projection,point,periodTorusProjection_add_lattice L _ _ member,projection]
    rfl
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp classZero
  have tn : t=(n : ℝ) := by simpa using hn.symm
  have shift := complex_curve_integer_period ξ ω period n 0
  rw [zero_add,← tn,point] at shift
  exact ⟨n,by simpa only [tn] using add_left_cancel shift⟩

theorem reflection_axis_period_primitive
    (L : PeriodPair) (G : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ)
    (action : ∀ ν∈L.lattice, ∀ z, G (z+ν)=G z+A ν)
    (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (nonzero : ω≠0) (period : ∀ t, ξ (t+1)=ξ t+ω)
    (fixed : ∀ z, G z=z ↔ z∈range ξ) (invariant : A ω=ω) :
    ∀ k : ℤ, ∀ ν∈L.lattice, ω=(k : ℝ) • ν → k=1 ∨ k= -1 := by
  intro k ν member factor
  have kne : (k : ℝ)≠0 := by
    intro zero
    rw [zero,zero_smul] at factor
    exact nonzero factor
  have fixedν : A ν=ν := by
    have equation := congrArg A factor
    rw [invariant,map_smul,factor] at equation
    have zero : (k : ℝ) • (A ν-ν)=0 := by
      rw [smul_sub,← equation,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left kne)
  obtain ⟨n,multiple⟩ := reflection_axis_fixed_lattice_vectors_integral L G A action
    u injective ξ projection ω period fixed ν member fixedν
  rw [multiple,smul_smul] at factor
  have zero : ((k : ℝ)*n-1) • ω=0 := by
    rw [sub_smul,one_smul,← factor,sub_self]
  have scalar : (k : ℝ)*n=1 := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nonzero)
  have integer : k*n=1 := by exact_mod_cast scalar
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp integer).imp And.left And.left

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflection_axis_fixed_lattice_vectors_integral
#print axioms TwoAxisHelicoid.reflection_axis_period_primitive
