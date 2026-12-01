import TwoAxisHelicoid.TorusContinuousPeriodAction
import TwoAxisHelicoid.TorusClosedCoverLifts

/-! A continuous torus map with actual lattice action minus identity has
four distinct actual fixed points. This is proved from the plane
intermediate-value theorem, without smoothness or Lefschetz theory. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Topology Function

theorem lattice_periodic_continuous_map_bounded (L : PeriodPair)
    (R : ℂ → ℂ) (continuous : Continuous R)
    (period : ∀ ω∈L.lattice, ∀ z, R (z+ω)=R z) :
    ∃ B : ℝ, ∀ z, ‖R z‖≤B := by
  let π := periodTorusProjection L
  have quotient : IsQuotientMap π := QuotientAddGroup.isQuotientMap_mk _
  have fibers (z w : ℂ) (equal : π z=π w) : R z=R w := by
    have member := (periodTorusProjection_eq_iff L z w).mp equal
    have step := period (w-z) member z
    simpa only [add_sub_cancel] using step.symm
  let r := quotientFiberDescend π quotient.surjective R
  have descended : Continuous r := quotientFiberDescend_continuous quotient R fibers continuous
  obtain ⟨B,bound⟩ := isCompact_univ.exists_bound_of_continuousOn descended.continuousOn
  refine ⟨B,fun z => ?_⟩
  have value : r (π z)=R z := quotientFiberDescend_apply π quotient.surjective R fibers z
  rw [← value]
  exact bound _ (mem_univ _)

theorem torus_negative_period_displacement_solvable (L : PeriodPair)
    (F : ℂ → ℂ) (continuous : Continuous F)
    (period : ∀ ω∈L.lattice, ∀ z, F (z+ω)=F z-ω) (ν : ℂ) :
    ∃ z : ℂ, F z=z+ν := by
  let R := fun z : ℂ => F z+z
  have continuousR : Continuous R := continuous.add continuous_id
  have periodicR (ω : ℂ) (member : ω∈L.lattice) (z : ℂ) : R (z+ω)=R z := by
    dsimp only [R]
    rw [period ω member]
    abel
  obtain ⟨B,bound⟩ := lattice_periodic_continuous_map_bounded L R continuousR periodicR
  let v := fun z : ℂ => (1/2 : ℝ) • R z
  have cv : Continuous v := continuousR.const_smul (1/2 : ℝ)
  have bv (z : ℂ) : ‖v z‖≤B/2 := by
    dsimp only [v]
    rw [norm_smul]
    norm_num
    linarith [bound z]
  obtain ⟨z,equal⟩ := bounded_plane_displacement_surjective cv ⟨B/2,bv⟩ ((-1/2 : ℝ) • ν)
  refine ⟨z,?_⟩
  change z-(1/2 : ℝ) • (F z+z)=(-1/2 : ℝ) • ν at equal
  have twice := congrArg (fun w : ℂ => (2 : ℝ) • w) equal
  simp only [smul_sub,smul_smul,smul_add] at twice
  norm_num at twice
  linear_combination -twice

theorem torus_negative_period_four_fixed_points (L : PeriodPair)
    (f : PeriodTorus L → PeriodTorus L) (F : ℂ → ℂ) (continuous : Continuous F)
    (lift : ∀ z, periodTorusProjection L (F z)=f (periodTorusProjection L z))
    (period : ∀ ω∈L.lattice, ∀ z, F (z+ω)=F z-ω) :
    ∃ q : Fin 2 × Fin 2 → PeriodTorus L, Injective q ∧ ∀ i, f (q i)=q i := by
  let ν : Fin 2 × Fin 2 → ℂ := fun i =>
    (i.1.val : ℝ) • L.basis 0+(i.2.val : ℝ) • L.basis 1
  have member (i : Fin 2 × Fin 2) : ν i∈L.lattice := by
    apply (integral_period_coordinates_iff L _).mpr
    exact ⟨i.1.val,i.2.val,(spinSquareLinear_coords L _ _).1,(spinSquareLinear_coords L _ _).2⟩
  choose z value using fun i => torus_negative_period_displacement_solvable L F continuous period (ν i)
  let q : Fin 2 × Fin 2 → PeriodTorus L := fun i => periodTorusProjection L (z i)
  refine ⟨q,?_,?_⟩
  · intro i j equal
    have delta : z j-z i∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp equal
    have translated := period (z j-z i) delta (z i)
    rw [add_sub_cancel,value,value] at translated
    have twice : ν i-ν j=(2 : ℝ) • (z j-z i) := by
      rw [two_smul]
      linear_combination -translated
    obtain ⟨m,n,cm,cn⟩ := (integral_period_coordinates_iff L _).mp delta
    have first := congrArg (fun w => L.basis.repr w 0) twice
    have second := congrArg (fun w => L.basis.repr w 1) twice
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,cm,cn] at first second
    simp only [map_sub,Finsupp.sub_apply] at first second
    have coords (i : Fin 2 × Fin 2) :
        L.basis.repr (ν i) 0=(i.1.val : ℝ) ∧ L.basis.repr (ν i) 1=(i.2.val : ℝ) := by
      exact spinSquareLinear_coords L _ _
    rw [(coords i).1,(coords j).1] at first
    rw [(coords i).2,(coords j).2] at second
    have intFirst : (i.1.val : ℤ)-j.1.val=2*m := by exact_mod_cast first
    have intSecond : (i.2.val : ℤ)-j.2.val=2*n := by exact_mod_cast second
    apply Prod.ext <;> apply Fin.ext
    · omega
    · omega
  · intro i
    change f (periodTorusProjection L (z i))=periodTorusProjection L (z i)
    rw [← lift,value,periodTorusProjection_add_lattice L _ _ (member i)]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.lattice_periodic_continuous_map_bounded
#print axioms TwoAxisHelicoid.torus_negative_period_displacement_solvable
#print axioms TwoAxisHelicoid.torus_negative_period_four_fixed_points
