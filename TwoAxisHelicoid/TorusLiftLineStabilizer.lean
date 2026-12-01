import TwoAxisHelicoid.TorusLiftLinesEqualOrDisjoint

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- The stabilizer of the actual lift of an embedded torus circle is
exactly its actual integer period subgroup, without a primitive-period
hypothesis. -/
theorem torus_lift_line_stabilizer
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω : ℂ) (period : ∀ t, ξ (t+1)=ξ t+ω)
    (ν : L.lattice) (equal : range (fun t => ξ t+(ν : ℂ))=range ξ) :
    ∃ n : ℤ, (ν : ℂ)=(n : ℝ) • ω := by
  have member : ξ 0+(ν : ℂ)∈range ξ := equal ▸ mem_range_self (f := fun t => ξ t+(ν : ℂ)) 0
  obtain ⟨t,point⟩ := member
  have zero : (t : OrientationCircle)=0 := by
    apply injective
    have image := congrArg (periodTorusProjection L) point
    simpa only [periodTorusProjection_add_lattice L _ _ ν.2,projection,AddCircle.coe_zero] using image
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
  have value : (n : ℝ)=t := by simpa using hn
  have shifted := complex_curve_integer_period ξ ω period n 0
  rw [zero_add,value,point] at shifted
  exact ⟨n,by simpa only [value] using add_left_cancel shifted⟩

/-- Independent period directions give distinct, hence disjoint,
actual parallel lift lines. -/
theorem torus_lift_line_disjoint_independent_translate
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L) (injective : Injective u)
    (ξ : ℝ → ℂ) (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (ω ν : ℂ) (period : ∀ t, ξ (t+1)=ξ t+ω) (member : ν∈L.lattice)
    (independent : LinearIndependent ℝ ![ω,ν]) :
    Disjoint (range ξ) (range (fun t => ξ t+ν)) := by
  rcases torus_lift_translate_lines_equal_or_disjoint L u injective ξ projection ω period
    ⟨ν,member⟩ 0 with equal|disjoint
  · have same : range (fun t => ξ t+ν)=range ξ := by simpa using equal
    obtain ⟨n,hn⟩ := torus_lift_line_stabilizer L u injective ξ projection ω period ⟨ν,member⟩ same
    change ν=(n : ℝ) • ω at hn
    have vanish : (n : ℝ)=0 := by
      by_contra nonzero
      have impossible := (linearIndependent_fin2.mp independent).2 ((n : ℝ)⁻¹)
      apply impossible
      change (n : ℝ)⁻¹ • ν=ω
      rw [hn,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
    have nonzero : ν≠0 := by simpa using independent.ne_zero 1
    exact (nonzero (by simpa [vanish] using hn)).elim
  · simpa using disjoint.symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_lift_line_stabilizer
#print axioms TwoAxisHelicoid.torus_lift_line_disjoint_independent_translate
