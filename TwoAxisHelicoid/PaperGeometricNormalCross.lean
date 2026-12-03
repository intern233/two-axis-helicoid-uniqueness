import TwoAxisHelicoid.PaperGeometricUnitNormalCore

/-! A genuine regular tangent plane and an actual unit normal determine
a nonzero scalar cross-product factor. No orientation is presumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Submodule Matrix InnerProductSpace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000

theorem paper_injective_normal_cross (D : ℂ →L[ℝ] E3)
    (inj : Function.Injective D) {n : E3} (unit : ‖n‖=1)
    (normal : ∀ v,⟪D v,n⟫=0) :
    ∃ c : ℝ,c≠0 ∧ cross3 (D 1) (D I)=c • n := by
  let C:=cross3 (D 1) (D I)
  have nn : n≠0 := fun h=>by simp [h] at unit
  have inc : D.toLinearMap.range≤(ℝ ∙ n)ᗮ := by
    rintro _ ⟨v,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (normal v)
  let _ : Fact (Module.finrank ℝ E3=2+1):=⟨finrank_euclideanSpace_fin⟩
  have plane := Submodule.eq_of_le_of_finrank_eq inc
    (((LinearMap.finrank_range_of_inj (f:=D.toLinearMap) inj).trans Complex.finrank_real_complex).trans
      (Submodule.finrank_orthogonal_span_singleton (n:=2) nn).symm)
  have orth (v : ℂ) : ⟪D v,C⟫=0 := by
    rw [paper_real_linear_complex_expansion D v,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    have h1 : ⟪D 1,C⟫=0 := by
      rw [inner_eq_dot]
      exact dot_self_cross _ _
    have hI : ⟪D I,C⟫=0 := by
      rw [inner_eq_dot]
      exact dot_cross_self _ _
    rw [h1,hI,mul_zero,mul_zero,add_zero]
  have perpendicular : C∈D.toLinearMap.rangeᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact orth v
  rw [plane,Submodule.orthogonal_orthogonal,Submodule.mem_span_singleton] at perpendicular
  obtain ⟨c,hc⟩:=perpendicular
  have crossne : C≠0 := by
    intro zero
    have bad : (WithLp.ofLp (D 1) ⨯₃ WithLp.ofLp (D I))=0:=congrArg WithLp.ofLp zero
    have one : WithLp.ofLp (D 1)≠0 := by
      intro h
      have dz : D 1=0:=surfaceCartesianEquiv.injective (by exact h)
      exact one_ne_zero (inj (dz.trans D.map_zero.symm))
    have independent : LinearIndependent ℝ ![WithLp.ofLp (D 1),WithLp.ofLp (D I)] := by
      rw [LinearIndependent.pair_iff' one]
      intro a ha
      have eq : D ((a:ℝ) • (1:ℂ))=D I := by
        rw [map_smul]
        apply surfaceCartesianEquiv.injective
        change a • WithLp.ofLp (D 1) = WithLp.ofLp (D I)
        exact ha
      have imaginary:=congrArg Complex.im (inj eq)
      simp [Complex.real_smul] at imaginary
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr independent) bad
  refine ⟨c,?_,hc.symm⟩
  intro zero
  apply crossne
  rw [← hc,zero,zero_smul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_injective_normal_cross
