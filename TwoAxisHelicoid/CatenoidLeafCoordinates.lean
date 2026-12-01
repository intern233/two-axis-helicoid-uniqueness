import TwoAxisHelicoid.CatenoidSpatialFoliation

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology ContDiff

theorem catenoidSpatialRadius_standard (z : ℂ) :
    catenoidSpatialRadius (standardCatenoid z)=Real.cosh z.re := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos z.re).le).mp
  exact (catenoidSpatialRadius_squared _).trans (standardCatenoid_radius_height z).1

theorem catenoidSpatialRadius_smul (a : ℝ) (P : Fin 3 → ℝ) :
    catenoidSpatialRadius (a • P)=|a| * catenoidSpatialRadius P := by
  simp only [catenoidSpatialRadius,map_smul,norm_smul,Real.norm_eq_abs]

/-- The scalar selected by the ambient radius and height is precisely
the positive scale of the actual catenoid leaf. -/
theorem catenoidLeafScale_on_leaf {a : ℝ} {z : ℂ}
    (positive : 0<a) (band : |z.re|<1/2)
    (inside : a • standardCatenoid z∈CatenoidThinCone) :
    catenoidLeafScale (a • standardCatenoid z)=a := by
  have radius : catenoidSpatialRadius (a • standardCatenoid z)=a*Real.cosh z.re := by
    rw [catenoidSpatialRadius_smul,abs_of_pos positive,catenoidSpatialRadius_standard]
  have height : (a • standardCatenoid z) 2=a*z.re := by
    change a*standardCatenoid z 2=a*z.re
    rw [(standardCatenoid_radius_height z).2]
  have ratio : (a*z.re)/(a*Real.cosh z.re)=catenoidHeightRatio z.re := by
    exact mul_div_mul_left _ _ positive.ne'
  have small : |catenoidHeightRatio z.re|<1/10 := by
    have h := inside.2
    rw [radius,height] at h
    rw [←ratio,abs_div,abs_of_pos (mul_pos positive (Real.cosh_pos _))]
    apply (div_lt_iff₀ (mul_pos positive (Real.cosh_pos _))).mpr
    linarith
  have spec := catenoidHeightInverse_spec small
  have root : catenoidHeightInverse (catenoidHeightRatio z.re)=z.re := by
    apply catenoidHeightRatio_strictMono.injOn (Ioo_subset_Icc_self spec.1)
      (Ioo_subset_Icc_self (show z.re∈Ioo (-1/2:ℝ) (1/2) from by
        constructor <;> linarith [(abs_lt.mp band).1,(abs_lt.mp band).2]))
    exact spec.2
  change catenoidScale (catenoidSpatialRadius (a • standardCatenoid z))
    ((a • standardCatenoid z) 2)=a
  rw [radius,height,catenoidScale,ratio,root]
  exact mul_div_cancel_right₀ a (Real.cosh_pos z.re).ne'

theorem catenoidLeafScale_homogeneous {a : ℝ} (positive : 0<a) (P : Fin 3 → ℝ) :
    catenoidLeafScale (a • P)=a*catenoidLeafScale P := by
  unfold catenoidLeafScale
  rw [catenoidSpatialRadius_smul,abs_of_pos positive]
  change catenoidScale (a*catenoidSpatialRadius P) (a*P 2)=a*catenoidScale (catenoidSpatialRadius P) (P 2)
  unfold catenoidScale
  rw [mul_div_mul_left _ _ positive.ne']
  ring

/-- The ambient foliation scalar has a nonzero differential; radial
dilation provides an explicit transverse direction. -/
theorem catenoidLeafScale_radial_derivative {P : Fin 3 → ℝ} (inside : P∈CatenoidThinCone) :
    fderiv ℝ catenoidLeafScale P P=catenoidLeafScale P ∧
      fderiv ℝ catenoidLeafScale P≠0 := by
  have outer : HasFDerivAt catenoidLeafScale (fderiv ℝ catenoidLeafScale P) ((1:ℝ) • P) := by
    simpa only [one_smul] using (catenoidLeafScale_analytic inside).differentiableAt.hasFDerivAt
  have derivative := outer.comp_hasDerivAt (1:ℝ) ((hasDerivAt_id (1:ℝ)).smul_const P)
  have first : HasDerivAt (fun t : ℝ => catenoidLeafScale (t • P))
      (fderiv ℝ catenoidLeafScale P P) 1 := by
    simpa only [id_eq,one_smul] using! derivative
  have equal : (fun t : ℝ => catenoidLeafScale (t • P)) =ᶠ[𝓝 (1:ℝ)]
      (fun t => t*catenoidLeafScale P) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1:ℝ)∈Ioi 0 by norm_num)] with t ht
    exact catenoidLeafScale_homogeneous ht P
  have second : HasDerivAt (fun t : ℝ => t*catenoidLeafScale P) (catenoidLeafScale P) 1 := by
    simpa only [id_eq,one_mul] using! (hasDerivAt_id (1:ℝ)).mul_const (catenoidLeafScale P)
  have value : fderiv ℝ catenoidLeafScale P P=catenoidLeafScale P :=
    (first.congr_of_eventuallyEq equal.symm).unique second
  refine ⟨value,?_⟩
  intro zero
  have positive := (catenoidThinCone_actual_leaf inside).1
  rw [zero,_root_.zero_apply] at value
  exact positive.ne' value.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoidLeafScale_on_leaf
#print axioms TwoAxisHelicoid.catenoidLeafScale_radial_derivative
