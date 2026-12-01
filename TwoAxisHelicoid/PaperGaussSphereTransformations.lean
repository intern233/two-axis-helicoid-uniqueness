import TwoAxisHelicoid.PaperGaussTransformations

/-! Lemma 2.5's actual sphere-valued transformation laws. Reciprocal
maps exchange zero and infinity; none uses totalized complex division at zero. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped OnePoint ComplexConjugate Classical

def sphereGaussInverse : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.rec (0 : ℂ) (fun g => if g=0 then ∞ else (g⁻¹ : ℂ))

def sphereGaussOpposite : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.rec (0 : ℂ) (fun g => if g=0 then ∞ else (-(conj g)⁻¹ : ℂ))

def sphereGaussUnitMul (q : ℂ) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.rec ∞ (fun g => (q*g : ℂ))

theorem sphereGaussInverse_normal (s : OnePoint ℂ) :
    (gaussSphereHomeomorph (sphereGaussInverse s) : E3)=
      gaussHorizontalRotation (gaussSphereHomeomorph s) := by
  induction s using OnePoint.rec with
  | infty =>
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [sphereGaussInverse,OnePoint.rec,gaussSphereHomeomorph_finite,
      gaussSphereHomeomorph_infty,inverseStereoSphere,inverseStereoGauss,
      gaussHorizontalRotation,gaussNorthPole,e3]
  | coe g =>
    by_cases hg : g=0
    · subst g
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [sphereGaussInverse,OnePoint.rec,gaussSphereHomeomorph_finite,
        gaussSphereHomeomorph_infty,inverseStereoSphere,inverseStereoGauss,
        gaussHorizontalRotation,gaussNorthPole,e3]
    · simpa [sphereGaussInverse,OnePoint.rec,hg,gaussSphereHomeomorph_finite,inverseStereoSphere]
        using inverseStereoGauss_inverse hg

theorem sphereGaussOpposite_normal (s : OnePoint ℂ) :
    (gaussSphereHomeomorph (sphereGaussOpposite s) : E3)=
      -(gaussSphereHomeomorph s : E3) := by
  induction s using OnePoint.rec with
  | infty =>
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [sphereGaussOpposite,OnePoint.rec,gaussSphereHomeomorph_finite,
      gaussSphereHomeomorph_infty,inverseStereoSphere,inverseStereoGauss,gaussNorthPole,e3]
  | coe g =>
    by_cases hg : g=0
    · subst g
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [sphereGaussOpposite,OnePoint.rec,gaussSphereHomeomorph_finite,
        gaussSphereHomeomorph_infty,inverseStereoSphere,inverseStereoGauss,gaussNorthPole,e3]
    · simpa [sphereGaussOpposite,OnePoint.rec,hg,gaussSphereHomeomorph_finite,inverseStereoSphere]
        using inverseStereoGauss_neg_conj_inverse hg

theorem sphereGaussUnitMul_normal (q : ℂ) (hq : ‖q‖=1) (s : OnePoint ℂ) :
    (gaussSphereHomeomorph (sphereGaussUnitMul q s) : E3)=
      gaussVerticalRotation q (gaussSphereHomeomorph s) := by
  induction s using OnePoint.rec with
  | infty =>
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [sphereGaussUnitMul,OnePoint.rec,gaussSphereHomeomorph_infty,
      gaussVerticalRotation,gaussNorthPole,e3]
  | coe g =>
    simpa [sphereGaussUnitMul,OnePoint.rec,gaussSphereHomeomorph_finite,inverseStereoSphere]
      using inverseStereoGauss_unit_mul q g hq

theorem sphereGauss_of_opposite_normal (N N' : GaussUnitSphere)
    (h : (N' : E3)= -(N : E3)) :
    sphereGauss N'=sphereGaussOpposite (sphereGauss N) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,sphereGaussOpposite_normal]
  change (N' : E3)= -(gaussSphereHomeomorph (gaussSphereHomeomorph.symm N) : E3)
  rw [Homeomorph.apply_symm_apply]
  exact h

theorem sphereGauss_of_horizontal_rotation (N N' : GaussUnitSphere)
    (h : (N' : E3)=gaussHorizontalRotation N) :
    sphereGauss N'=sphereGaussInverse (sphereGauss N) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,sphereGaussInverse_normal]
  change (N' : E3)=gaussHorizontalRotation (gaussSphereHomeomorph (gaussSphereHomeomorph.symm N))
  rw [Homeomorph.apply_symm_apply]
  exact h

theorem sphereGauss_of_vertical_rotation (q : ℂ) (hq : ‖q‖=1) (N N' : GaussUnitSphere)
    (h : (N' : E3)=gaussVerticalRotation q N) :
    sphereGauss N'=sphereGaussUnitMul q (sphereGauss N) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,sphereGaussUnitMul_normal q hq]
  change (N' : E3)=gaussVerticalRotation q (gaussSphereHomeomorph (gaussSphereHomeomorph.symm N))
  rw [Homeomorph.apply_symm_apply]
  exact h

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_opposite_normal
#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_horizontal_rotation
#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_vertical_rotation
