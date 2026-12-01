import TwoAxisHelicoid.PaperStereographicGauss
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! The paper's Gauss map is genuinely sphere valued.  The north-pole
value is the point at infinity of OnePoint ℂ, not Lean's totalized 0/0. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology
open scoped OnePoint

abbrev GaussUnitSphere := sphere (0 : E3) 1

def gaussNorthPole : GaussUnitSphere := ⟨e3,by simp [e3,EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩

theorem gaussUnitSphere_norm (n : GaussUnitSphere) : ‖(n : E3)‖=1 := by
  simpa only [mem_sphere,dist_zero_right] using n.property

def inverseStereoSphere (g : ℂ) : GaussUnitSphere :=
  ⟨inverseStereoGauss g,by simpa only [mem_sphere,dist_zero_right] using inverseStereoGauss_norm g⟩

def finiteGaussHomeomorph : ℂ ≃ₜ {n : GaussUnitSphere | (n : E3)≠e3} where
  toFun g := ⟨inverseStereoSphere g,inverseStereoGauss_ne_north g⟩
  invFun n := stereoGauss n.val
  left_inv g := stereoGauss_inverseStereoGauss g
  right_inv n := by
    apply Subtype.ext
    apply Subtype.ext
    exact inverseStereoGauss_stereoGauss (gaussUnitSphere_norm n.val) n.property
  continuous_toFun := (inverseStereoGauss_continuous.subtype_mk _).subtype_mk _
  continuous_invFun := by
    unfold stereoGauss
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro n hn
      apply n.property
      apply (unit_normal_north_iff (gaussUnitSphere_norm n.val)).mp
      have h := congrArg Complex.re hn
      simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at h
      linarith

theorem inverseStereoSphere_isEmbedding : IsEmbedding inverseStereoSphere := by
  change IsEmbedding (Subtype.val ∘ finiteGaussHomeomorph)
  exact IsEmbedding.subtypeVal.comp finiteGaussHomeomorph.isEmbedding

theorem inverseStereoSphere_range : range inverseStereoSphere={gaussNorthPole}ᶜ := by
  ext n
  constructor
  · rintro ⟨g,rfl⟩ h
    exact inverseStereoGauss_ne_north g (congrArg Subtype.val h)
  · intro hn
    have hp : (n : E3)≠e3 := by
      intro h
      exact hn (Subtype.ext h)
    refine ⟨stereoGauss n,Subtype.ext ?_⟩
    exact inverseStereoGauss_stereoGauss (gaussUnitSphere_norm n) hp

/-- Exact stereographic compactification with the paper's unit scale
(the generic mathlib stereographic chart uses a different scale). -/
def gaussSphereHomeomorph : OnePoint ℂ ≃ₜ GaussUnitSphere :=
  OnePoint.equivOfIsEmbeddingOfRangeEq gaussNorthPole inverseStereoSphere
    inverseStereoSphere_isEmbedding inverseStereoSphere_range

theorem gaussSphereHomeomorph_finite (g : ℂ) :
    gaussSphereHomeomorph (g : OnePoint ℂ)=inverseStereoSphere g := rfl

theorem gaussSphereHomeomorph_infty :
    gaussSphereHomeomorph ∞=gaussNorthPole := rfl

def sphereGauss (n : GaussUnitSphere) : OnePoint ℂ := gaussSphereHomeomorph.symm n

theorem sphereGauss_continuous : Continuous sphereGauss :=
  gaussSphereHomeomorph.symm.continuous

theorem sphereGauss_eq_infty_iff (n : GaussUnitSphere) :
    sphereGauss n=∞ ↔ (n : E3)=e3 := by
  change gaussSphereHomeomorph.symm n=∞ ↔ _
  rw [Homeomorph.symm_apply_eq,gaussSphereHomeomorph_infty]
  exact Subtype.ext_iff

theorem sphereGauss_finite (n : GaussUnitSphere) (hp : (n : E3)≠e3) :
    sphereGauss n=(stereoGauss n : OnePoint ℂ) := by
  apply gaussSphereHomeomorph.injective
  rw [sphereGauss,Homeomorph.apply_symm_apply,gaussSphereHomeomorph_finite]
  apply Subtype.ext
  exact (inverseStereoGauss_stereoGauss (gaussUnitSphere_norm n) hp).symm

/-- Any genuine continuous unit normal yields the continuous Gauss map
to the actual one-point compactification, including its north-pole values. -/
theorem continuous_sphereGauss_of_normal {Y : Type*} [TopologicalSpace Y]
    (N : Y → GaussUnitSphere) (hN : Continuous N) :
    Continuous (sphereGauss ∘ N) := sphereGauss_continuous.comp hN

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.gaussSphereHomeomorph
#print axioms TwoAxisHelicoid.Paper.sphereGauss_eq_infty_iff
#print axioms TwoAxisHelicoid.Paper.sphereGauss_finite
#print axioms TwoAxisHelicoid.Paper.continuous_sphereGauss_of_normal
