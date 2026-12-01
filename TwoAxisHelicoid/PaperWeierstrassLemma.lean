import TwoAxisHelicoid.PaperComplexStructureTransport
import TwoAxisHelicoid.PaperWeierstrassTransformationForms

/-! The literal changes of complex structure and height form in Lemma 2.5.
The Gauss map is sphere valued at both poles, and the pullbacks use the
actual Fréchet derivatives of the ambient maps. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
open scoped ComplexConjugate ContDiff Manifold

/-- Full orientation reversal, including the actual conjugate atlas. -/
theorem paper_lemma_2_5_part2 {Y : Type*} [TopologicalSpace Y]
    {F : Y → E3} {N : Y → GaussUnitSphere} {S : ChartedSpace ℂ Y}
    (hS : IsImmersionComplexStructure F (fun y => N y) S) :
    IsImmersionComplexStructure F (fun y => -(N y : E3)) (paperConjugateAtlas S) ∧
      ∀ y, (∀ N' : GaussUnitSphere, (N' : E3)= -(N y : E3) →
        sphereGauss N'=sphereGaussOpposite (sphereGauss (N y))) ∧
        ∀ v, paperHeightDifferentialAmbient (-(N y : E3)) v=
          conj (paperHeightDifferentialAmbient (N y) v) := by
  refine ⟨immersionComplexStructure_opposite hS,?_⟩
  intro y
  exact ⟨fun N' h => sphereGauss_of_opposite_normal (N y) N' h,
    paperHeightDifferential_opposite (N y)⟩

/-- The literal angular factor exp(iθ), at all sphere values including infinity. -/
theorem paper_lemma_2_5_vertical (θ : ℝ) (N N' : GaussUnitSphere)
    (h : (N' : E3)=gaussVerticalRotation (exp (I*(θ:ℂ))) N) (x : E3) :
    sphereGauss N'=sphereGaussUnitMul (exp (I*(θ:ℂ))) (sphereGauss N) ∧
      (paperHeightDifferentialAmbient N').comp
        (fderiv ℝ (gaussVerticalRotation (exp (I*(θ:ℂ)))) x)=
          paperHeightDifferentialAmbient N := by
  have hq : ‖exp (I*(θ:ℂ))‖=1 := by simp [Complex.norm_exp]
  refine ⟨sphereGauss_of_vertical_rotation _ hq N N' h,?_⟩
  rw [h]
  exact heightDifferential_vertical_pullback _ hq N x

/-- The horizontal half-turn, with reciprocal exchanging zero and infinity. -/
theorem paper_lemma_2_5_horizontal (N N' : GaussUnitSphere)
    (h : (N' : E3)=gaussHorizontalRotation N) (x : E3) :
    sphereGauss N'=sphereGaussInverse (sphereGauss N) ∧
      (paperHeightDifferentialAmbient N').comp (fderiv ℝ gaussHorizontalRotation x)=
        -paperHeightDifferentialAmbient N := by
  refine ⟨sphereGauss_of_horizontal_rotation N N' h,?_⟩
  rw [h]
  exact heightDifferential_horizontal_pullback N x

/-- The actual (1,0) projection of a real height differential. -/
def paperHeightWirtinger (D : ℂ →L[ℝ] E3) (v : ℂ) : ℂ :=
  ((D v) 2 : ℂ)/2-I*((D (I*v)) 2 : ℂ)/2

theorem paper_height_form_eq_twice_partial (D : ℂ →L[ℝ] E3) {n : E3}
    (hn : ‖n‖=1) (horth : inner ℝ (D 1) (D I)=0) (hlen : ‖D 1‖=‖D I‖)
    (hor : ∃ c : ℝ,0<c ∧ cross3 (D 1) (D I)=c • n) (v : ℂ) :
    paperHeightDifferentialAmbient n (D v)=2*paperHeightWirtinger D v := by
  rw [paperHeightDifferentialAmbient_apply,oriented_conformal_tangent_complex D hn horth hlen hor]
  unfold paperHeightWirtinger
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_2_5_part2
#print axioms TwoAxisHelicoid.Paper.paper_lemma_2_5_vertical
#print axioms TwoAxisHelicoid.Paper.paper_lemma_2_5_horizontal
#print axioms TwoAxisHelicoid.Paper.paper_height_form_eq_twice_partial
