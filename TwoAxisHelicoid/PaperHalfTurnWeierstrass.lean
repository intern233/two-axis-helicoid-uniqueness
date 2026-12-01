import TwoAxisHelicoid.PaperGivenNormalHalfTurns
import TwoAxisHelicoid.PaperGaussSphereConjugation
import TwoAxisHelicoid.PaperWeierstrassTransformationForms
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped ComplexConjugate OnePoint Topology Manifold ContDiff

/-- The actual sphere-valued Gauss map of the specified unit normal. -/
def paperSphereGaussOn {M:Set E3} (N:E3 → E3)
    (unit:∀ x∈M,‖N x‖=1) (x:M) : OnePoint ℂ :=
  sphereGauss ⟨N x,by simpa only [Metric.mem_sphere,dist_zero_right] using unit x x.property⟩

/-- All literal transformation laws of Lemma5.6. The height pullbacks
use actual ambient derivatives; the Gauss maps are genuinely sphere
valued at every point, including zero and infinity. The product's Ω
law is the equality of actual chart coefficients, hence of meromorphic
germs both at finite points and in every genuine end chart. These are
CONCLUSIONS derived below, never hypotheses on the original surface. -/
structure PaperHalfTurnWeierstrassLaws {M:Set E3} (N:E3 → E3)
    (unit:∀ x∈M,‖N x‖=1) (f g:M → M) : Prop where
  height_horizontal : ∀ (x:M) (v:E3),
    paperHeightDifferentialAmbient (N (f x))
      (fderiv ℝ gaussHorizontalRotation (x:E3) v)=
        -conj (paperHeightDifferentialAmbient (N x) v)
  height_vertical : ∀ (x:M) (v:E3),
    paperHeightDifferentialAmbient (N (g x))
      (fderiv ℝ (gaussVerticalRotation (-1)) (x:E3) v)=
        conj (paperHeightDifferentialAmbient (N x) v)
  height_product : ∀ (x:M) (v:E3),
    paperHeightDifferentialAmbient (N (g (f x)))
      (fderiv ℝ (gaussVerticalRotation (-1) ∘ gaussHorizontalRotation) (x:E3) v)=
        -paperHeightDifferentialAmbient (N x) v
  gauss_horizontal : ∀ x:M,paperSphereGaussOn N unit (f x)=
    sphereGaussUnitMul (-1) (sphereGaussConjugate (paperSphereGaussOn N unit x))
  gauss_vertical : ∀ x:M,paperSphereGaussOn N unit (g x)=
    sphereGaussInverse (sphereGaussConjugate (paperSphereGaussOn N unit x))
  gauss_product : ∀ x:M,paperSphereGaussOn N unit (g (f x))=
    sphereGaussUnitMul (-1) (sphereGaussInverse (paperSphereGaussOn N unit x))
  omega_product : ∀ c:OpenPartialHomeomorph M ℂ,
    logDeriv (fun z=>stereoGauss (N (g (f (c.symm z)))) ) =
      fun z=> -paperChartOmega N c z

theorem paper_half_turn_weierstrass_laws {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    (horizontal:x1Axis⊆M) (vertical:x3Axis⊆M)
    (f g:M → M)
    (moveF:∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3)))
    (moveG:∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) :
    PaperHalfTurnWeierstrassLaws N unit f g := by
  obtain ⟨sx,sz⟩:=paper_given_normal_half_turns hM hS normal unit horizontal vertical
  have nf (x:M):N (f x)= -gaussHorizontalRotation (N x) := by
    have h:=sx x x.property (f x) (f x).property (moveF x)
    apply PiLp.ext
    intro j
    exact congrFun h j
  have ng (x:M):N (g x)= -gaussVerticalRotation (-1) (N x) := by
    have h:=sz x x.property (g x) (g x).property (moveG x)
    ext j
    fin_cases j
    · simpa [gaussVerticalRotation,halfTurnZ] using congrFun h 0
    · simpa [gaussVerticalRotation,halfTurnZ] using congrFun h 1
    · simpa [gaussVerticalRotation,halfTurnZ] using congrFun h 2
  have np (x:M):N (g (f x))=gaussVerticalRotation (-1) (gaussHorizontalRotation (N x)) := by
    rw [ng,nf]
    ext j
    fin_cases j <;> simp [gaussVerticalRotation]
  have hx (x:M) (v:E3):paperHeightDifferentialAmbient (N (f x)) (gaussHorizontalRotation v)=
      -conj (paperHeightDifferentialAmbient (N x) v) := by
    rw [nf,paperHeightDifferential_opposite,heightDifferential_horizontalRotation,map_neg]
  have hz (x:M) (v:E3):paperHeightDifferentialAmbient (N (g x)) (gaussVerticalRotation (-1) v)=
      conj (paperHeightDifferentialAmbient (N x) v) := by
    rw [ng,paperHeightDifferential_opposite,heightDifferential_verticalRotation (-1) (by norm_num)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x v
    rw [(gaussHorizontalRotation_hasFDerivAt (x:E3)).fderiv]
    exact hx x v
  · intro x v
    rw [(gaussVerticalRotation_hasFDerivAt (-1) (x:E3)).fderiv]
    exact hz x v
  · intro x v
    rw [((gaussVerticalRotation_hasFDerivAt (-1) (gaussHorizontalRotation (x:E3))).comp
      (x:E3) (gaussHorizontalRotation_hasFDerivAt (x:E3))).fderiv]
    change paperHeightDifferentialAmbient (N (g (f x)))
      (gaussVerticalRotation (-1) (gaussHorizontalRotation v))= _
    rw [hz,hx,map_neg,starRingEnd_self_apply]
  · intro x
    exact sphereGauss_of_horizontal_reflection _ _ (nf x)
  · intro x
    exact sphereGauss_of_vertical_reflection _ _ (ng x)
  · intro x
    exact sphereGauss_of_product_reflection _ _ (np x)
  · intro c
    have eq:(fun z=>stereoGauss (N (g (f (c.symm z)))))=
        fun z=> -(paperChartGauss N c z)⁻¹ := by
      funext z
      rw [np,stereoGauss_verticalRotation,stereoGauss_horizontalRotation (unit _ (c.symm z).property)]
      simp only [neg_one_mul,paperChartGauss]
    rw [eq,logDeriv_neg]
    funext z
    exact logDeriv_reciprocal_total (paperChartGauss N c) z

/-- Literal Lemma5.6 for actual half-turns and the specified normal /
induced complex structure. The maps are constructed by Schwarz
reflection; no symmetry of the normal or Weierstrass data is assumed. -/
theorem paper_lemma_5_6 {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∃ f g:M ≃ₜ M,AntiholomorphicInSurfaceCharts f ∧ AntiholomorphicInSurfaceCharts g ∧
      Function.Involutive f ∧ Function.Involutive g ∧
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      (∀ x,f (g x)=g (f x)) ∧ PaperHalfTurnWeierstrassLaws N unit f g := by
  let _:=S
  let _:=hS.1
  obtain ⟨f,g,af,ag,ivf,ivg,mf,mg,comm⟩:=
    paper_induced_schwarz standard.1.1 hS normal unit standard.2.2.2.2 standard.2.2.2.1
  exact ⟨f,g,af,ag,ivf,ivg,mf,mg,comm,
    paper_half_turn_weierstrass_laws standard.1.1 hS normal unit
      standard.2.2.2.2 standard.2.2.2.1 f g mf mg⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_half_turn_weierstrass_laws
#print axioms TwoAxisHelicoid.Paper.paper_lemma_5_6
