import TwoAxisHelicoid.EuclideanMinimalGauss
import TwoAxisHelicoid.GaussianCurvatureCoordinates

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Squared Hilbert--Schmidt norm of the actual Euclidean second
fundamental form in the actual orthonormal frame. -/
def euclideanSecondFormNormSq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (f : M → E) (x : M) : ℝ :=
  ∑ i : Fin 2,∑ j : Fin 2,
    ‖secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
      (normalFrame g x (![1,I] i)) (normalFrame g x (![1,I] j))‖^2

omit [T2Space M] in
theorem euclideanSecondFormNormSq_nonnegative
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f : M → E) (x : M) :
    0≤euclideanSecondFormNormSq g f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Identification of the actual Jacobi potential with `-2K`.
Neither the Gauss equation nor this identity is an input. -/
theorem euclidean_minimal_secondForm_potential
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → E}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ f)
    (isometric : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v)=g.inner x u v)
    (x : M)
    (zeroMean : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (normalFrame g x 1) (normalFrame g x 1)+
      secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (normalFrame g x I) (normalFrame g x I)=0) :
    euclideanSecondFormNormSq g f x=-2*surfaceGaussianCurvature g x := by
  have diagonal : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
      (normalFrame g x I) (normalFrame g x I)=
      -secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (normalFrame g x 1) (normalFrame g x 1) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using zeroMean)
  have symmetric := secondFundamentalFormAmbientAt_symmetric g (euclideanMetric (E := E))
    (smooth.contMDiffAt.of_le (by norm_num : (2 : ℕ∞ω)≤∞))
      (normalFrame g x I) (normalFrame g x 1)
  have curvature := euclidean_zero_mean_gauss_numerator g smooth isometric x
    (normalFrame g x 1) (normalFrame g x I) zeroMean
  unfold euclideanSecondFormNormSq surfaceGaussianCurvature
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    diagonal,symmetric,norm_neg]
  linarith only [curvature]

/-- A minimal Euclidean immersion with zero intrinsic Gaussian curvature
has vanishing actual second fundamental form at that point. -/
theorem euclidean_minimal_flat_secondForm_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → E}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ f)
    (isometric : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v)=g.inner x u v)
    (x : M)
    (zeroMean : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (normalFrame g x 1) (normalFrame g x 1)+
      secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (normalFrame g x I) (normalFrame g x I)=0)
    (flat : surfaceGaussianCurvature g x=0)
    (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
    secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x v w=0 := by
  let B := secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
  let frame := normalFrame g x
  have normZero := euclidean_minimal_secondForm_potential g smooth isometric x zeroMean
  rw [flat,mul_zero] at normZero
  have basisZero (i j : Fin 2) : B (frame (![1,I] i)) (frame (![1,I] j))=0 := by
    have allZero (i : Fin 2) : ∑ j : Fin 2,‖B (frame (![1,I] i)) (frame (![1,I] j))‖^2=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp normZero i (Finset.mem_univ i)
    have entryZero := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j∈Finset.univ) =>
      sq_nonneg ‖B (frame (![1,I] i)) (frame (![1,I] j))‖)).mp (allZero i) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp entryZero)
  have expand (a : ℂ) : a=a.re • (1:ℂ)+a.im • I := by
    apply Complex.ext <;> simp
  have zero11 : B (frame 1) (frame 1)=0 := basisZero 0 0
  have zero1I : B (frame 1) (frame I)=0 := basisZero 0 1
  have zeroI1 : B (frame I) (frame 1)=0 := basisZero 1 0
  have zeroII : B (frame I) (frame I)=0 := basisZero 1 1
  obtain ⟨a,rfl⟩ := frame.surjective v
  obtain ⟨b,rfl⟩ := frame.surjective w
  change B (frame a) (frame b)=0
  rw [expand a,expand b]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    zero11,zero1I,zeroI1,zeroII,smul_zero,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_minimal_secondForm_potential
#print axioms TwoAxisHelicoid.euclidean_minimal_flat_secondForm_zero
