import TwoAxisHelicoid.SurfaceMetricOrthonormalBasis
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.OrthonormalTrace
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold
open scoped Manifold ContDiff BigOperators TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem manifold_finite_sum_derivative {κ : Type*} (s : Finset κ) (f : κ → M → ℝ)
    {p : M} (smooth : ∀ i∈s,MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (f i) p)
    (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    mvfderiv 𝓘(ℝ,ℂ) (fun q => ∑ i∈s,f i q) p v=
      ∑ i∈s,mvfderiv 𝓘(ℝ,ℂ) (f i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [_root_.mvfderiv_const]
    rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun q => ∑ j∈s,f j q) p := by
      convert mdifferentiableAt_finset_sum s f
        (fun j hj => smooth j (Finset.mem_insert_of_mem hj)) using 1
      funext q
      simp only [Finset.sum_apply]
    change mvfderiv 𝓘(ℝ,ℂ) (f i+(fun q => ∑ j∈s,f j q)) p v=_
    rw [_root_.mvfderiv_add (smooth i (Finset.mem_insert_self i s)) hs]
    simp only [add_apply]
    rw [ih (fun j hj => smooth j (Finset.mem_insert_of_mem hj))]

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem regularized_sqrt_directional_derivative {S : M → ℝ} {p : M}
    (smooth : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) S p)
    {δ : ℝ} (positive : 0<S p+δ^2) (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    mvfderiv 𝓘(ℝ,ℂ) (fun q => Real.sqrt (S q+δ^2)-δ) p v=
      (2*Real.sqrt (S p+δ^2))⁻¹*mvfderiv 𝓘(ℝ,ℂ) S p v := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (t+δ^2)-δ
  have derivative : HasDerivAt ψ (2*Real.sqrt (S p+δ^2))⁻¹ (S p) := by
    simpa only [ψ,Function.comp_def,id_eq,one_div,mul_one] using
      ((Real.hasDerivAt_sqrt positive.ne').comp (S p) ((hasDerivAt_id (S p)).add_const (δ^2))).sub_const δ
  have chain := mvfderiv_comp_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))
    (f := S) (g := ψ) p derivative.differentiableAt.mdifferentiableAt smooth v
  rw [mvfderiv_real_model_eq_fderiv,derivative.hasFDerivAt.fderiv] at chain
  rw [←mvfderiv_real_eq_mfderiv 𝓘(ℝ,ℂ) S p v] at chain
  simpa only [ψ,Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,mul_comm] using chain

/-- The smooth regularization of the Euclidean length of a finite
family has no more gradient energy than the sum of its components.
The metric, differentials and gradient norms are the actual ones. -/
theorem regularized_square_sum_kato {κ : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (s : Finset κ) (f : κ → M → ℝ)
    {p : M} (smooth : ∀ i∈s,MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (f i) p)
    {δ : ℝ} (positiveδ : 0<δ) :
    normGradSqFun g (fun q => Real.sqrt ((∑ i∈s,(f i q)^2)+δ^2)-δ) p≤
      ∑ i∈s,normGradSqFun g (f i) p := by
  classical
  let S : M → ℝ := fun q => ∑ i∈s,(f i q)^2
  have nonnegative : 0≤S p := Finset.sum_nonneg (fun i _ => sq_nonneg (f i p))
  have positive : 0<S p+δ^2 := by positivity
  have squareSmooth : ∀ i∈s,MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun q => (f i q)^2) p := by
    intro i hi
    convert (smooth i hi).mul (smooth i hi) using 1
    funext q
    exact pow_two _
  have sumSmooth : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) S p := by
    convert mdifferentiableAt_finset_sum s (fun i q => (f i q)^2) squareSmooth using 1
    funext q
    simp only [S,Finset.sum_apply]
  have direction (v : TangentSpace 𝓘(ℝ,ℂ) p) :
      mvfderiv 𝓘(ℝ,ℂ) (fun q => Real.sqrt (S q+δ^2)-δ) p v=
        (∑ i∈s,f i p*mvfderiv 𝓘(ℝ,ℂ) (f i) p v)/Real.sqrt (S p+δ^2) := by
    rw [regularized_sqrt_directional_derivative sumSmooth positive v]
    have ds : mvfderiv 𝓘(ℝ,ℂ) S p v=2*(∑ i∈s,f i p*mvfderiv 𝓘(ℝ,ℂ) (f i) p v) := by
      rw [manifold_finite_sum_derivative s (fun i q => (f i q)^2) squareSmooth v,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show (fun q => (f i q)^2)=(fun q => f i q*f i q) by funext q; ring,
        DifferentialGeometry.Geometry.Operator.mvfderiv_mul v (smooth i hi) (smooth i hi)]
      ring
    rw [ds]
    field_simp
  let B := surfaceMetricOrthonormalBasis g p
  have component (j : Fin 2) :
      (mvfderiv 𝓘(ℝ,ℂ) (fun q => Real.sqrt (S q+δ^2)-δ) p (B j))^2≤
        ∑ i∈s,(mvfderiv 𝓘(ℝ,ℂ) (f i) p (B j))^2 := by
    rw [direction,div_pow,Real.sq_sqrt positive.le]
    apply (div_le_iff₀ positive).mpr
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i p)
      (fun i => mvfderiv 𝓘(ℝ,ℂ) (f i) p (B j))
    have energy : 0≤∑ i∈s,(mvfderiv 𝓘(ℝ,ℂ) (f i) p (B j))^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change _≤S p* _ at cauchy
    nlinarith [mul_nonneg (sq_nonneg δ) energy]
  simp only [normGradSqFun_def]
  rw [inner_gradFun_self_eq_sum_sq g _ p B (surfaceMetricOrthonormalBasis_inner g p)]
  calc
    _≤∑ j : Fin 2,∑ i∈s,(mvfderiv 𝓘(ℝ,ℂ) (f i) p (B j))^2 :=
      Finset.sum_le_sum (fun j _ => component j)
    _=∑ i∈s,∑ j : Fin 2,(mvfderiv 𝓘(ℝ,ℂ) (f i) p (B j))^2 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (inner_gradFun_self_eq_sum_sq g (f i) p B (surfaceMetricOrthonormalBasis_inner g p)).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularized_square_sum_kato
