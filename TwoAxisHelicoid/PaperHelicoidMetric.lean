import TwoAxisHelicoid.PaperStatements
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact Euclidean parameter norms and actual partial derivatives of H_p.
The paper's |b| is the Euclidean norm of R², not the default maximum norm
on Lean's product type R × R. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real
open scoped RealInnerProductSpace

def helicoidEuclideanParameter (b : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b.1,b.2]

theorem helicoidEuclideanParameter_norm_sq (b : ℝ × ℝ) :
    ‖helicoidEuclideanParameter b‖^2=b.1^2+b.2^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [helicoidEuclideanParameter,Fin.sum_univ_two]

theorem helicoidMap_euclidean_norm_sq (p : ℝ) (b : ℝ × ℝ) :
    ‖helicoidMap p b‖^2=b.1^2+p^2*b.2^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ]
  change (b.1*cos b.2)^2+((b.1*sin b.2)^2+((p*b.2)^2+0))=_
  nlinarith [congrArg (fun x : ℝ => b.1^2*x) (sin_sq_add_cos_sq b.2)]

/-- Both sharp comparison constants in Definition-Lemma 2.2(1), with
the actual Euclidean norms on both R² and R³. -/
theorem helicoidMap_euclidean_norm_bounds (p : ℝ) (b : ℝ × ℝ) :
    min 1 |p| *‖helicoidEuclideanParameter b‖≤‖helicoidMap p b‖ ∧
    ‖helicoidMap p b‖≤max 1 |p| *‖helicoidEuclideanParameter b‖ := by
  have low0 : 0≤min 1 |p| := le_min zero_le_one (abs_nonneg p)
  have high0 : 0≤max 1 |p| := zero_le_one.trans (le_max_left _ _)
  have low1 : (min 1 |p|)^2≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ low0 (min_le_left 1 |p|) 2
  have lowp : (min 1 |p|)^2≤p^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ low0 (min_le_right 1 |p|) 2
  have high1 : 1≤(max 1 |p|)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_max_left 1 |p|) 2
  have highp : p^2≤(max 1 |p|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) (le_max_right 1 |p|) 2
  constructor
  · apply (sq_le_sq₀ (mul_nonneg low0 (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,helicoidEuclideanParameter_norm_sq,helicoidMap_euclidean_norm_sq,mul_add]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right low1 (sq_nonneg b.1))
      (mul_le_mul_of_nonneg_right lowp (sq_nonneg b.2))
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg high0 (norm_nonneg _))).mp
    rw [mul_pow,helicoidEuclideanParameter_norm_sq,helicoidMap_euclidean_norm_sq,mul_add]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right high1 (sq_nonneg b.1))
      (mul_le_mul_of_nonneg_right highp (sq_nonneg b.2))

def helicoidRadialVector (θ : ℝ) : E3 := coordinateToEuclidean ![cos θ,sin θ,0]
def helicoidAngularVector (p r θ : ℝ) : E3 := coordinateToEuclidean ![-r*sin θ,r*cos θ,p]

theorem helicoidMap_radial_hasDerivAt (p r θ : ℝ) :
    HasDerivAt (fun s => helicoidMap p (s,θ)) (helicoidRadialVector θ) r := by
  apply coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> dsimp
  · simpa only [one_mul,id_eq] using (hasDerivAt_id r).mul_const (cos θ)
  · simpa only [one_mul,id_eq] using (hasDerivAt_id r).mul_const (sin θ)
  · exact hasDerivAt_const r (p*θ)

theorem helicoidMap_angular_hasDerivAt (p r θ : ℝ) :
    HasDerivAt (fun φ => helicoidMap p (r,φ)) (helicoidAngularVector p r θ) θ := by
  apply coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> dsimp
  · simpa only [neg_mul,mul_neg] using (hasDerivAt_cos θ).const_mul r
  · exact (hasDerivAt_sin θ).const_mul r
  · simpa only [mul_one,id_eq] using (hasDerivAt_id θ).const_mul p

/-- The actual Euclidean Gram matrix of the genuine partial derivatives
is diag(1,r²+p²), so these are the coefficients of the induced metric. -/
theorem helicoidMap_partial_gram (p r θ : ℝ) :
    ⟪helicoidRadialVector θ,helicoidRadialVector θ⟫=1 ∧
    ⟪helicoidRadialVector θ,helicoidAngularVector p r θ⟫=0 ∧
    ⟪helicoidAngularVector p r θ,helicoidAngularVector p r θ⟫=r^2+p^2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fin.sum_univ_three]
  change cos θ*cos θ+sin θ*sin θ+0*0=1 ∧
    (-r*sin θ)*cos θ+(r*cos θ)*sin θ+p*0=0 ∧
    (-r*sin θ)*(-r*sin θ)+(r*cos θ)*(r*cos θ)+p*p=r^2+p^2
  refine ⟨?_,by ring,?_⟩
  · nlinarith [sin_sq_add_cos_sq θ]
  · nlinarith [congrArg (fun x : ℝ => r^2*x) (sin_sq_add_cos_sq θ)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidMap_euclidean_norm_bounds
#print axioms TwoAxisHelicoid.Paper.helicoidMap_radial_hasDerivAt
#print axioms TwoAxisHelicoid.Paper.helicoidMap_angular_hasDerivAt
#print axioms TwoAxisHelicoid.Paper.helicoidMap_partial_gram
