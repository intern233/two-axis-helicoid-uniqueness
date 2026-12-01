import TwoAxisHelicoid.PaperHelicoidNormal
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

def axisReferenceNormal (σ θ:ℝ) : E3:=σ • coordinateToEuclidean ![sin θ,-cos θ,0]

theorem axisReferenceNormal_unit {σ:ℝ} (hs:σ^2=1) (θ:ℝ) :
    ‖axisReferenceNormal σ θ‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [axisReferenceNormal,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hs,one_mul,
    EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three,sin_sq_add_cos_sq]

/-- A horizontal unit normal orthogonal to the actual tilted radial
vector cannot reverse its reference sign continuously, and its signed
distance to the reference normal is controlled by the radial slope. -/
theorem horizontal_normal_radial_tilt {σ θ d:ℝ} (hs:σ^2=1) {n:E3}
    (unit:‖n‖=1) (horizontal:n 2=0)
    (perp:⟪helicoidRadialVector θ+d • axisReferenceNormal σ θ,n⟫=0) :
    ⟪n,axisReferenceNormal σ θ⟫≠0 ∧
    ∀ ε:ℝ,ε^2=1 → 0<ε*⟪n,axisReferenceNormal σ θ⟫ →
      ‖n-ε • axisReferenceNormal σ θ‖≤2*|d| := by
  let t:=⟪n,axisReferenceNormal σ θ⟫
  let r:=⟪n,helicoidRadialVector θ⟫
  have te:t=σ*(n 0*sin θ-n 1*cos θ) := by
    change ⟪n,σ • coordinateToEuclidean ![sin θ,-cos θ,0]⟫=_
    rw [real_inner_smul_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three]
    change σ*(sin θ*n 0+(-cos θ)*n 1+0*n 2)=_
    ring
  have re:r=n 0*cos θ+n 1*sin θ := by
    simp only [r,helicoidRadialVector,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,dotProduct,Fin.sum_univ_three]
    change cos θ*n 0+sin θ*n 1+0*n 2=_
    ring
  have nu:n 0^2+n 1^2=1 := by
    have h:‖n‖^2=1:=by rw [unit,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [Fin.sum_univ_three,horizontal] using h
  have tr:t^2+r^2=1 := by
    rw [te,re,mul_pow,hs,one_mul]
    nlinarith [congrArg (fun a:ℝ => (n 0^2+n 1^2)*a) (sin_sq_add_cos_sq θ)]
  have relation:r+d*t=0 := by
    rw [real_inner_comm,inner_add_right,real_inner_smul_right] at perp
    exact perp
  have tn:t≠0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at relation
    rw [hz,relation] at tr
    norm_num at tr
  refine ⟨tn,?_⟩
  intro ε he positive
  have etsq:(ε*t)^2=t^2 := by rw [mul_pow,he,one_mul]
  have tle:(ε*t)≤1 := by nlinarith [sq_nonneg r]
  have little:1-ε*t≤r^2 := by nlinarith [sq_nonneg (1-ε*t)]
  have rbound:r^2≤d^2 := by
    have rvalue:r= -d*t := by linarith
    rw [rvalue,mul_pow,neg_sq]
    exact mul_le_of_le_one_right (sq_nonneg d) (by nlinarith [sq_nonneg r])
  have en:‖ε • axisReferenceNormal σ θ‖^2=1 := by
    rw [norm_smul,mul_pow,axisReferenceNormal_unit hs,one_pow,mul_one,
      Real.norm_eq_abs,sq_abs,he]
  have distance:‖n-ε • axisReferenceNormal σ θ‖^2=2-2*(ε*t) := by
    rw [norm_sub_sq_real,unit,one_pow,en,real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (n-ε • axisReferenceNormal σ θ),abs_nonneg d,sq_abs d]

/-- A continuous nonzero real function has one sign on a positive ray. -/
theorem continuous_nonzero_ray_signed {f:ℝ → ℝ} {R:ℝ}
    (continuous:ContinuousOn f (Ioi R)) (nonzero:∀ s,R<s → f s≠0) :
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧ ∀ s,R<s → 0<ε*f s := by
  have a:R<R+1:=by linarith
  rcases lt_or_gt_of_ne (nonzero (R+1) a) with neg|pos
  · refine ⟨-1,Or.inr rfl,fun s hs => ?_⟩
    have fs:f s<0 := by
      by_contra bad
      obtain ⟨x,hx,zero⟩:=isPreconnected_Ioi.intermediate_value₂ a hs continuous
        continuousOn_const neg.le (le_of_not_gt bad)
      exact nonzero x hx zero
    simpa only [neg_one_mul] using neg_pos.mpr fs
  · refine ⟨1,Or.inl rfl,fun s hs => ?_⟩
    have fs:0<f s := by
      by_contra bad
      obtain ⟨x,hx,zero⟩:=isPreconnected_Ioi.intermediate_value₂ hs a continuous
        continuousOn_const (le_of_not_gt bad) pos.le
      exact nonzero x hx zero
    simpa only [one_mul] using fs

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.horizontal_normal_radial_tilt
#print axioms TwoAxisHelicoid.Paper.continuous_nonzero_ray_signed
