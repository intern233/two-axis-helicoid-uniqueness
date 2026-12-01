import TwoAxisHelicoid.PaperOrientedTangentComplex
import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.HarmonicComplexCoefficient
import TwoAxisHelicoid.NullGaussAlgebra

/-! The actual geometric stereographic normal agrees with the Gauss ratio
of the measured coordinate derivatives. Only the unit normal and the
oriented tangent complex structure are used; analyticity is not assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000

theorem oriented_normal_stereographic_of_height {u v n : E3}
    (hn : ‖n‖=1) (hu : cross3 n u=v) (hv : cross3 n v= -u)
    (height : (u 2:ℂ)-I*(v 2:ℂ)≠0) :
    stereoGauss n=nullGauss (fun j => (u j:ℂ)-I*(v j:ℂ)) := by
  have hu0 := congrArg (fun x : E3 => x 0) hu
  have hu1 := congrArg (fun x : E3 => x 1) hu
  have hu2 := congrArg (fun x : E3 => x 2) hu
  have hv0 := congrArg (fun x : E3 => x 0) hv
  have hv1 := congrArg (fun x : E3 => x 1) hv
  have hv2 := congrArg (fun x : E3 => x 2) hv
  simp only [cross3,cross_apply] at hu0 hu1 hu2 hv0 hv1 hv2
  change n 1*u 2-n 2*u 1=v 0 at hu0
  change n 2*u 0-n 0*u 2=v 1 at hu1
  change n 0*u 1-n 1*u 0=v 2 at hu2
  change n 1*v 2-n 2*v 1= -u 0 at hv0
  change n 2*v 0-n 0*v 2= -u 1 at hv1
  change n 0*v 1-n 1*v 0= -u 2 at hv2
  have hou : n 0*u 0+n 1*u 1+n 2*u 2=0 := by
    linear_combination n 0*hv0+n 1*hv1+n 2*hv2
  have hov : n 0*v 0+n 1*v 1+n 2*v 2=0 := by
    linear_combination -n 0*hu0-n 1*hu1-n 2*hu2
  have hnorm := norm_coord_sq (WithLp.ofLp n)
  rw [coord_ofLp,hn] at hnorm
  have hden : (1:ℂ)-(n 2:ℂ)≠0 := by
    intro hz
    have hn2 : n 2=1 := by exact_mod_cast (sub_eq_zero.mp hz).symm
    have hn0 : n 0=0 := by nlinarith [sq_nonneg (n 1)]
    have hn1 : n 1=0 := by nlinarith [sq_nonneg (n 0)]
    have hu2z : u 2=0 := by simpa [hn0,hn1,hn2] using hou
    have hv2z : v 2=0 := by simpa [hn0,hn1,hn2] using hov
    exact height (by simp [hu2z,hv2z])
  have hmul : ((n 0:ℂ)+I*(n 1:ℂ))*
      nullHorizontalMinus (fun j => (u j:ℂ)-I*(v j:ℂ))=
        ((1:ℂ)-(n 2:ℂ))*((u 2:ℂ)-I*(v 2:ℂ)) := by
    apply Complex.ext <;> simp [nullHorizontalMinus,Complex.mul_re,Complex.mul_im]
    · linear_combination hou-hv2
    · linear_combination -hov-hu2
  have hminus : nullHorizontalMinus (fun j => (u j:ℂ)-I*(v j:ℂ))≠0 := by
    intro hz
    rw [hz,mul_zero] at hmul
    exact (mul_ne_zero hden height) hmul.symm
  unfold stereoGauss nullGauss
  exact (div_eq_div_iff hden hminus).mpr (by simpa only [mul_comm] using hmul)

theorem actual_gauss_eq_immersionComplexCoefficient
    {X : ℂ → Fin 3 → ℝ} {z : ℂ} {n : E3}
    (hX : DifferentiableAt ℝ X z) (hn : ‖n‖=1)
    (cross : ∀ v : ℂ,cross3 n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      fderiv ℝ (coordinateToEuclidean ∘ X) z (I*v))
    (height : immersionComplexCoefficient X z 2≠0) :
    stereoGauss n=nullGauss (immersionComplexCoefficient X z) := by
  let D := fderiv ℝ (coordinateToEuclidean ∘ X) z
  have hD := (coordinateToEuclidean.hasFDerivAt.comp z hX.hasFDerivAt).fderiv
  have coeff (j : Fin 3) : immersionComplexCoefficient X z j=(D 1 j:ℂ)-I*(D I j:ℂ) := by
    have hj := ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hX.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => X w j) z=(ContinuousLinearMap.proj j).comp (fderiv ℝ X z) at hj
    unfold immersionComplexCoefficient scalarComplexCoefficient
    rw [hj]
    dsimp only [D]
    rw [hD]
    rfl
  have hu : cross3 n (D 1)=D I := by simpa only [mul_one] using cross 1
  have hv : cross3 n (D I)= -D 1 := by
    have hh := cross I
    simpa only [I_mul_I,map_neg] using hh
  have hh := oriented_normal_stereographic_of_height hn hu hv (by simpa only [← coeff 2] using height)
  simpa only [← funext coeff] using hh

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_normal_stereographic_of_height
#print axioms TwoAxisHelicoid.Paper.actual_gauss_eq_immersionComplexCoefficient
