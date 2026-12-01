import TwoAxisHelicoid.PaperHelicoidDifferential
import TwoAxisHelicoid.HelicoidProjection
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The paper's tube projection, signed distance and gradient on actual
Euclidean three-space. The open target is the ordinary distance tube. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric InnerProductSpace
open scoped ContDiff RealInnerProductSpace

def paperTubeCoordinates : E3 ≃L[ℝ] HelicoidTubeCoordinates :=
  ({ toFun x := ((x 0,x 1),x 2)
     invFun y := coordinateToEuclidean ![y.1.1,y.1.2,y.2]
     left_inv x := by
       apply PiLp.ext
       intro j
       fin_cases j <;> rfl
     right_inv y := rfl
     map_add' x y := rfl
     map_smul' c x := rfl } : E3 ≃ₗ[ℝ] HelicoidTubeCoordinates).toContinuousLinearEquiv

theorem paperTubeCoordinates_cartesian (x : E3) :
    tubeCartesian (paperTubeCoordinates x)=WithLp.ofLp x := by
  funext j
  fin_cases j <;> rfl

theorem euclideanHelicoidSet_eq_paper : euclideanHelicoidSet=helicoidSurface 1 := by
  ext x
  constructor
  · rintro ⟨r,θ,rfl⟩
    exact ⟨(r,θ),by apply PiLp.ext;intro j;fin_cases j <;> simp [helicoidMap,euclideanHelicoid]⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨r,θ,?_⟩
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [helicoidMap,euclideanHelicoid]

def paperDistanceTube : Set E3 := {x | infDist x (helicoidSurface 1)<1}

theorem paperTubeCoordinates_mem_target (x : E3) :
    paperTubeCoordinates x∈helicoidTubeEquiv.target ↔ x∈paperDistanceTube := by
  rw [helicoidTubeEquiv_target_iff_distance,euclideanHelicoidSet_eq_paper]
  have h : helicoidEuclideanPoint ((paperTubeCoordinates x).1.1,
      (paperTubeCoordinates x).1.2,(paperTubeCoordinates x).2)=x := by
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  rw [h]
  rfl

theorem paperDistanceTube_isOpen : IsOpen paperDistanceTube := by
  have h : paperDistanceTube=paperTubeCoordinates ⁻¹' helicoidTubeEquiv.target := by
    ext x
    exact (paperTubeCoordinates_mem_target x).symm
  rw [h]
  exact helicoidTubeEquiv_target_isOpen.preimage paperTubeCoordinates.continuous

def paperSignedDistance (x : E3) : ℝ := helicoidSignedDistance (paperTubeCoordinates x)
def paperTubeNormal (x : E3) : E3 :=
  coordinateToEuclidean (helicoidNormalField (paperTubeCoordinates x))

theorem paperSignedDistance_contDiffAt {x : E3} (hx : x∈paperDistanceTube) :
    ContDiffAt ℝ ∞ paperSignedDistance x :=
  (helicoidSignedDistance_contDiffAt ((paperTubeCoordinates_mem_target x).mpr hx)).comp x
    paperTubeCoordinates.contDiff.contDiffAt

theorem paperTubeNormal_contDiffAt {x : E3} (hx : x∈paperDistanceTube) :
    ContDiffAt ℝ ∞ paperTubeNormal x :=
  coordinateToEuclidean.contDiff.contDiffAt.comp x
    ((helicoidNormalField_contDiffAt ((paperTubeCoordinates_mem_target x).mpr hx)).comp x
      paperTubeCoordinates.contDiff.contDiffAt)

theorem paperSignedDistance_abs {x : E3} (hx : x∈paperDistanceTube) :
    |paperSignedDistance x|=infDist x (helicoidSurface 1) := by
  have h := helicoidSignedDistance_abs_eq_infDist ((paperTubeCoordinates_mem_target x).mpr hx)
  rw [euclideanHelicoidSet_eq_paper] at h
  change |paperSignedDistance x|=infDist (helicoidEuclideanPoint (x 0,x 1,x 2)) (helicoidSurface 1) at h
  rw [helicoidEuclideanPoint_coordinates] at h
  exact h

theorem paperSignedDistance_lt_one {x : E3} (hx : x∈paperDistanceTube) :
    |paperSignedDistance x|<1 := by
  rw [paperSignedDistance_abs hx]
  exact hx

theorem paperSignedDistance_fderiv {x v : E3} (hx : x∈paperDistanceTube) :
    fderiv ℝ paperSignedDistance x v=⟪paperTubeNormal x,v⟫ := by
  have hy := (paperTubeCoordinates_mem_target x).mpr hx
  have hd := ((helicoidSignedDistance_contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp x
    paperTubeCoordinates.hasFDerivAt
  rw [show fderiv ℝ paperSignedDistance x=
      (fderiv ℝ helicoidSignedDistance (paperTubeCoordinates x)).comp
        paperTubeCoordinates.toContinuousLinearMap from hd.fderiv,
    ContinuousLinearMap.comp_apply,helicoidSignedDistance_fderiv hy]
  change (∑ i, helicoidNormalField (paperTubeCoordinates x) i*tubeCartesian (paperTubeCoordinates v) i)=_
  rw [paperTubeCoordinates_cartesian]
  simp only [paperTubeNormal,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    dotProduct,coordinateToEuclidean_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem paperSignedDistance_gradient {x : E3} (hx : x∈paperDistanceTube) :
    gradient paperSignedDistance x=paperTubeNormal x := by
  apply (InnerProductSpace.toDual ℝ E3).injective
  rw [toDual_gradient]
  ext v
  exact paperSignedDistance_fderiv hx

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paperTubeCoordinates_mem_target
#print axioms TwoAxisHelicoid.Paper.paperSignedDistance_abs
#print axioms TwoAxisHelicoid.Paper.paperSignedDistance_gradient
