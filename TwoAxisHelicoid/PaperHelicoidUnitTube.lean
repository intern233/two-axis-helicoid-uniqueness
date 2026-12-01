import TwoAxisHelicoid.PaperTubeEuclideanCoordinates

/-! Definition-Lemma 4.1(1): the literal map H₁+sN₁ is a smooth global
diffeomorphism from R²×(-1,1) onto the actual Euclidean distance tube. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric
open scoped ContDiff

def paperTubeParameterCoordinates : ((ℝ × ℝ) × ℝ) ≃L[ℝ] HelicoidTubeCoordinates :=
  ({ toFun q := ((q.2,q.1.1),q.1.2)
     invFun y := ((y.1.2,y.2),y.1.1)
     left_inv _ := rfl
     right_inv _ := rfl
     map_add' _ _ := rfl
     map_smul' _ _ := rfl } : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] HelicoidTubeCoordinates).toContinuousLinearEquiv

def paperUnitTubeMap (q : (ℝ × ℝ) × ℝ) : E3 :=
  paperTubeCoordinates.symm (helicoidTubeMap (paperTubeParameterCoordinates q))

def paperUnitTubeInverse (x : E3) : (ℝ × ℝ) × ℝ :=
  paperTubeParameterCoordinates.symm (helicoidTubeEquiv.symm (paperTubeCoordinates x))

theorem paperUnitTubeMap_contDiff : ContDiff ℝ ∞ paperUnitTubeMap :=
  paperTubeCoordinates.symm.contDiff.comp (helicoidTubeMap_contDiff.comp paperTubeParameterCoordinates.contDiff)

theorem paperUnitTubeInverse_contDiffAt {x : E3} (hx : x∈paperDistanceTube) :
    ContDiffAt ℝ ∞ paperUnitTubeInverse x :=
  paperTubeParameterCoordinates.symm.contDiff.contDiffAt.comp x
    ((helicoidTubeEquiv_inverse_contDiffAt ((paperTubeCoordinates_mem_target x).mpr hx)).comp x
      paperTubeCoordinates.contDiff.contDiffAt)

def paperUnitTube : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3 where
  toFun := paperUnitTubeMap
  invFun := paperUnitTubeInverse
  source := {q | |q.2|<1}
  target := paperDistanceTube
  map_source' q hq := by
    apply (paperTubeCoordinates_mem_target _).mp
    change paperTubeCoordinates (paperTubeCoordinates.symm (helicoidTubeMap
      (paperTubeParameterCoordinates q)))∈helicoidTubeEquiv.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact helicoidTubeEquiv.map_source hq
  map_target' x hx := helicoidTubeEquiv.map_target ((paperTubeCoordinates_mem_target x).mpr hx)
  left_inv' q hq := by
    change paperTubeParameterCoordinates.symm (helicoidTubeEquiv.symm
      (paperTubeCoordinates (paperTubeCoordinates.symm
        (helicoidTubeMap (paperTubeParameterCoordinates q)))))=q
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change paperTubeParameterCoordinates.symm (helicoidTubeEquiv.symm
      (helicoidTubeEquiv (paperTubeParameterCoordinates q)))=q
    rw [helicoidTubeEquiv.left_inv hq,ContinuousLinearEquiv.symm_apply_apply]
  right_inv' x hx := by
    change paperTubeCoordinates.symm (helicoidTubeMap (paperTubeParameterCoordinates
      (paperTubeParameterCoordinates.symm (helicoidTubeEquiv.symm (paperTubeCoordinates x)))))=x
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change paperTubeCoordinates.symm (helicoidTubeEquiv
      (helicoidTubeEquiv.symm (paperTubeCoordinates x)))=x
    rw [helicoidTubeEquiv.right_inv ((paperTubeCoordinates_mem_target x).mpr hx),
      ContinuousLinearEquiv.symm_apply_apply]
  open_source := isOpen_lt continuous_snd.abs continuous_const
  open_target := paperDistanceTube_isOpen
  continuousOn_toFun := paperUnitTubeMap_contDiff.continuous.continuousOn
  continuousOn_invFun := fun _ hx => (paperUnitTubeInverse_contDiffAt hx).continuousAt.continuousWithinAt

theorem paperUnitTubeMap_eq_normal (q : (ℝ × ℝ) × ℝ) :
    paperUnitTubeMap q=helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1 := by
  have hc (y : HelicoidTubeCoordinates) :
      paperTubeCoordinates.symm y=coordinateToEuclidean (tubeCartesian y) := rfl
  have hP (r θ : ℝ) : coordinateToEuclidean (standardHelicoid r θ)=helicoidMap 1 (r,θ) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [standardHelicoid,helicoidMap]
  have hN (r θ : ℝ) : coordinateToEuclidean (standardHelicoidNormal r θ)=helicoidNormal 1 (r,θ) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [standardHelicoidNormal,helicoidNormal,helicoidQ,add_comm,div_eq_mul_inv,mul_comm]
  change paperTubeCoordinates.symm (helicoidTubeMap ((q.2,q.1.1),q.1.2))=_
  rw [hc,tubeCartesian_normalMap,map_add,map_smul,hP,hN]

theorem paperUnitTube_signedDistance {q : (ℝ × ℝ) × ℝ} (hq : |q.2|<1) :
    paperSignedDistance (paperUnitTubeMap q)=q.2 := by
  unfold paperSignedDistance paperUnitTubeMap
  rw [ContinuousLinearEquiv.apply_symm_apply,helicoidSignedDistance_on_normal hq]
  rfl

theorem paperUnitTube_infDist {q : (ℝ × ℝ) × ℝ} (hq : |q.2|<1) :
    infDist (helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1) (helicoidSurface 1)=|q.2| := by
  have hx : paperUnitTubeMap q∈paperDistanceTube := paperUnitTube.map_source hq
  rw [← paperUnitTubeMap_eq_normal,← paperSignedDistance_abs hx,paperUnitTube_signedDistance hq]

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paperUnitTube
#print axioms TwoAxisHelicoid.Paper.paperUnitTubeMap_eq_normal
#print axioms TwoAxisHelicoid.Paper.paperUnitTube_infDist
