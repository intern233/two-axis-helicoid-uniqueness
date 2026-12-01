import TwoAxisHelicoid.QuantitativePlaneInverse
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

namespace TwoAxisHelicoid
open Complex Set Metric Function
open scoped ContDiff

/-- Quantitative inverse branches in the actual Euclidean reference
plane, obtained by isometric transport of the planar inverse theorem. -/
theorem quantitative_normal_plane_inverse_disk
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {F : ℂ → normalReferencePlane V} {a : ℂ} {R D r : ℝ}
    (positiveR : 0<R) (nonnegativeD : 0≤D) (positiveR' : 0<r) (room : D*r<R/2)
    (smooth : ContDiffOn ℝ 2 F (ball a R))
    (lower : ∀ z∈ball a R,∀ v,‖v‖≤D*‖fderiv ℝ F z v‖) :
    ∃ s : normalReferencePlane V → ℂ,s (F a)=a ∧
      ∀ w∈ball (F a) r,s w∈ball a (R/2) ∧ F (s w)=w ∧ DifferentiableAt ℝ s w := by
  let e := normalReferencePlaneCoordinates unit
  let G := e.symm ∘ F
  have smoothG : ContDiffOn ℝ 2 G (ball a R) :=
    e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn smooth
  have derivative (z : ℂ) (hz : z∈ball a R) :
      fderiv ℝ G z=e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ F z) :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      (((smooth z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv
  have lowerG (z : ℂ) (hz : z∈ball a R) (v : ℂ) : ‖v‖≤D*‖fderiv ℝ G z v‖ := by
    rw [derivative z hz]
    change ‖v‖≤D*‖e.symm (fderiv ℝ F z v)‖
    simpa only [LinearIsometryEquiv.norm_map] using lower z hz v
  obtain ⟨t,center,branch⟩ := quantitative_plane_inverse_disk positiveR nonnegativeD positiveR'
    room smoothG lowerG
  refine ⟨t ∘ e.symm,center,?_⟩
  intro w hw
  have inside : e.symm w∈ball (G a) r := by
    simpa only [mem_ball,G,comp_apply,LinearIsometryEquiv.dist_map] using hw
  obtain ⟨target,right,derivativeT⟩ := branch _ inside
  refine ⟨target,e.symm.injective right,?_⟩
  exact derivativeT.differentiableAt.comp w e.symm.toContinuousLinearEquiv.differentiableAt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.quantitative_normal_plane_inverse_disk
