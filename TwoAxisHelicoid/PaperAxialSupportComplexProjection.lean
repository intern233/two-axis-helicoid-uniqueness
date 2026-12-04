import TwoAxisHelicoid.TwoAxisHalfspaceLamination
import TwoAxisHelicoid.RegularGraphCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Matrix InnerProductSpace
open scoped RealInnerProductSpace

theorem exists_complex_projection_along_unit_normal {m:E3} (unit:‖m‖=1):
    ∃P:E3→L[ℝ]ℂ,∀v:E3,‖v‖≤‖P v‖+|(innerSL ℝ m) v|:=by
  obtain ⟨T,dot,_,last⟩:=exists_orthogonal_frame_sending_normal_to_e3 unit
  let L:=T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap
  let P: E3→L[ℝ]ℂ:=(spatialGraphProjection 0 1).comp L
  refine ⟨P,?_⟩
  intro v
  have hsq:‖v‖^2=(L v 0)^2+(L v 1)^2+(L v 2)^2:=by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,←dot]
    simp only [dotProduct,Fin.sum_univ_three,sq]
    rfl
  have psq:‖P v‖^2=(L v 0)^2+(L v 1)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
    rfl
  have height:(innerSL ℝ m) v=L v 2:=(real_inner_comm v m).trans (last v).symm
  rw [height]
  nlinarith [sq_abs (L v 2),norm_nonneg v,norm_nonneg (P v),abs_nonneg (L v 2),
    mul_nonneg (norm_nonneg (P v)) (abs_nonneg (L v 2))]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_complex_projection_along_unit_normal
