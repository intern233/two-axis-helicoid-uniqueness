import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import TwoAxisHelicoid.PaperSparsePhysicalSlabsSelectAProperRotationWithAnActualRotatedHeightDoublePole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The fixed complex coordinate of a true projected circle is related to
the usual horizontal complex coordinate in any frame aligning the same
unoriented plane by an ordinary Euclidean plane isometry. -/
theorem rotating_an_unoriented_reference_plane_to_horizontal_preserves_norms_and_chords_of_its_complex_projection
    {n:E3}(un:‖n‖=1)(R:E3≃ₗᵢ[ℝ]E3)(align:R.symm e3=n ∨ R.symm e3= -n) :
    let H:=fun v:E3=>((R v) 0:ℂ)-I*((R v) 1:ℂ)
    (∀v:E3,‖H v‖=‖concentrationPlaneProjection un v‖) ∧
    (∀v w:E3,‖H v-H w‖=‖concentrationPlaneProjection un v-concentrationPlaneProjection un w‖) ∧
    ∀(b:ℝ)(v:E3),H (b • v)=b • H v:=by
  intro H
  have norms(v:E3):‖H v‖=‖concentrationPlaneProjection un v‖:=by
    have equiv:‖concentrationPlaneProjection un v‖=‖projectedTangentVelocity v n‖:=by
      change ‖(normalReferencePlaneCoordinates un).symm ((normalReferencePlane n).orthogonalProjectionOnto v)‖=_
      rw [LinearIsometryEquiv.norm_map]
      change ‖((normalReferencePlane n).orthogonalProjectionOnto v:E3)‖=_
      rw [normalReferencePlane_projection un,fixedNormalProjection_apply]
    have psq:‖projectedTangentVelocity v n‖^2=‖v‖^2-(inner ℝ v n)^2:=by
      rw [projectedTangentVelocity,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,un,mul_one,sq_abs]
      ring
    have vert:(R v) 2=inner ℝ v (R.symm e3):=by rw [←R.inner_map_map,R.apply_symm_apply,inner_e3]
    have vv:((R v) 2)^2=(inner ℝ v n)^2:=by
      rw [vert]
      rcases align with eq|eq <;> simp [eq]
    have hs:‖H v‖^2=((R v) 0)^2+((R v) 1)^2:=by
      change ‖((R v) 0:ℂ)-I*((R v) 1:ℂ)‖^2=_
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
    have total:=EuclideanSpace.real_norm_sq_eq (R v)
    rw [Fin.sum_univ_three,R.norm_map] at total
    rw [equiv]
    nlinarith [norm_nonneg (H v),norm_nonneg (projectedTangentVelocity v n)]
  refine ⟨norms,?_,?_⟩
  · intro v w
    rw [←map_sub]
    have diff:H (v-w)=H v-H w:=by
      simp only [H,map_sub,PiLp.sub_apply,Complex.ofReal_sub]
      ring
    rw [←diff,norms]
  · intro b v
    change ((R (b • v)) 0:ℂ)-I*((R (b • v)) 1:ℂ)=b • (((R v) 0:ℂ)-I*((R v) 1:ℂ))
    simp [Complex.real_smul,smul_eq_mul]
    ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rotating_an_unoriented_reference_plane_to_horizontal_preserves_norms_and_chords_of_its_complex_projection
