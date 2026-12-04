import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.PaperStraightenedLeafWinding
import TwoAxisHelicoid.PaperLowLeafNormalPathLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology
open scoped RealInnerProductSpace Topology Manifold

/-- Orthogonal projection onto the plane perpendicular to a unit normal,
in an orthonormal complex coordinate. All estimates are physical. -/
theorem complex_projection_normal_plane_coordinate_estimates (m:E3)(unit:‖m‖=1):
    ∃P:E3→L[ℝ]ℂ,(∀v,‖P v‖≤‖v‖) ∧ (∀v,‖v‖≤‖P v‖+|inner ℝ v m|) ∧
      (∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧ ∀z:ℂ,P ((normalReferencePlaneCoordinates unit z):E3)=z:=by
  let E:=normalReferencePlaneCoordinates unit
  let P:E3→L[ℝ]ℂ:=E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (normalReferencePlane m).orthogonalProjectionOnto
  let J:C(ℂ,E3):=⟨fun z=>(E z:E3),continuous_subtype_val.comp E.continuous⟩
  have proj(q:E3):J (P q)=q-inner ℝ q m • m:=by
    change (E (E.symm ((normalReferencePlane m).orthogonalProjectionOnto q)):E3)=_
    rw [E.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity]
  have jp(z:ℂ):P (J z)=z:=by
    change E.symm ((normalReferencePlane m).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  have j0:J 0=0:=by change ((E 0 : normalReferencePlane m):E3)=0; simp
  have ht(t:ℝ):inner ℝ (t • m) m=t:=by simp [real_inner_smul_left,unit]
  have ker(v:E3):P v=0 ↔ v∈range (fun t:ℝ => t • m):=by
    constructor
    · intro h
      have aux:=proj v
      rw [h,j0] at aux
      exact ⟨_,(sub_eq_zero.mp aux.symm).symm⟩
    · rintro ⟨t,rfl⟩
      have aux:=proj (t • m)
      rw [ht,sub_self,←j0] at aux
      simpa only [jp] using congrArg P aux
  refine ⟨P,?_,?_,ker,jp⟩
  · intro v
    change ‖E.symm ((normalReferencePlane m).orthogonalProjectionOnto v)‖≤‖v‖
    rw [E.symm.norm_map]
    exact (normalReferencePlane m).norm_orthogonalProjectionOnto_apply_le v
  · intro v
    have eq:v=J (P v)+inner ℝ v m • m:=by rw [proj,sub_add_cancel]
    have nj:‖J (P v)‖=‖P v‖:=E.norm_map _
    calc
      ‖v‖=‖J (P v)+inner ℝ v m • m‖:=congrArg norm eq
      _≤‖J (P v)‖+‖inner ℝ v m • m‖:=norm_add_le _ _
      _=_:=by rw [nj,norm_smul,Real.norm_eq_abs,unit,mul_one]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complex_projection_normal_plane_coordinate_estimates
