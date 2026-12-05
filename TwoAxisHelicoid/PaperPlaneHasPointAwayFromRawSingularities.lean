import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import TwoAxisHelicoid.PaperRawBlowdownSingularDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
/-- The raw singular set of dimension at most one cannot contain an entire
affine plane, at any height or orientation. -/
theorem physical_affine_plane_has_point_off_one_dimensional_set {S:Set E3}
    (dim:dimH S≤1) {n:E3} (unit:‖n‖=1) (t:ℝ):∃x:E3,inner ℝ n x=t ∧ x∉S:=by
  let e:=normalReferencePlaneCoordinates unit
  let f:=fun z:ℂ=>(e z:E3)+t • n
  have iso:Isometry f:=((isometry_add_right (t • n)).comp isometry_subtype_coe).comp e.isometry
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have hl(z:ℂ):inner ℝ n (f z)=t:=by
    have h:inner ℝ (e z:E3) n=0:=(normalReferencePlane_mem _ _).mp (e z).property
    have hv:inner ℝ n (e z:E3)=0:=(real_inner_comm _ _).trans h
    change inner ℝ n ((e z:E3)+t • n)=t
    rw [inner_add_right,real_inner_smul_right,hv,nn];ring
  by_contra! every
  have incl:f '' univ ⊆ S:=by rintro _ ⟨z,_,rfl⟩;exact every _ (hl _)
  have le:dimH (f '' univ)≤1:=(dimH_mono incl).trans dim
  rw [iso.dimH_image,Real.dimH_univ_eq_finrank,Complex.finrank_real_complex] at le
  norm_num at le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_affine_plane_has_point_off_one_dimensional_set
