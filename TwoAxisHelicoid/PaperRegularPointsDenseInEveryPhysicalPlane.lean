import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
/-- The one-dimensional singular set misses a point in every relative
planar ball, including balls centered at singular or collapsed points. -/
theorem physical_planar_ball_has_point_off_one_dimensional_set {S:Set E3}
    (dim:dimH S≤1) {n:E3} (unit:‖n‖=1) (x:E3) {ρ:ℝ} (rp:0<ρ):
    ∃y:E3,inner ℝ y n=inner ℝ x n ∧ dist y x<ρ ∧ y∉S:=by
  let e:=normalReferencePlaneCoordinates unit
  let f:=fun z:ℂ=>(e z:E3)+x
  have iso:Isometry f:=((isometry_add_right x).comp isometry_subtype_coe).comp e.isometry
  have zero:f 0=x:=by simp [f,e.map_zero]
  have hl(z:ℂ):inner ℝ (f z) n=inner ℝ x n:=by
    have h:inner ℝ (e z:E3) n=0:=(normalReferencePlane_mem _ _).mp (e z).property
    simp [f,inner_add_left,h]
  by_contra! every
  have incl:f '' ball 0 ρ⊆S:=by
    rintro _ ⟨w,hw,rfl⟩
    exact every _ (hl _) (by rw [←zero,iso.dist_eq];exact hw)
  have le:dimH (f '' ball 0 ρ)≤1:=(dimH_mono incl).trans dim
  rw [iso.dimH_image,Real.dimH_of_mem_nhds (ball_mem_nhds (0:ℂ) rp),Complex.finrank_real_complex] at le
  norm_num at le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_planar_ball_has_point_off_one_dimensional_set
