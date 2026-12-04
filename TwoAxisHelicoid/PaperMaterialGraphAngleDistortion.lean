import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff RealInnerProductSpace
/-- A material graph of slope at most one in genuine conformal surface
coordinates gives a regular planar change of coordinates with distortion four. -/
theorem material_graph_conformal_coordinate_distortion
    {G:ℂ→ℂ} {Y:ℂ→E3} {z:ℂ} {h:ℂ→ℝ} {c n:E3} (unit:‖n‖=1)
    (cont:ContinuousAt G z) (sy:ContDiffAt ℝ ∞ Y (G z))
    (iy:Injective (fderiv ℝ Y (G z)))
    (orth:inner ℝ (fderiv ℝ Y (G z) 1) (fderiv ℝ Y (G z) I)=0)
    (equal:‖fderiv ℝ Y (G z) 1‖=‖fderiv ℝ Y (G z) I‖)
    (sh:ContDiffAt ℝ ∞ h z) (slope:‖fderiv ℝ h z‖≤1)
    (same:Y ∘ G=ᶠ[𝓝 z] fun w=>c+concentrationPlaneInclusion unit w+h w • n):
    ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
  let J:=concentrationPlaneInclusion unit
  let D:=fderiv ℝ Y (G z)
  let A:=fderiv ℝ G z
  let B:=fderiv ℝ h z
  have graph:ContDiffAt ℝ ∞ (fun w=>c+J w+h w • n) z:=
    (contDiffAt_const.add J.contDiff.contDiffAt).add (sh.smul contDiffAt_const)
  have sg:=contDiffAt_of_comp_immersion sy iy cont (graph.congr_of_eventuallyEq same)
  have dg:HasFDerivAt _ ((0+J)+B.smulRight n) z:=
    ((hasFDerivAt_const c z).add J.hasFDerivAt).add ((sh.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  have comp:D.comp A=(0+J)+B.smulRight n:=
    (fderiv_comp z (sy.differentiableAt (by simp)) (sg.differentiableAt (by simp))).symm.trans (same.fderiv_eq.trans dg.fderiv)
  obtain ⟨pj,pn,bp,jn⟩:=concentrationPlaneProjection_properties unit
  have value(v:ℂ):D (A v)=J v+B v • n:=by
    change (D.comp A) v=_
    rw [comp];simp
  have lower(v:ℂ):‖v‖≤‖D (A v)‖:=by
    have e:concentrationPlaneProjection unit (D (A v))=v:=by
      rw [value,map_add,map_smul,pj,pn,smul_zero,add_zero]
    simpa only [e] using bp (D (A v))
  have upper(v:ℂ):‖D (A v)‖≤2*‖v‖:=by
    rw [value]
    have h:‖B v‖≤‖v‖:=(B.le_opNorm v).trans ((mul_le_mul_of_nonneg_right slope (norm_nonneg v)).trans_eq (one_mul _))
    exact (norm_add_le _ _).trans (by rw [norm_smul,unit,mul_one,jn];linarith)
  have sp:0<‖D 1‖:=norm_pos_iff.mpr (fun e=>one_ne_zero (iy (e.trans D.map_zero.symm)))
  have speed(v:ℂ):‖D (A v)‖=‖D 1‖*‖A v‖:=complex_linear_parameter_conformal_speed D orth equal (A v)
  refine ⟨sg,(injective_iff_map_eq_zero A).mpr (fun w e=>?_),?_⟩
  · have hh:=lower w
    rw [e,D.map_zero,norm_zero] at hh
    exact norm_le_zero_iff.mp hh
  · intro v
    apply directional_distortion_of_conformal_bounds A (m:=‖D 1‖^2) (c:=1) (sq_pos_of_pos sp) _ v
    intro w
    have l:‖w‖^2≤‖D (A w)‖^2:=pow_le_pow_left₀ (norm_nonneg _) (lower w) 2
    have h:‖D (A w)‖^2≤(2*‖w‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (upper w) 2
    rw [speed,mul_pow] at h l
    constructor <;> nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_graph_conformal_coordinate_distortion
