import TwoAxisHelicoid.PaperMacroscopicGraphRingOnOneSideOfAPlaneBoundsItsFrameTilt
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀a b,T a ⬝ᵥ T b=a ⬝ᵥ b){m:E3}(unit:‖m‖=1)(v:E3):
    let H:=graphFrameHorizontal T
    let h:=fun z:E3=>T (surfaceCartesianEquiv z) 2
    |inner ℝ v m|≤‖H v‖*‖H m‖+|h v| ∧
      (H v=0 → ‖concentrationPlaneProjection unit v‖=‖H m‖*‖v‖ ∧ |inner ℝ v m|=|h m| *‖v‖):=by
  intro H h
  let V:=T (surfaceCartesianEquiv v)
  let M:=T (surfaceCartesianEquiv m)
  have dot:inner ℝ v m=V 0*M 0+V 1*M 1+h v*h m:=by
    have eq:=orth (surfaceCartesianEquiv v) (surfaceCartesianEquiv m)
    calc
      inner ℝ v m=surfaceCartesianEquiv v ⬝ᵥ surfaceCartesianEquiv m:=by rw [←disk_cartesian_inner,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian]
      _=V ⬝ᵥ M:=eq.symm
      _=_:=by simp only [dotProduct,Fin.sum_univ_three];rfl
  have normV:‖H v‖^2=V 0^2+V 1^2:=by rw [Complex.sq_norm,Complex.normSq_apply];change V 0*V 0+V 1*V 1=_;ring
  have normM:‖H m‖^2=M 0^2+M 1^2:=by rw [Complex.sq_norm,Complex.normSq_apply];change M 0*M 0+M 1*M 1=_;ring
  have mv:‖H m‖^2+(h m)^2=1:=by simpa only [unit,one_pow] using graphFrameHorizontal_norm_identity T orth m
  have vv:‖H v‖^2+(h v)^2=‖v‖^2:=graphFrameHorizontal_norm_identity T orth v
  have cap:|h m|≤1:=by apply abs_le_of_sq_le_sq _ zero_le_one;nlinarith only [mv,sq_nonneg ‖H m‖]
  have bound:|V 0*M 0+V 1*M 1|≤‖H v‖*‖H m‖:=by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow,normV,normM]
    nlinarith only [sq_nonneg (V 0*M 1-V 1*M 0)]
  constructor
  · rw [dot]
    exact (abs_add_le _ _).trans (add_le_add bound (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) cap))
  intro zero
  have zv0:V 0=0:=congrArg Complex.re zero
  have zv1:V 1=0:=congrArg Complex.im zero
  have length:|h v|=‖v‖:=by
    have sq:(h v)^2=‖v‖^2:=by simpa [zero] using vv
    exact (Real.sqrt_sq_eq_abs _).symm.trans ((congrArg Real.sqrt sq).trans (Real.sqrt_sq (norm_nonneg _)))
  have vertical:|inner ℝ v m|=|h m| *‖v‖:=by rw [dot,zv0,zv1,zero_mul,zero_mul,zero_add,zero_add,abs_mul,length,mul_comm]
  refine ⟨?_,vertical⟩
  let P:=concentrationPlaneProjection unit
  have ident:concentrationPlaneInclusion unit (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have pnorm:‖P v‖^2=‖v‖^2-(inner ℝ v m)^2:=by
    rw [←(concentrationPlaneProjection_properties unit).2.2.2 (P v),ident,norm_sub_sq_real,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
    ring
  have coeff:(inner ℝ v m)^2=(h m)^2*‖v‖^2:=by rw [←sq_abs,vertical,mul_pow,sq_abs]
  apply le_antisymm
  · apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow,pnorm,coeff];nlinarith only [congrArg (fun x:ℝ=>x*‖v‖^2) mv]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,pnorm,coeff];nlinarith only [congrArg (fun x:ℝ=>x*‖v‖^2) mv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame
