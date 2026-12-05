import TwoAxisHelicoid.PaperHorizontalProjectionInAGraphFrameIsContractive
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function InnerProductSpace
open scoped RealInnerProductSpace
/-- The tilt measured from a unit macroscopic normal bounds the third graph-frame
coordinate of every vector in the macroscopic plane, irrespective of orientation. -/
theorem graph_frame_vertical_component_of_horizontal_vector
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(ort:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)
    {m:E3}(unit:‖m‖=1)(v:E3)(hv:inner ℝ v m=0):
    |T (surfaceCartesianEquiv v) 2| ≤ ‖graphFrameHorizontal T m‖*‖v‖:=by
  let e:E3:=coordinateToEuclidean (T.symm ![0,0,1])
  let k:=inner ℝ e m
  have ez:‖e‖=1:=by
    have h:=orthogonal_frame_graph_norm_squared ort (0:ℂ) 1
    change ‖e‖^2=‖(0:ℂ)‖^2+(1:ℝ)^2 at h
    norm_num at h
    rcases h with h|h
    · exact h
    · linarith [norm_nonneg e]
  have eval(w:E3):inner ℝ e w=T (surfaceCartesianEquiv w) 2:=by
    calc inner ℝ e w=T.symm ![0,0,1] ⬝ᵥ surfaceCartesianEquiv w:=by
           unfold e;conv_lhs => rhs;rw [←surfaceEuclidean_toCartesian w]
           exact disk_cartesian_inner _ _
         _= _:=by
           rw [←ort,T.apply_symm_apply]
           simp [dotProduct,Fin.sum_univ_three]
  have id:‖e-k • m‖^2=‖graphFrameHorizontal T m‖^2:=by
    rw [norm_sub_sq_real,ez,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs,real_inner_smul_right]
    have g:=graphFrameHorizontal_norm_identity T ort m
    rw [unit,one_pow,←eval] at g
    dsimp only [k];nlinarith only [g]
  have len:‖e-k • m‖=‖graphFrameHorizontal T m‖:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp id
  have zero:inner ℝ m v=0:=by rw [real_inner_comm];exact hv
  have value:inner ℝ (e-k • m) v=T (surfaceCartesianEquiv v) 2:=by rw [inner_sub_left,real_inner_smul_left,zero,mul_zero,sub_zero,eval]
  rw [←value,←len]
  exact abs_real_inner_le_norm _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.graph_frame_vertical_component_of_horizontal_vector
