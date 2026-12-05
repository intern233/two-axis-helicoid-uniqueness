import TwoAxisHelicoid.PaperTheTrueLogarithmicMinimalGraphFluxEquationImpliesTheExactPolynomialNondivergenceEquationForItsFirstAndSecondHeightJetsWithoutAssumingAnyPhysicalConjugate
import TwoAxisHelicoid.PaperEachSignedAngularFiniteDifferenceOfOneActualShallowMinimalLogarithmicGraphAboveAnyLocalAngularDerivativeFloorSatisfiesTheTrueUniformInteriorHarnackInequality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_genuine_angular_velocity_of_every_smooth_physical_minimal_logarithmic_graph_solves_its_exact_linearized_equation_without_a_conformal_projection_or_a_preselected_angular_sign
    (h:ℂ→ℝ){U:Set ℂ}(op:IsOpen U)(field:∀w∈U,ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0)
    {z:ℂ}(hz:z∈U):
    parabolicOp (logSheetPrincipal h) (logSheetDrift h h) (parabolicD 1 h) z=0:=by
  let p:=parabolicD 0 h
  let q:=parabolicD 1 h
  let X:=parabolicD 0 p
  let Y:=parabolicD 0 q
  let S:=parabolicD 1 p
  let T:=parabolicD 1 q
  let line(t:ℝ):ℂ:=z+t • I
  let E:=Real.exp (-2*z.re)
  have sm:= (field z hz).1
  have smooth(i j:Fin 2):ContDiffAt ℝ ∞ (parabolicD i (parabolicD j h)) z:=parabolicD_smooth_infty (parabolicD_smooth_infty sm j) i
  have df(g:ℂ→ℝ)(sg:ContDiffAt ℝ ∞ g z):HasDerivAt (fun t=>g (line t)) (parabolicD 1 g z) 0:=by
    change HasDerivAt (fun t:ℝ=>g (z+t • I)) (fderiv ℝ g z I) 0
    simpa only [zero_smul,add_zero] using along_each_true_logarithmic_angular_line_the_height_has_its_exact_directional_derivative g z I 0 (by simpa only [zero_smul,add_zero] using sg.differentiableAt (by simp))
  have pp:=df p (parabolicD_smooth_infty sm 0)
  have qq:=df q (parabolicD_smooth_infty sm 1)
  have xx:=df X (smooth 0 0)
  have yy:=df Y (smooth 0 1)
  have ss:=df S (smooth 1 0)
  have tt:=df T (smooth 1 1)
  let expr(t:ℝ):=(1+E*q (line t)^2)*X (line t)-E*p (line t)*q (line t)*Y (line t)-E*p (line t)*q (line t)*S (line t)+(1+E*p (line t)^2)*T (line t)+E*p (line t)*(p (line t)^2+q (line t)^2)
  have de:=((((((qq.pow 2).const_mul E).const_add 1).mul xx).sub ((((pp.const_mul E).mul qq).mul yy))).sub (((pp.const_mul E).mul qq).mul ss) |>.add ((((pp.pow 2).const_mul E).const_add 1).mul tt) |>.add ((pp.const_mul E).mul ((pp.pow 2).add (qq.pow 2))))
  have eql:expr=ᶠ[𝓝 (0:ℝ)] fun _=>0:=by
    have near:∀ᶠ t:ℝ in 𝓝 0,line t∈U:=by
      have con:Continuous line:=continuous_const.add (continuous_id.smul continuous_const)
      exact con.continuousAt.preimage_mem_nhds (by simpa only [line,zero_smul,add_zero] using op.mem_nhds hz)
    filter_upwards [near] with t room
    have m:=every_actual_smooth_logarithmic_minimal_graph_satisfies_its_full_polynomial_nonlinear_jet_equation_from_zero_physical_mean_curvature_alone h (line t) (field _ room).1 (field _ room).2
    have re:(line t).re=z.re:=by simp [line]
    simpa only [physicalLogMinimalEquation,re,expr,E,p,q,X,Y,S,T] using m
  have eqd:=de.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eql)
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,line,zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at eqd
  have swap(i j:Fin 2):parabolicD 1 (parabolicD i (parabolicD j h)) z=parabolicD i (parabolicD j q) z:=by
    rw [parabolicD_commute (parabolicD_smooth_infty sm j) 1 i]
    have nearU:∀ᶠ w in 𝓝 z,w∈U:=op.mem_nhds hz
    have germ:parabolicD 1 (parabolicD j h)=ᶠ[𝓝 z] parabolicD j q:=nearU.mono fun w hw=>parabolicD_commute (field w hw).1 1 j
    exact congrArg (fun L:ℂ→L[ℝ]ℝ=>L (parabolicBasis i)) germ.fderiv_eq
  have sEq:S z=Y z:=parabolicD_commute sm 1 0
  change parabolicOp (logSheetPrincipal h) (logSheetDrift h h) q z=0
  simp only [parabolicOp,Fin.sum_univ_two,logSheetPrincipal,logSheetDrift,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp only [X,Y,S,T] at eqd
  rw [show parabolicD 1 (parabolicD 0 p) z=parabolicD 0 (parabolicD 0 q) z from swap 0 0,
      show parabolicD 1 (parabolicD 0 q) z=parabolicD 0 (parabolicD 1 q) z from swap 0 1,
      show parabolicD 1 (parabolicD 1 p) z=parabolicD 1 (parabolicD 0 q) z from swap 1 0] at eqd
  dsimp only [S,Y,p,q,E] at eqd sEq ⊢
  rw [sEq] at eqd ⊢
  linear_combination eqd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_angular_velocity_of_every_smooth_physical_minimal_logarithmic_graph_solves_its_exact_linearized_equation_without_a_conformal_projection_or_a_preselected_angular_sign
