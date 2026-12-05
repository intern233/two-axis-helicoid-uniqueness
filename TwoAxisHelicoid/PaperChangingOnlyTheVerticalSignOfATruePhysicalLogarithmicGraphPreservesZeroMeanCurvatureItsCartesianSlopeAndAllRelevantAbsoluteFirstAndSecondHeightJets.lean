import TwoAxisHelicoid.PaperTrueLowAngularCriticalMarksAreExcludedByActualAbsoluteAngularVelocityAndLowerTurnSeparationRadialPowersWhoseSumIsBelowOneWithTheCostOfEveryDistinctInnerCylinderKeptExplicit
import TwoAxisHelicoid.OrthogonalMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix
open scoped Topology ContDiff Matrix
def verticallyOrientedPhysicalLogHeight (s:Bool)(h:ℂ→ℝ):ℂ→ℝ:=if s then h else fun z=> -h z
theorem reflecting_the_third_spatial_coordinate_of_an_actual_physical_logarithmic_minimal_graph_preserves_its_true_mean_curvature_zero
    (h:ℂ→ℝ)(z:ℂ)(zero:coordinateMeanCurvature (logarithmicGraph h) z=0):
    coordinateMeanCurvature (logarithmicGraph (fun q=> -h q)) z=0:=by
  let f(x:Fin 3→ℝ):Fin 3→ℝ:=![x 0,x 1,-x 2]
  let L:(Fin 3→ℝ)≃ₗ[ℝ](Fin 3→ℝ):={
    toFun:=f
    invFun:=f
    left_inv:=fun x=>by funext i;fin_cases i <;> simp [f]
    right_inv:=fun x=>by funext i;fin_cases i <;> simp [f]
    map_add':=fun x y=>by funext i;fin_cases i <;> simp [f,add_comm]
    map_smul':=fun c x=>by funext i;fin_cases i <;> simp [f] }
  let E:=L.toContinuousLinearEquiv
  have orth(x y:Fin 3→ℝ):E x ⬝ᵥ E y=x ⬝ᵥ y:=by
    change f x ⬝ᵥ f y=x ⬝ᵥ y
    simp [dotProduct,Fin.sum_univ_succ,f]
  have eq:(fun w:ℂ=>(0:Fin 3→ℝ)+E (logarithmicGraph h w))=logarithmicGraph (fun w=> -h w):=by
    funext w i
    rw [zero_add]
    fin_cases i <;> rfl
  exact eq ▸ coordinate_minimal_orthogonal_affine E orth 0 zero
theorem both_genuine_vertical_orientations_of_a_physical_minimal_logarithmic_sheet_have_the_same_zero_mean_curvature_small_slope_and_absolute_first_and_second_logarithmic_jets
    (s:Bool)(h:ℂ→ℝ)(z:ℂ)(sm:ContDiffAt ℝ ∞ h z)(zero:coordinateMeanCurvature (logarithmicGraph h) z=0):
    let g:=verticallyOrientedPhysicalLogHeight s h
    ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧
      sublinearSepGradSq g z=sublinearSepGradSq h z ∧ (∀j,|parabolicD j g z|=|parabolicD j h z|) ∧
      ∀i j,|parabolicD i (parabolicD j g) z|=|parabolicD i (parabolicD j h) z|:=by
  cases s
  · intro g
    change ContDiffAt ℝ ∞ (fun w=> -h w) z ∧ _
    have part(j:Fin 2)(f:ℂ→ℝ):parabolicD j (fun w=> -f w)=fun w=> -(parabolicD j f w):=by
      funext w;rw [parabolicD,fderiv_fun_neg];rfl
    refine ⟨sm.neg,reflecting_the_third_spatial_coordinate_of_an_actual_physical_logarithmic_minimal_graph_preserves_its_true_mean_curvature_zero h z zero,?_,?_,?_⟩
    · change sublinearSepGradSq (fun w=> -h w) z=_
      rw [sublinearSepGradSq,sublinearSepGradSq,fderiv_fun_neg]
      change (-(fderiv ℝ h z 1))^2+(-(fderiv ℝ h z I))^2=_
      ring
    · intro j
      change |parabolicD j (fun w=> -h w) z|=_
      rw [part,abs_neg]
    · intro i j
      change |parabolicD i (parabolicD j (fun w=> -h w)) z|=_
      rw [part,part,abs_neg]
  · exact ⟨sm,zero,rfl,fun _=>rfl,fun _ _=>rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_genuine_vertical_orientations_of_a_physical_minimal_logarithmic_sheet_have_the_same_zero_mean_curvature_small_slope_and_absolute_first_and_second_logarithmic_jets
