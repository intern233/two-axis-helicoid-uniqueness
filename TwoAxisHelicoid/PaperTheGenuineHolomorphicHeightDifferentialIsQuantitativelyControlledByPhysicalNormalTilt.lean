import TwoAxisHelicoid.PaperAllOriginalTransverseComplexHeightWindowsActuallyFlattenInOneTrueDirection
import TwoAxisHelicoid.PaperOnePhysicalCompanionGivesAllOrientedHolomorphicHeightsOnTheActualOriginalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The complex derivative of a physical height is small relative to the
two actual coordinate speeds if the unoriented material normal is close
to the height direction. No division by a possibly small chart speed
or assumption on the imaginary primitive is needed. -/
theorem physical_holomorphic_height_derivative_estimate_at_a_flattened_point
    {H:ℂ→ℂ}{Z:ℂ→E3}{z:ℂ}{m n:E3}{ε:ℝ}
    (hd:DifferentiableAt ℂ H z)(xd:DifferentiableAt ℝ Z z)
    (eq:∀ᶠ w in 𝓝 z,(H w).re=inner ℝ m (Z w))
    (orth:∀v:ℂ,inner ℝ (fderiv ℝ Z z v) n=0)
    (near:‖n-m‖<ε ∨ ‖n+m‖<ε):
    ‖deriv H z‖≤ε*(‖fderiv ℝ Z z 1‖+‖fderiv ℝ Z z I‖):=by
  let D:=fderiv ℝ Z z
  have re:=reCLM.hasFDerivAt.comp z (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have proj:=((innerSL ℝ m).hasFDerivAt.comp z xd.hasFDerivAt).congr_of_eventuallyEq eq
  have d:=re.unique proj
  have part(t:ℂ):(t*deriv H z).re=inner ℝ m (D t):=by
    exact congrArg (fun T:ℂ→L[ℝ]ℝ=>T t) d
  have bound(t:ℂ):|inner ℝ m (D t)|≤ε*‖D t‖:=by
    obtain ⟨u,ort,close⟩:∃u:E3,inner ℝ u (D t)=0 ∧ ‖m-u‖<ε:=by
      rcases near with pos|neg
      · exact ⟨n,(real_inner_comm _ _).trans (orth t),by rwa [norm_sub_rev]⟩
      · refine ⟨-n,?_,?_⟩
        · rw [inner_neg_left,real_inner_comm,orth];simp
        · simpa only [sub_neg_eq_add,add_comm] using neg
    calc
      _=|inner ℝ (m-u) (D t)|:=by rw [inner_sub_left,ort,sub_zero]
      _≤‖m-u‖*‖D t‖:=abs_real_inner_le_norm _ _
      _≤_:=mul_le_mul_of_nonneg_right close.le (norm_nonneg _)
  have br:|(deriv H z).re|≤ε*‖D 1‖:=by simpa only [one_mul] using (congrArg abs (part 1)).le.trans (bound 1)
  have bi:|(deriv H z).im|≤ε*‖D I‖:=by
    simpa only [mul_re,I_re,zero_mul,I_im,one_mul,zero_sub,abs_neg] using (congrArg abs (part I)).le.trans (bound I)
  have triangle:‖deriv H z‖≤|(deriv H z).re|+|(deriv H z).im|:=by
    let w:=deriv H z
    have b:=norm_add_le ((w.re:ℝ):ℂ) (((w.im:ℝ):ℂ)*I)
    simpa only [re_add_im,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] using b
  exact triangle.trans (by simpa only [mul_add] using add_le_add br bi)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_holomorphic_height_derivative_estimate_at_a_flattened_point
