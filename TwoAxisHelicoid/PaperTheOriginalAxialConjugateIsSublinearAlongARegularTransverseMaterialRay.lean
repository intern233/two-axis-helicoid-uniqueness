import TwoAxisHelicoid.PaperAnEventuallyFlatRealDerivativeMakesTheRayFunctionSublinear
import TwoAxisHelicoid.PaperActualPositiveAndNegativeMaterialAxisTailsHaveConstantConjugateHeight
import TwoAxisHelicoid.PaperContinuousOperatorsWithTwoPossibleNormalLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff
/-- On a genuine straight ray whose unoriented original normals flatten to the
line through m, the original m-component of the conjugate position is o(t).
This includes the real axis lying in the central limiting plane, along which
the component need not be constant. -/
theorem true_material_ray_with_flat_normals_has_sublinear_original_axial_conjugate
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ, fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    (γ:ℝ→s.carrier)(v m:E3)(unit:‖v‖=1)(line:∀t:ℝ,coordinateToEuclidean (s.position (γ t))=t • v)
    (flatten:∀ε>0,∀ᶠ t:ℝ in atTop,dist (coordinateToEuclidean (R (γ t))) m<ε ∨
      dist (coordinateToEuclidean (R (γ t))) (-m)<ε):
    Tendsto (fun t=>inner ℝ m (coordinateToEuclidean (Y (γ t)))/t) atTop (𝓝 0):=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨b,inc⟩:=(core.image (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).isBounded.subset_closedBall (0:E3)
  have outside:∀ᶠ t:ℝ in atTop,γ t∉K:=by
    filter_upwards [eventually_gt_atTop (max 0 b)] with t tb
    have tp:0<t:=(le_max_left _ _).trans_lt tb
    intro inside
    have small:‖X (γ t)‖≤b:=mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X inside))
    change ‖coordinateToEuclidean (s.position (γ t))‖≤b at small
    rw [line,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos tp] at small
    exact (lt_of_le_of_lt (le_max_right _ _) tb).not_ge small
  let v₀:=surfaceCartesianEquiv v
  have back:coordinateToEuclidean v₀=v:=surfaceCartesianEquiv.symm_apply_apply v
  have straight(t:ℝ):s.position (γ t)=t • v₀:=by
    apply surfaceCartesianEquiv.symm.injective
    change coordinateToEuclidean (s.position (γ t))=coordinateToEuclidean (t • v₀)
    rw [line,map_smul,back]
  let B:=(innerSL ℝ m).comp coordinateToEuclidean
  let T:E3→L[ℝ]ℝ:=B.comp ((-(rawCrossContinuous.flip v₀)).comp surfaceCartesianEquiv.toContinuousLinearMap)
  have zero:T m=0:=by
    change inner ℝ m (coordinateToEuclidean (-(surfaceCartesianEquiv m ⨯₃ v₀)))=0
    rw [map_neg,inner_neg_right,neg_eq_zero]
    calc inner ℝ m (coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ v₀))=
          surfaceCartesianEquiv m ⬝ᵥ (surfaceCartesianEquiv m ⨯₃ v₀):=by
            conv_lhs => lhs;rw [←surfaceEuclidean_toCartesian m]
            exact disk_cartesian_inner _ _
         _=0:=dot_self_cross _ _
  let n:=fun t=>coordinateToEuclidean (R (γ t))
  have small:Tendsto (fun t=>T (n t)) atTop (𝓝 0):=by
    let op:=fun p:E3×ℝ=>T p.1
    have ct:Continuous op:=T.continuous.comp continuous_fst
    have co:=tendsto_of_two_possible_limits_with_a_common_continuous_observation
      (f:=op) (n:=n) (d:=fun _:ℝ=>(0:ℝ)) ct.continuousAt ct.continuousAt
      (by change T (-m)=T m;rw [map_neg,zero,neg_zero]) flatten tendsto_const_nhds
    simpa only [op,zero] using co
  apply actual_ray_function_is_sublinear_of_vanishing_derivative (g:=fun t=>T (n t)) _ small
  filter_upwards [outside] with t far
  let p:=fun z:ℂ=>γ z.re
  let A:=Complex.reCLM.smulRight v₀
  have sp:s.position ∘ p=A:=funext fun z=>straight z.re
  obtain ⟨dy,cross⟩:=law p (t:ℂ) far (sp ▸ A.differentiableAt)
  have tang:fderiv ℝ (s.position ∘ p) (t:ℂ) 1=v₀:=by rw [sp,A.fderiv];change (1:ℝ) • v₀=v₀;rw [one_smul]
  have comp:=((B.hasFDerivAt.comp (t:ℂ) dy.hasFDerivAt).comp_hasDerivAt t
    (show HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 t from Complex.ofRealCLM.hasDerivAt))
  change HasDerivAt (fun u=>inner ℝ m (coordinateToEuclidean (Y (γ u)))) (B (fderiv ℝ (Y ∘ p) (t:ℂ) 1)) t at comp
  rw [cross,tang] at comp
  exact comp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_material_ray_with_flat_normals_has_sublinear_original_axial_conjugate

